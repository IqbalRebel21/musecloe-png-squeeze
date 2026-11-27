// main.ts — PNG squeezer entry for make.fun png-squeeze-01-run-20261127.
// Pipeline per instance: decode the stored PNG to RGBA, pick the best lossless
// form (palette / grey / RGB / RGBA, with a tRNS key when it applies) and the
// best per-row filters, then compress the filtered bytes with a custom
// optimal-parse DEFLATE (deflate3.wasm, compiled from deflate3.ts in this repo:
// hash-chain match finding with sublen records, shortest-path DP over every
// length, two-queue Huffman with a length limit, several block splits).
// Writes /output/<id>/image.png. Deterministic: no clock, randomness or
// environment input affects the output bytes.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- checksums ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < bytes.length; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(data: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < data.length; i++) {
    a = (a + data[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- PNG chunks ----------
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0); out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2); out[7] = type.charCodeAt(3);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}
function concat(parts: Uint8Array[]): Uint8Array {
  let n = 0;
  for (const p of parts) n += p.length;
  const out = new Uint8Array(n);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

// ---------- PNG filters ----------
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}
// Unfilter one row (in place in `row`, which holds the filtered bytes).
function unfilterRow(type: number, row: Uint8Array, prev: Uint8Array | null, bpp: number): void {
  if (type === 0) return;
  if (type === 1) {
    for (let i = bpp; i < row.length; i++) row[i] = (row[i] + row[i - bpp]) & 0xff;
  } else if (type === 2) {
    if (prev) for (let i = 0; i < row.length; i++) row[i] = (row[i] + prev[i]) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < row.length; i++) {
      const a = i >= bpp ? row[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      row[i] = (row[i] + ((a + b) >> 1)) & 0xff;
    }
  } else if (type === 4) {
    for (let i = 0; i < row.length; i++) {
      const a = i >= bpp ? row[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = i >= bpp && prev ? prev[i - bpp] : 0;
      row[i] = (row[i] + paeth(a, b, c)) & 0xff;
    }
  }
}
// Filter one row (writes the filtered bytes into `out`, without the type byte).
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < cur.length; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      out[i] = (cur[i] - a) & 0xff;
    }
  } else if (type === 2) {
    for (let i = 0; i < cur.length; i++) {
      const b = prev ? prev[i] : 0;
      out[i] = (cur[i] - b) & 0xff;
    }
  } else if (type === 3) {
    for (let i = 0; i < cur.length; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      out[i] = (cur[i] - ((a + b) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < cur.length; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = i >= bpp && prev ? prev[i - bpp] : 0;
      out[i] = (cur[i] - paeth(a, b, c)) & 0xff;
    }
  }
}

// ---------- PNG decode (to RGBA) ----------
const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function decodePng(buf: Uint8Array): { rgba: Uint8Array; width: number; height: number } {
  let off = 8; // signature
  let width = 0, height = 0, bitDepth = 0, colourType = 0, interlace = 0;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  while (off + 8 <= buf.length) {
    const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
    const len = dv.getUint32(off);
    const type = String.fromCharCode(buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7]);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      width = dv.getUint32(off + 8); height = dv.getUint32(off + 12);
      bitDepth = data[8]; colourType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    off += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG (bit depth / interlace)');
  const bpp = CHANNELS[colourType];
  const raw = inflateSync(concat(idat));
  const stride = width * bpp;
  const samples = new Uint8Array(width * height * bpp);
  let p = 0;
  let prev: Uint8Array | null = null;
  for (let y = 0; y < height; y++) {
    const ftype = raw[p++];
    const row = raw.subarray(p, p + stride);
    unfilterRow(ftype, row, prev, bpp);
    samples.set(row, y * stride);
    prev = row;
    p += stride;
  }
  // Expand to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  for (let i = 0, s = 0, d = 0; i < width * height; i++, s += bpp, d += 4) {
    if (colourType === 6) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = samples[s + 3];
    } else if (colourType === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255;
    } else if (colourType === 0) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s]; rgba[d + 2] = samples[s]; rgba[d + 3] = 255;
    } else if (colourType === 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s]; rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1];
    } else if (colourType === 3) {
      const idx = samples[s];
      rgba[d] = plte![idx * 3]; rgba[d + 1] = plte![idx * 3 + 1]; rgba[d + 2] = plte![idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------- image analysis & forms ----------
type Colour = { rgba: number[]; word: number; count: number };
function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  let many = false;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c)! };
    });
  }
  return { opaque, grey, colours };
}
// The one fully transparent value the image may key by tRNS instead of alpha.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba: Uint8Array, colours: Colour[], order: 'count' | 'luminance'): { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array } {
  const lum = (c: Colour) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i])!;
  return { plte, trns, indices };
}
type Form = { colourType: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; filters: (number | 'minsum' | 'pairs' | 'brute')[] };
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance'] as const) {
      const p = paletteForm(rgba, colours, order);
      forms.push({
        colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns,
        filters: order === 'count' ? [0] : [0, 'minsum', 'brute'],
      });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct]!;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}

// ---------- filter selection ----------
// Signed-sum heuristic cost of a filtered row (PNG spec 12.8: minimum sum of
// absolute values, here signed for speed, as in the reference screen).
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : v - 256;
  }
  return Math.abs(s);
}
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const BRUTE_CONTEXT = 32768;
function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: number | 'minsum' | 'pairs' | 'brute'): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      trial[t][0] = t;
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}
// Pick the best (form, filter) by zlib level 6 size including PLTE/tRNS cost.
function screen(rgba: Uint8Array, width: number, height: number): { form: Form; data: Uint8Array } {
  let best: { form: Form; data: Uint8Array; bytes: number } | null = null;
  for (const form of formsOf(rgba)) {
    const chunks = (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(data, SCREEN).length + chunks;
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  return { form: best!.form, data: best!.data };
}
function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const out = new Uint8Array(13);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, width); dv.setUint32(4, height);
  out[8] = 8; out[9] = colourType; out[10] = 0; out[11] = 0; out[12] = 0;
  return out;
}
function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const parts: Uint8Array[] = [new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10])];
  parts.push(chunk('IHDR', ihdrOf(width, height, form.colourType)));
  if (form.plte !== null) parts.push(chunk('PLTE', form.plte));
  if (form.trns !== null) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  return concat(parts);
}

// ---------- WASM deflate ----------
type WasmExports = {
  memory: WebAssembly.Memory;
  inputPtr(n: number): number;
  outputPtr(): number;
  compress(n: number, iterations: number, maxChain: number, good: number, splitEvery: number, stride: number): number;
};
let wasm: WasmExports | null = null;
async function loadWasm(): Promise<WasmExports> {
  if (wasm) return wasm;
  const bytes = readFileSync(join(HERE, 'deflate3.wasm'));
  const mod = await WebAssembly.instantiate(bytes, {
    env: { abort(_m: number, _f: number, l: number, c: number): never { throw new Error(`wasm abort ${l}:${c}`); } },
  });
  wasm = mod.instance.exports as unknown as WasmExports;
  return wasm;
}
function zlibWrap(raw: Uint8Array, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(raw, 2);
  const ad = adler32(data);
  out[raw.length + 2] = (ad >>> 24) & 0xff;
  out[raw.length + 3] = (ad >>> 16) & 0xff;
  out[raw.length + 4] = (ad >>> 8) & 0xff;
  out[raw.length + 5] = ad & 0xff;
  return out;
}

// ---------- main ----------
// Tuned for the 60 s / 1 CPU budget: chain 256 and 2 cost iterations keep the
// whole set of 8 in ~40 s on one CPU while staying within ~1% of the slower
// (chain 2048, 3 iterations) configuration.
const CHAIN = 256;
const ITERATIONS = 2;
const SPLIT_EVERY = 131072;

async function run(): Promise<void> {
  const ex = await loadWasm();
  const ids = readdirSync(IN_DIR).sort();
  for (const id of ids) {
    const { rgba, width, height } = decodePng(readFileSync(join(IN_DIR, id, 'image.png')));
    const { form, data } = screen(rgba, width, height);
    const stride = width * form.bpp + 1;
    const ip = ex.inputPtr(data.length);
    new Uint8Array(ex.memory.buffer).set(data, ip);
    const outLen = ex.compress(data.length, ITERATIONS, CHAIN, 64, SPLIT_EVERY, stride);
    const op = ex.outputPtr();
    const raw = new Uint8Array(ex.memory.buffer).slice(op, op + outLen);
    const png = pngOfForm(width, height, form, zlibWrap(raw, data));
    mkdirSync(join(OUT_DIR, id), { recursive: true });
    writeFileSync(join(OUT_DIR, id, 'image.png'), png);
  }
}

await run();
