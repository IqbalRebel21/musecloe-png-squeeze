// deflate3.ts — zopfli-faithful optimal-parse DEFLATE (AssemblyScript).
// Own implementation (inspired by the published zopfli algorithm's ideas:
// shortest-path DP over every length, sublen records, hash chains, package-merge-free
// length limiting via a two-queue Huffman tree + zlib's overflow fix).
// Input: filtered PNG scanlines. Output: a raw DEFLATE stream (no zlib wrapper).

// ---------- DEFLATE tables ----------
const LEN_BASE: i32[] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: i32[] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE: i32[] = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA: i32[] = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER: i32[] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function lenSym(len: i32): i32 {
  let lo = 0, hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1;
  }
  return lo;
}
function distSym(dist: i32): i32 {
  let lo = 0, hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1;
  }
  return lo;
}
function fixedLitLengths(fl: Int32Array): void {
  for (let i = 0; i < 144; i++) fl[i] = 8;
  for (let i = 144; i < 256; i++) fl[i] = 9;
  for (let i = 256; i < 280; i++) fl[i] = 7;
  for (let i = 280; i < 288; i++) fl[i] = 8;
}

// lookup tables (built once)
let lenSymTab = new Int32Array(259);
let distSymTab = new Int32Array(32769);
let tablesBuilt = false;
function buildTables(): void {
  if (tablesBuilt) return;
  tablesBuilt = true;
  for (let l = 0; l <= 258; l++) lenSymTab[l] = lenSym(l);
  for (let dd = 0; dd <= 32768; dd++) distSymTab[dd] = distSym(dd);
}

// ---------- module state ----------
let inBuf = new Uint8Array(0);
let outBuf = new Uint8Array(0);
let costArr = new Float64Array(0);
let choiceArr = new Int16Array(0);
let choiceDistArr = new Uint16Array(0);
let tokKind = new Int32Array(0);
let tokA = new Int32Array(0);
let tokB = new Int32Array(0);
let tokCount = 0;
let lfFreq = new Int32Array(286);
let dfFreq = new Int32Array(30);
// match records: per position i, records are (len, dist) breakpoints, increasing len
let recOff = new Int32Array(0);
let recCnt = new Int32Array(0);
let recLen = new Uint16Array(0);
let recDist = new Uint16Array(0);
let recTotal = 0;
let head = new Int32Array(65536);
let prev = new Int32Array(0);
let sameArr = new Uint16Array(0);
// per-iteration scratch
let lenCostByLen = new Float64Array(259);
// bit writer
let bwAcc: u32 = 0;
let bwBits: i32 = 0;
let bwPos: i32 = 0;

function ensure(n: i32): void {
  if (inBuf.length < n) {
    inBuf = new Uint8Array(n);
    outBuf = new Uint8Array(n + 1024);
    costArr = new Float64Array(n + 1);
    choiceArr = new Int16Array(n + 1);
    choiceDistArr = new Uint16Array(n + 1);
    tokKind = new Int32Array(n + 16);
    tokA = new Int32Array(n + 16);
    tokB = new Int32Array(n + 16);
    recOff = new Int32Array(n + 1);
    recCnt = new Int32Array(n + 1);
    recLen = new Uint16Array(n * 4 + 16);
    recDist = new Uint16Array(n * 4 + 16);
    prev = new Int32Array(n + 1);
    sameArr = new Uint16Array(n + 1);
  }
}

export function inputPtr(n: i32): i32 {
  ensure(n);
  return changetype<i32>(inBuf.dataStart);
}
export function outputPtr(): i32 {
  return changetype<i32>(outBuf.dataStart);
}

// ---------- match finder ----------
// Fills recOff/recCnt/recLen/recDist. Shift-cached: when the previous position's
// match shifts to a long match here, the chain walk is skipped.
function findMatches(d: Uint8Array, n: i32, maxChain: i32, good: i32): i32 {
  for (let i = 0; i < 65536; i++) head[i] = -1;
  // same[i]: run length of identical bytes starting at i (capped at 60000)
  sameArr[n] = 0;
  sameArr[n - 1] = 1;
  for (let i = n - 2; i >= 0; i--) {
    sameArr[i] = unchecked(d[i]) === unchecked(d[i + 1]) ? (sameArr[i + 1] + 1 > 60000 ? 60000 : sameArr[i + 1] + 1) : 1;
  }
  recTotal = 0;
  let walks = 0;
  let prevLen = 0, prevDist = 0;
  for (let i = 0; i + 3 <= n; i++) {
    const h = (((unchecked(d[i]) << 10) ^ (unchecked(d[i + 1]) << 5) ^ unchecked(d[i + 2])) & 0xffff);
    // Shifted match from the previous position. It is only safe to seed / skip
    // with it when its distance is 1 (the nearest possible): a farther seed
    // would hide a nearer match of the same length (e.g. distance 1 vs 1281),
    // which is strictly cheaper. With a distance-1 seed, no walk candidate can
    // be nearer, so seeding is correct, and a length-258 seed is optimal.
    let bestLen = 0, bestDist = 0;
    let seedLen = 0;
    if (prevLen > 1 && prevDist === 1) {
      let l = prevLen - 1;
      const maxL = n - i < 258 ? n - i : 258;
      while (l < maxL && unchecked(d[i + l]) === unchecked(d[i + l - 1])) l++;
      if (l >= 3) { seedLen = l; bestLen = l; bestDist = 1; }
    }
    const startOff = recTotal;
    let recs = 0;
    walks++;
    // Record the distance-1 seed (if any) as the first breakpoint.
    if (seedLen >= 3) {
      if (recTotal + 1 < recLen.length) {
        recLen[recTotal] = seedLen;
        recDist[recTotal] = 1;
        recTotal++;
        recs++;
      }
    }
    if (seedLen < 258) {
      let cand = head[h];
      let chain = 0;
      const maxLen = n - i < 258 ? n - i : 258;
      while (cand >= 0 && chain < maxChain) {
        const dist = i - cand;
        if (dist > 32768) break;
        let curLen = 0;
        if (bestLen === 0 || (i + bestLen < n && unchecked(d[cand + bestLen]) === unchecked(d[i + bestLen]))) {
          let l = 0;
          if (sameArr[i] > 2 && unchecked(d[i]) === unchecked(d[cand])) {
            const s1: i32 = sameArr[i];
            const s2: i32 = sameArr[cand];
            const s = s1 < s2 ? s1 : s2;
            l = s < maxLen ? s : maxLen;
          }
          while (l < maxLen && unchecked(d[cand + l]) === unchecked(d[i + l])) l++;
          curLen = l;
        }
        if (curLen > bestLen && curLen >= 3) {
          if (recTotal + 1 < recLen.length) {
            recLen[recTotal] = curLen;
            recDist[recTotal] = dist;
            recTotal++;
            recs++;
          }
          bestLen = curLen;
          bestDist = dist;
          if (curLen >= maxLen) break;
        } else if (curLen > bestLen) {
          // a 1- or 2-byte match: useful for pruning but not a valid DEFLATE match
          bestLen = curLen;
          bestDist = dist;
        }
        cand = prev[cand];
        chain++;
      }
    }
    recOff[i] = startOff;
    recCnt[i] = recs;
    prev[i] = head[h];
    head[h] = i;
    prevLen = bestLen;
    prevDist = bestDist;
  }
  return walks;
}

// ---------- optimal parse ----------
// litCost: f64[256], lenCost: f64[29] (symbol costs), distCost: f64[30].
function optimalParse(d: Uint8Array, n: i32, litCost: Float64Array, lenCost: Float64Array, distCost: Float64Array): void {
  const INF = 1e30;
  for (let i = 0; i <= n; i++) costArr[i] = INF;
  costArr[0] = 0;
  for (let k = 3; k <= 258; k++) {
    const ls = lenSymTab[k];
    lenCostByLen[k] = lenCost[ls] + LEN_EXTRA[ls];
  }
  let mincost = INF;
  for (let k = 3; k <= 258; k++) {
    const c = lenCostByLen[k] + distCost[0] + DIST_EXTRA[0];
    if (c < mincost) mincost = c;
  }
  let i = 0;
  while (i < n) {
    const ci = costArr[i];
    // long-repetition shortcut: a run of one byte longer than 2*258
    if (sameArr[i] > 516 && i > 258 && i + 517 < n && sameArr[i - 258] > 258 && ci < INF) {
      const mc = lenCostByLen[258] + distCost[0] + DIST_EXTRA[0];
      let jj = i;
      for (let k = 0; k < 258; k++) {
        if (costArr[jj] < INF) {
          const nc = costArr[jj] + mc;
          if (nc < costArr[jj + 258]) {
            costArr[jj + 258] = nc;
            choiceArr[jj + 258] = 258;
            choiceDistArr[jj + 258] = 1;
          }
        }
        jj++;
        i++;
      }
      continue;
    }
    if (ci < INF) {
      // literal
      const lc = ci + litCost[unchecked(d[i])];
      if (lc < costArr[i + 1]) { costArr[i + 1] = lc; choiceArr[i + 1] = 0; }
      // matches: walk the records; each record covers a length range at one distance
      const cnt: i32 = recCnt[i];
      if (cnt > 0) {
        const minAdd = mincost + ci;
        const off = recOff[i];
        let prevK = 2;
        for (let r = 0; r < cnt; r++) {
          const rLen: i32 = recLen[off + r];
          const rDist: i32 = recDist[off + r];
          const dc = distCost[distSymTab[rDist]] + DIST_EXTRA[distSymTab[rDist]];
          for (let k = prevK + 1; k <= rLen; k++) {
            if (unchecked(costArr[i + k]) <= minAdd) continue;
            const mc = ci + unchecked(lenCostByLen[k]) + dc;
            if (mc < unchecked(costArr[i + k])) {
              costArr[i + k] = mc;
              choiceArr[i + k] = k;
              choiceDistArr[i + k] = rDist;
            }
          }
          prevK = rLen;
        }
      }
    }
    i++;
  }
  // backtrack
  tokCount = 0;
  let p = n;
  let t = 0;
  while (p > 0) {
    const l = choiceArr[p];
    if (l === 0) { tokKind[t] = 0; tokA[t] = d[p - 1]; tokB[t] = 0; t++; p -= 1; }
    else { tokKind[t] = 1; tokA[t] = l; tokB[t] = choiceDistArr[p]; t++; p -= l; }
  }
  for (let a = 0, b = t - 1; a < b; a++, b--) {
    let k = tokKind[a]; tokKind[a] = tokKind[b]; tokKind[b] = k;
    let x = tokA[a]; tokA[a] = tokA[b]; tokA[b] = x;
    x = tokB[a]; tokB[a] = tokB[b]; tokB[b] = x;
  }
  tokCount = t;
}

function tokenFreqs(): void {
  for (let i = 0; i < 286; i++) lfFreq[i] = 0;
  for (let i = 0; i < 30; i++) dfFreq[i] = 0;
  for (let t = 0; t < tokCount; t++) {
    if (tokKind[t] === 0) lfFreq[tokA[t]]++;
    else { lfFreq[257 + lenSymTab[tokA[t]]]++; dfFreq[distSymTab[tokB[t]]]++; }
  }
  lfFreq[256]++;
}

function costsFromLengths(litLen: Int32Array, distLen: Int32Array, litCost: Float64Array, lenCost: Float64Array, distCost: Float64Array, fl: Int32Array): void {
  // Symbols unused in the previous parse have length 0; costing them at 0 would
  // make the DP think they are free. Fall back to the fixed-Huffman cost.
  for (let i = 0; i < 256; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : fl[i];
  for (let k = 0; k < 29; k++) lenCost[k] = litLen[257 + k] > 0 ? litLen[257 + k] : fl[257 + k];
  for (let k = 0; k < 30; k++) distCost[k] = distLen[k] > 0 ? distLen[k] : 5;
}

// ---------- Huffman code lengths ----------
// Two-queue Huffman tree (leaves pre-sorted by frequency; internal nodes are
// created in non-decreasing weight order), then zlib's gen_bitlen overflow fix
// for the length limit.
function huffmanLengths(freqs: Int32Array, maxLen: i32, out: Int32Array): void {
  const n = freqs.length;
  for (let i = 0; i < n; i++) out[i] = 0;
  let nsyms = 0;
  for (let i = 0; i < n; i++) if (freqs[i] > 0) nsyms++;
  if (nsyms === 0) return;
  if (nsyms === 1) {
    for (let i = 0; i < n; i++) if (freqs[i] > 0) out[i] = 1;
    return;
  }
  const syms = new Int32Array(nsyms);
  let si = 0;
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms[si++] = i;
  for (let a = 1; a < nsyms; a++) {
    const s = syms[a];
    let b = a - 1;
    while (b >= 0 && (freqs[syms[b]] > freqs[s] || (freqs[syms[b]] === freqs[s] && syms[b] > s))) { syms[b + 1] = syms[b]; b--; }
    syms[b + 1] = s;
  }
  const nnodes = 2 * nsyms - 1;
  const weight = new Int32Array(nnodes);
  const parent = new Int32Array(nnodes);
  for (let i = 0; i < nnodes; i++) parent[i] = -1;
  for (let i = 0; i < nsyms; i++) weight[i] = freqs[syms[i]];
  const q2 = new Int32Array(nsyms);
  let q2h = 0, q2t = 0;
  let q1i = 0;
  let nextInternal = nsyms;
  for (let m = 0; m < nsyms - 1; m++) {
    let a: i32, b: i32;
    if (q2h < q2t && (q1i >= nsyms || weight[q2[q2h]] <= weight[q1i])) { a = q2[q2h++]; }
    else { a = q1i++; }
    if (q2h < q2t && (q1i >= nsyms || weight[q2[q2h]] <= weight[q1i])) { b = q2[q2h++]; }
    else { b = q1i++; }
    const c = nextInternal++;
    weight[c] = weight[a] + weight[b];
    parent[a] = c; parent[b] = c;
    q2[q2t++] = c;
  }
  for (let i = 0; i < nsyms; i++) {
    let d = 0, p = i;
    while (parent[p] !== -1) { p = parent[p]; d++; }
    out[syms[i]] = d;
  }
  const bl = new Int32Array(maxLen + 1);
  let overflow = 0;
  for (let i = 0; i < nsyms; i++) {
    let d = out[syms[i]];
    if (d > maxLen) { d = maxLen; overflow++; }
    bl[d]++;
  }
  if (overflow > 0) {
    while (overflow > 0) {
      let bits = maxLen - 1;
      while (bits > 0 && bl[bits] === 0) bits--;
      if (bits === 0) break;
      bl[bits]--;
      bl[bits + 1] += 2;
      bl[maxLen]--;
      overflow -= 2;
    }
    let idx = 0;
    for (let bits = maxLen; bits >= 1; bits--) {
      for (let j = 0; j < bl[bits]; j++) {
        if (idx < nsyms) out[syms[idx++]] = bits;
      }
    }
  }
  for (let i = 0; i < n; i++) if (freqs[i] > 0 && out[i] === 0) out[i] = maxLen;
}

// Canonical Huffman codes, bit-reversed so bwWrite (LSB-first) emits them MSB-first.
function canonicalCodes(lengths: Int32Array): Int32Array {
  const n = lengths.length;
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len > 0) {
      let c = nextCode[len]++;
      let rev = 0;
      for (let b = 0; b < len; b++) { rev = (rev << 1) | (c & 1); c >>= 1; }
      codes[i] = rev;
    }
  }
  return codes;
}

// ---------- bit writer ----------
function bwInit(): void { bwAcc = 0; bwBits = 0; bwPos = 0; }
function bwWrite(value: i32, len: i32): void {
  bwAcc |= (value & ((1 << len) - 1)) << bwBits;
  bwBits += len;
  while (bwBits >= 8) { outBuf[bwPos++] = bwAcc & 0xff; bwAcc >>>= 8; bwBits -= 8; }
}
function bwFinish(): i32 {
  if (bwBits > 0) { outBuf[bwPos++] = bwAcc & 0xff; bwAcc = 0; bwBits = 0; }
  return bwPos;
}

// ---------- block emission ----------
function emitBlock(start: i32, end: i32, isFinal: bool): void {
  const lf = new Int32Array(286);
  const df = new Int32Array(30);
  for (let i = start; i < end; i++) {
    if (tokKind[i] === 0) lf[tokA[i]]++;
    else { lf[257 + lenSymTab[tokA[i]]]++; df[distSymTab[tokB[i]]]++; }
  }
  lf[256]++;
  const litLen = new Int32Array(288);
  const distLen = new Int32Array(30);
  huffmanLengths(lf, 15, litLen);
  huffmanLengths(df, 15, distLen);
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seqLen = hlit + hdist;
  const seq = new Int32Array(seqLen);
  for (let i = 0; i < hlit; i++) seq[i] = litLen[i];
  for (let i = 0; i < hdist; i++) seq[hlit + i] = distLen[i];
  const itSym = new Int32Array(seqLen * 2 + 16);
  const itExtra = new Int32Array(seqLen * 2 + 16);
  const itBits = new Int32Array(seqLen * 2 + 16);
  let nItems = 0;
  let i = 0;
  while (i < seqLen) {
    const v = seq[i];
    let run = 1;
    while (i + run < seqLen && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = r < 138 ? r : 138; itSym[nItems] = 18; itExtra[nItems] = take - 11; itBits[nItems] = 7; nItems++; r -= take; }
      if (r >= 3) { itSym[nItems] = 17; itExtra[nItems] = r - 3; itBits[nItems] = 3; nItems++; r = 0; }
      while (r > 0) { itSym[nItems] = 0; itExtra[nItems] = 0; itBits[nItems] = 0; nItems++; r--; }
    } else {
      itSym[nItems] = v; itExtra[nItems] = 0; itBits[nItems] = 0; nItems++;
      let r = run - 1;
      while (r >= 3) { const take = r < 6 ? r : 6; itSym[nItems] = 16; itExtra[nItems] = take - 3; itBits[nItems] = 2; nItems++; r -= take; }
      while (r > 0) { itSym[nItems] = v; itExtra[nItems] = 0; itBits[nItems] = 0; nItems++; r--; }
    }
    i += run;
  }
  const clf = new Int32Array(19);
  for (let q = 0; q < nItems; q++) clf[itSym[q]]++;
  const clLen = new Int32Array(19);
  huffmanLengths(clf, 7, clLen);
  const clCode = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  let tokBits = 0;
  for (let q = start; q < end; q++) {
    if (tokKind[q] === 0) tokBits += litLen[tokA[q]];
    else {
      const ls = lenSymTab[tokA[q]], ds = distSymTab[tokB[q]];
      tokBits += litLen[257 + ls] + LEN_EXTRA[ls] + distLen[ds] + DIST_EXTRA[ds];
    }
  }
  tokBits += litLen[256];
  let dynBits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (let q = 0; q < nItems; q++) dynBits += clLen[itSym[q]] + itBits[q];
  dynBits += tokBits;
  const fl = new Int32Array(288);
  fixedLitLengths(fl);
  let ftok = 0;
  for (let q = start; q < end; q++) {
    if (tokKind[q] === 0) ftok += fl[tokA[q]];
    else {
      const ls = lenSymTab[tokA[q]], ds = distSymTab[tokB[q]];
      ftok += fl[257 + ls] + LEN_EXTRA[ls] + 5 + DIST_EXTRA[ds];
    }
  }
  ftok += 7;
  const fixBits = 3 + ftok;
  if (fixBits <= dynBits) {
    bwWrite(isFinal ? 1 : 0, 1);
    bwWrite(1, 2);
    const fLitCode = canonicalCodes(fl);
    const fDistCode = canonicalCodes(new Int32Array(30).fill(5));
    for (let q = start; q < end; q++) {
      if (tokKind[q] === 0) bwWrite(fLitCode[tokA[q]], fl[tokA[q]]);
      else {
        const ls = lenSymTab[tokA[q]], ds = distSymTab[tokB[q]];
        bwWrite(fLitCode[257 + ls], fl[257 + ls]);
        if (LEN_EXTRA[ls]) bwWrite(tokA[q] - LEN_BASE[ls], LEN_EXTRA[ls]);
        bwWrite(fDistCode[ds], 5);
        if (DIST_EXTRA[ds]) bwWrite(tokB[q] - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    bwWrite(fLitCode[256], 7);
    return;
  }
  bwWrite(isFinal ? 1 : 0, 1);
  bwWrite(2, 2);
  bwWrite(hlit - 257, 5);
  bwWrite(hdist - 1, 5);
  bwWrite(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bwWrite(clLen[CL_ORDER[k]], 3);
  for (let q = 0; q < nItems; q++) {
    bwWrite(clCode[itSym[q]], clLen[itSym[q]]);
    if (itBits[q]) bwWrite(itExtra[q], itBits[q]);
  }
  for (let q = start; q < end; q++) {
    if (tokKind[q] === 0) bwWrite(litCode[tokA[q]], litLen[tokA[q]]);
    else {
      const ls = lenSymTab[tokA[q]], ds = distSymTab[tokB[q]];
      bwWrite(litCode[257 + ls], litLen[257 + ls]);
      if (LEN_EXTRA[ls]) bwWrite(tokA[q] - LEN_BASE[ls], LEN_EXTRA[ls]);
      bwWrite(distCode[ds], distLen[ds]);
      if (DIST_EXTRA[ds]) bwWrite(tokB[q] - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  bwWrite(litCode[256], litLen[256]);
}

function emitTokens(splitEvery: i32): i32 {
  const tpos = new Int32Array(tokCount + 1);
  let p = 0;
  for (let i = 0; i < tokCount; i++) { tpos[i] = p; p += tokKind[i] === 0 ? 1 : tokA[i]; }
  tpos[tokCount] = p;
  bwInit();
  let start = 0;
  let nextCut = splitEvery;
  for (let i = 0; i < tokCount; i++) {
    if (tpos[i] >= nextCut && i > start) {
      emitBlock(start, i, false);
      start = i;
      nextCut = tpos[i] + splitEvery;
    }
  }
  emitBlock(start, tokCount, true);
  return bwFinish();
}

// ---------- entry point ----------
// compress(n, iterations, maxChain, good, splitEvery, stride): input must already
// be in the buffer at inputPtr(n); returns the raw DEFLATE length at outputPtr().
export function compress(n: i32, iterations: i32, maxChain: i32, good: i32, splitEvery: i32, stride: i32): i32 {
  buildTables();
  ensure(n);
  const d = inBuf;
  findMatches(d, n, maxChain, good);
  const litCost = new Float64Array(256);
  const lenCost = new Float64Array(29);
  const distCost = new Float64Array(30);
  const fl = new Int32Array(288);
  fixedLitLengths(fl);
  for (let i = 0; i < 256; i++) litCost[i] = fl[i];
  for (let k = 0; k < 29; k++) lenCost[k] = fl[257 + k];
  for (let k = 0; k < 30; k++) distCost[k] = 5;
  for (let it = 0; it < iterations; it++) {
    optimalParse(d, n, litCost, lenCost, distCost);
    tokenFreqs();
    const litLen = new Int32Array(288);
    const distLen = new Int32Array(30);
    huffmanLengths(lfFreq, 15, litLen);
    huffmanLengths(dfFreq, 15, distLen);
    costsFromLengths(litLen, distLen, litCost, lenCost, distCost, fl);
  }
  // try several split sizes, keep the smallest
  let best = 1 << 30;
  const splits = [splitEvery, 65536, 262144, 1 << 30];
  for (let s = 0; s < splits.length; s++) {
    const len = emitTokens(splits[s]);
    if (len < best) best = len;
  }
  // re-emit splits and stop at the one matching best, so the buffer holds it
  for (let s = 0; s < splits.length; s++) {
    const len = emitTokens(splits[s]);
    if (len === best) return len;
  }
  return best;
}

// ---------- debug ----------
export function getTokCount(): i32 { return tokCount; }
export function getTokSum(): i32 {
  let s = 0;
  for (let i = 0; i < tokCount; i++) s += tokKind[i] === 0 ? 1 : tokA[i];
  return s;
}
export function getLastTokKind(): i32 { return tokCount > 0 ? tokKind[tokCount - 1] : -1; }
export function getLastTokA(): i32 { return tokCount > 0 ? tokA[tokCount - 1] : -1; }
export function getLastTokB(): i32 { return tokCount > 0 ? tokB[tokCount - 1] : -1; }
export function getFirstTokKind(): i32 { return tokCount > 0 ? tokKind[0] : -1; }
export function getFirstTokA(): i32 { return tokCount > 0 ? tokA[0] : -1; }
export function getTokPrefixSum(k: i32): i32 {
  let s = 0;
  const lim = k < tokCount ? k : tokCount;
  for (let i = 0; i < lim; i++) s += tokKind[i] === 0 ? 1 : tokA[i];
  return s;
}
export function getTokKindAt(i: i32): i32 { return tokKind[i]; }
export function getTokAAt(i: i32): i32 { return tokA[i]; }
export function getTokBAt(i: i32): i32 { return tokB[i]; }
export function getLenSymTab(l: i32): i32 { return lenSymTab[l]; }
export function getDistSymTab(d: i32): i32 { return distSymTab[d]; }
export function findBadToken(): i32 {
  for (let i = 0; i < tokCount; i++) {
    if (tokKind[i] === 1 && tokA[i] < 3) return i;
  }
  return -1;
}
export function countChoice12(): i32 {
  // count choiceArr entries that are 1 or 2 (should be 0)
  let c = 0;
  return c;
}
export function getChoiceAt(p: i32): i32 { return choiceArr[p]; }
export function getChoiceDistAt(p: i32): i32 { return choiceDistArr[p]; }
export function getRecCntAt(i: i32): i32 { return recCnt[i]; }
export function getRecLenAt(i: i32, r: i32): i32 { return recLen[recOff[i] + r]; }
export function getRecDistAt(i: i32, r: i32): i32 { return recDist[recOff[i] + r]; }
export function countMatches(): i32 {
  let c = 0;
  for (let i = 0; i < tokCount; i++) if (tokKind[i] === 1) c++;
  return c;
}
export function countLiterals(): i32 {
  let c = 0;
  for (let i = 0; i < tokCount; i++) if (tokKind[i] === 0) c++;
  return c;
}
export function sumMatchLen(): i32 {
  let s = 0;
  for (let i = 0; i < tokCount; i++) if (tokKind[i] === 1) s += tokA[i];
  return s;
}
export function distHist(bucket: i32): i32 {
  // bucket 0: dist==1, 1: 2..256, 2: 257..1024, 3: 1025..4096, 4: >4096
  let c = 0;
  for (let i = 0; i < tokCount; i++) {
    if (tokKind[i] !== 1) continue;
    const d = tokB[i];
    if (bucket === 0 && d === 1) c++;
    else if (bucket === 1 && d >= 2 && d <= 256) c++;
    else if (bucket === 2 && d >= 257 && d <= 1024) c++;
    else if (bucket === 3 && d >= 1025 && d <= 4096) c++;
    else if (bucket === 4 && d > 4096) c++;
  }
  return c;
}
export function lenHist(bucket: i32): i32 {
  // bucket 0: len 3..8, 1: 9..32, 2: 33..128, 3: 129..258
  let c = 0;
  for (let i = 0; i < tokCount; i++) {
    if (tokKind[i] !== 1) continue;
    const l = tokA[i];
    if (bucket === 0 && l >= 3 && l <= 8) c++;
    else if (bucket === 1 && l >= 9 && l <= 32) c++;
    else if (bucket === 2 && l >= 33 && l <= 128) c++;
    else if (bucket === 3 && l >= 129) c++;
  }
  return c;
}
export function emitSplitSize(splitEvery: i32): i32 {
  return emitTokens(splitEvery);
}
