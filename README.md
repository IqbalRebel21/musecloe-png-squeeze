[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/IqbalRebel21/musecloe-png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/IqbalRebel21/musecloe-png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

# PNG Squeezer

Squeeze 1280×720 screenshots into the smallest lossless PNG. Entry for the
[make.fun bounty](https://make.fun/bounty/png-squeeze-01-run-20261127)
(`png-squeeze-01-run-20261127`).

## How it works

`main.ts` (Node 22, runs as `node main.ts`) answers every instance in
`/input/<id>/image.png` and writes `/output/<id>/image.png`:

1. **Decode** the stored PNG to RGBA (own PNG decoder: chunk parsing,
   inflate, all five filters).
2. **Pick a form**: palette (by count or by luminance) when the image has at
   most 256 colours, grey / grey+alpha / RGB / RGBA otherwise, with a tRNS
   key when one fully transparent value applies. Each form is tried with
   several per-row filter strategies (fixed 0/1/2/4, minimum-sum, fewest
   distinct byte pairs, and per-row brute force weighed by zlib); the
   smallest by zlib level 6 (including PLTE/tRNS cost) wins.
3. **Compress** the filtered bytes with a custom optimal-parse DEFLATE
   (`deflate3.wasm`, compiled from `deflate3.ts` in this repo): hash-chain
   match finding that records, for every position, the nearest distance for
   every match length (sublen records); a shortest-path DP over every length
   with Huffman-cost feedback over two iterations; length-limited Huffman
   codes via a two-queue tree plus the zlib overflow fix; several DEFLATE
   block splits, keeping the smallest. Fully deterministic.
4. **Write** the PNG (IHDR, PLTE, tRNS, one IDAT zlib stream, IEND).

## Files

- `main.ts` — the entrypoint (see above).
- `deflate3.ts` — the AssemblyScript source of the DEFLATE core.
- `deflate3.wasm` — the compiled core (~11 KB), loaded by `main.ts`.
- `LICENSE` — MIT.

## Local run (practice set)

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice-set score (kit scorer): **734,642 / 1,000,000** with the shipped
tuning (chain 256, 2 cost iterations, whole set in ~39 s on one CPU).
Per-instance: 740,515 / 737,987 / 722,043 / 742,373 / 755,285 / 722,252 /
722,010 / 734,675. Deterministic: two runs produce byte-identical outputs.
