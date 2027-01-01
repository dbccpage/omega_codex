# Regge Walk 2 | Controlled compression

All four prompts passed all three spin-2 trials. Short cuts Full from 344 to
112 Unicode code points (67.4%) and from 159 to 116 billed input tokens
(27.0%). The 20 calls cost $0.0196157700 of the $0.08 limit. Completion length
varied, so shorter input did not ensure lower cost.

| Prompt | Characters | Input tokens | Recall j=2 | j=3 | j=4 | Mean seconds (5 calls) | USD (5 calls) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Full | 344 | 159 | 3/3 | 1/1 | 1/1 | 41.54 | 0.0047923875 |
| Compact | 196 | 136 | 3/3 | 1/1 | 1/1 | 41.88 | 0.00492678 |
| Glyph | 154 | 129 | 3/3 | 1/1 | 1/1 | 43.40 | 0.0048152925 |
| Short | 112 | 116 | 3/3 | 1/1 | 1/1 | 43.46 | 0.00508131 |

## Interpretation

- **Recall** measures recovery of the original instance. Three passes
  qualify a prompt for this screen. They give no reliability guarantee.
- **Generalization** had 8/8 exact passes on spins held out of prompt selection.
  Each assignment had one trial per prompt. These spins were unseen in the
  screening calls. Prior exposure in training is unknown.
- **Transfer** would require a different mathematical demand. Changing j
  alone tests the same identity. No transfer test ran.
- **Discovery** requires an independently checked new result. None claimed.

## Method and evidence

The three-trial instruction superseded the five-block proposal in WALK2.md.
The baseline is commit 082ae1c30a9a0aec0b422940b8ed4be32b0bf8bb.
screen.py checks the SHA-256 digests of PonzanoRegge.py and walk2.py.
The shortest qualifying initial prompt was Glyph. Short retains the math
and compresses the output instructions. This is the shortest tested here.
All qualifying prompts advanced unchanged except for j.

OpenRouter served deepseek/deepseek-v4.1-flash-1214 via Baidu, temperature
0.3, high reasoning, limit 32,000 completion tokens. Each call used a
fresh single user message with zero supplied system and dictionary tokens.
The provider reports user input including chat framing as one count.
Total billed input was 2700 tokens and output was 217278 tokens, including reasoning.
No examples, expected values, source files, tools, receipts or prior messages
were sent. Three workers ran independent requests. Direct connections
failed before reaching the API during setup. The metered run used the
environment proxy, with no retries or provider fallback.

[Receipts](screen/) are named by variant, spin and trial. Each stores the
request, raw visible assistant text, provider usage, latency in seconds,
cost in USD and per-position checks for W and T plus the two final values.
A pass requires normal completion and the frozen scorer accepting the
entire answer. Malformed output earns no credit. To replay a response
offline from this directory, run

    python -c 'import json, walk2; r=json.load(open("screen/short-2-1.json")); print(walk2.score(r["raw_response"], r["spin"]))'

The live driver is one-shot
and its stages are initial, rewrite and holdout.
