# Benchmark results

Machine: sandbox (2 cores). Compiled in release mode. Zero dependencies.

## Search over reasoning histories (candidate pools)

200 instances, 64 candidates, evaluation budget 8 per instance.

| family | beam | retention | spectral |
|---|---|---|---|
| stressed (unique counterexample on low-utility path) | 0/200 | 200/200 | 10/200 |
| random (utility everywhere random) | 20/200 | 200/200 | 199/200 |

Reading: retention search evaluates one candidate per protected-signature class
(renormalization-consistent pruning), so a unique-signature counterexample is
always found within #classes evaluations, while beam search discards it by
immediate utility. On the random family the gap closes. This is better classical
search enriched by the density representation of distinctness; no quantum
speedup is claimed.

## Next-question policies (expected questions to exact isolation)

| policy | expected calls |
|---|---|
| answer-entropy (naive) | inf |
| posterior-info-gain | 1.500 |
| exact-elimination (obstruction-directed) | 1.500 |

(The answer-entropy policy in isolation re-asks the maximal-entropy question;
the engine loop forbids re-asking, so the observed scripted run takes 4 calls vs
2 under exact elimination — see receipts/engine_triage_*.md.)

## Kernel timings (release, medians of 3 runs)

| kernel | time |
|---|---|
| KCBS witness (5 projectors + exhaustive classical bound) | 1.457 ms |
| brute-force SAT triangle (3 vars, 6 clauses + core) | 0.008 ms |
| Uhlmann fidelity (2x2, Denman-Beavers) | 0.020 ms |
| 20 benchmark instances (3 strategies x 2 families) | 52.472 ms |
