# Triage: defect diagnosis under answer-entropy (naive)

**Domain:** software engineering (competing explanations)
**Provider:** offline replay provider (scripted, seeded, no model calls) (4 calls)

## Phases

- Present: 3 hypotheses with priors [0.25, 0.25, 0.5]; 4 candidate questions; policy = answer-entropy (naive)
- Policy comparison (exact rollout): answer-entropy (naive) = inf expected calls; posterior-info-gain = 1.500 expected calls; exact-elimination (obstruction-directed) = 1.500 expected calls; 
- Round 0: asked `test.binning` -> `bin2`; eliminated []; live: ["stale-cache", "worker-race", "retry-policy"]
- Round 1: asked `test.soft-evidence` -> `a`; eliminated []; live: ["stale-cache", "worker-race", "retry-policy"]
- Round 2: asked `test.serialize` -> `no`; eliminated ["retry-policy"]; live: ["stale-cache", "worker-race"]
- Round 3: asked `test.duplog` -> `yes`; eliminated ["stale-cache"]; live: ["worker-race"]
- Conclude: hypothesis `worker-race` isolated by exact elimination chain (confidence never consulted; correctness established by source-bound zeros only)

## Exact verdicts

- [VERIFIED] discrete exhaustive check passed over 4 cases

## Unresolved obligations

- none

## Retained alternatives

- none

## Receipts digest

`f6e2b106514c26bd`
