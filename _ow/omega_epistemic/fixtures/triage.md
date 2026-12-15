# Fixture: the Triage problem (software engineering — competing explanations)

**Domain:** software engineering — diagnosing a defect across alternative
explanations.
**Engine entry:** `omega_epistemic --problem triage` → `engine::run_triage`.
**Provider:** offline replay (script: `test.serialize → no`,
`test.duplog → yes`, `test.binning → bin2`, `test.soft-evidence → a`).

## Hypotheses (dyadic priors)

| id | hypothesis | prior |
|---|---|---|
| h1 | `stale-cache` (a stale cache serves wrong data) | 1/4 |
| h2 | `worker-race` (two workers race on the same job) | 1/4 |
| h3 | `retry-policy` (the retry policy duplicates delivery) | 1/2 |

## Questions (answer distributions per hypothesis; 0.0 = source-bound impossibility)

| id | answers | h1 | h2 | h3 |
|---|---|---|---|---|
| `test.binning` | bin0..bin3 | uniform | uniform | uniform |
| `test.soft-evidence` | a,b,c | (.5,.25,.25) | (.25,.5,.25) | (.25,.25,.5) |
| `test.serialize` | yes,no | (0,1) | (0,1) | (1,0) |
| `test.duplog` | yes,no | (0,1) | (1,0) | (1,0) |

`test.binning` maximizes answer entropy (2 bits) with zero information gain
and zero elimination power. `test.serialize` and `test.duplog` carry
source-bound zeros: the only route to *certain* elimination.

## Engine behavior (receipted)

- Exact-elimination policy: `test.serialize → no` eliminates h3;
  `test.duplog → yes` eliminates h1; h2 isolated in **2 calls**.
- Naive answer-entropy policy: burns one call each on `test.binning` and
  `test.soft-evidence` (zero eliminations) before the decisive ones: **4 calls**.
- Exact expected-calls rollout: posterior-info-gain 1.5, exact-elimination
  1.5, answer-entropy infinite (in isolation it re-asks the maximal-entropy
  question; the loop forbids re-asking).
- Confidence is never consulted: correctness comes only from declared
  impossibilities (zeros), and soft likelihoods are recorded as diagnostics.
