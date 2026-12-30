# Recovery receipt, round 1

AuthorityEffect: None.

## Coverage

| Measure | Value |
|---|---|
| Source files | 25 ([SOURCE_INVENTORY.tsv](SOURCE_INVENTORY.tsv), SHA-256 each) |
| Source bytes / lines | 6,086,712 / 120,292 |
| Lines without a disposition | 0 (`./check_coverage.sh`: 25 OK) |
| Section rows | 1,521 |
| Claims | 2,170 |
| Claim history: corrected / refuted / superseded | 190 / 136 / 11 |
| Disposition DUPLICATE / SUBSUMED | 97 / 76 |
| Disposition OPEN | 123 |
| Retained or repairable, not machine checked | 1,530 |
| Ledger claims with a checked entry | 39 |

Dispositions are first-pass. "Read" means one Sonnet reader per chunk, not an adjudication.

## Lean

| Measure | Value |
|---|---|
| Toolchain | Lean 4.35.0, core only, no imports |
| Command | `lean <file>` for each `0*.lean` |
| Result | 9 of 9 exit 0 |
| Theorems (incl. countermodels) / definitions | 113 / 61 |
| `sorry`, `admit`, new `axiom`, `native_decide` | none |
| Axioms used | `propext`, `Quot.sound`, `Classical.choice` only |
| Size | 87 KB (1.4% of the sources; not a completeness measure) |

The files stand alone and are not part of any Lake target.
No `008` module: the resource mathematics is in the ledger only.

## Experiments

The `1_hy` harness and the Gemini R3 script were run by a reader. A few exact finite
checks were rerun (listed in [READER_NOTES.md](READER_NOTES.md)). Other historical
"checked" or "verified" statements were not replayed and have no receipt here.

## Sources retired on this branch

24 files: `foundations_v0.1`, `v1`, `v2`, `v3`, `v3.1`, `v4`; `extracted_mathematics.lean`;
the six `aleph_38` prompt and response files; `aleph_and_witnessed_choice.md`;
anhypostatic `v000`–`v006`; `foundations_review_0.md`, `alephir_discussion.md`,
`convergence_001.md`. All are readable with `git show e3109821f4:<path>` (a commit on `main`).

The last three reached `main` while this round ran; their content matches what was read.

Kept: `AnomalonTransfer.lean` (compiled Lean, not yet ported).

Older documents that cite retired files by name were left as they are:
`anomalon_v000/paper.md`, `anomalon_v000/docs/coverage_ledger.md`, `atlas/ANA-000-ALEPH`.
The Lean added under `anomalon_v000/lean` on `main` was not compared with this batch.

## Reused from `fm/lean`

`recoverable_iff_fiberConstant`, `thetaFam_congr`, `thetaFam_largest`,
`helly_pairwise_share`, `helly_no_common_action`.
