# DER-9115: LGGR Volume I E11 NGD exposure decomposition

For every finite list of supplied Boolean verdict triples, local-green occurrences split into locally-and-globally-green (LGG) and negative gluing defect (NGD) occurrences:

local-pass count = LGG count + NGD count.

Consequently NGD count is at most local-pass count, zero local exposure implies zero NGD, and positive NGD implies positive local exposure. The full source leaf also retains the pointwise local-green iff LGG-or-NGD statement. Empty lists and repeated occurrences remain valid. A conditional NGD rate needs positive local exposure; a zero denominator is not a zero rate.

## Exact source preservation and Omega reuse

LGGR is pinned at `5a132051a6ca5f44eed0d3e72c964d524b04208f`, and current remote Omega main at `0fe1da579f0bb67baf650fe6ee79447f995c61bc`. This slice is stacked on E10 PR #148 at `cb25eed03fde81265d8eb395f769de846f779279`. The [custody record](der_9115/evidence/source_custody.json) binds the exact source leaf, both root editions, manuscript, ledger, adapters and executable inputs. The published archive remains unchanged.

The [active module](../../../lean4/WitnessedDifference/LggrINgdExposure.lean) retains both source definitions, four of the five leaf proof terms and the full root statement/delegation unchanged after LF normalization. The original count-decomposition induction uses a broad simplifier and elaborates with `Classical.choice`. It remains preserved in the archive and [historical replay](../../../lean4/DerivationSources/N09Information/Der9115/Evidence/LegacyProofAudit.lean); the active proof of the unchanged statement uses an explicit eight-case pointwise identity and additive induction. No statement or conclusion is weakened. The [historical log](der_9115/evidence/legacy_proof_audit.txt) records one axiom-free declaration and five using `propext`, `Classical.choice` and `Quot.sound`, including the root delegation.

A separate bridge transports the existing Omega `ngd_le_local_passes` theorem through the exact E1 class-count/NGD and E2 local-count adapters. Exact predicate and count maps also identify source LGG with Omega local-and-global green. All nine active declarations are checked: three axiom-free and six using only `propext` and `Quot.sound`. [Full types](der_9115/evidence/theorem_types.txt) and the [source-bound receipt](der_9115/evidence/lean.json) record these statements and dependencies. The original import context through E10 is retained.

## Independent Rust and actual Lean execution

The [Rust kernel](../../../code/rust/math/information_theory/information/lggr_ngd_exposure.rs) counts local, LGG and NGD by separate Boolean predicates. It checks local count against list size, additive decomposition and arithmetic overflow for supplied count records. These arithmetic checks alone do not identify an actual trace list; a balanced but false record is explicitly retained as a negative example for that inference.

Conditional NGD returns no rate when the local count is zero. Positive local counts yield an exact rational NGD/local value in [0,1]. These values are cross-checked against E1 on every nonempty sample. Tests cover all eight Boolean triples, empty input, positive/zero exposure, the distinction between undefined and zero rate, cancellation, reversal, duplicate multiplicity, invalid records and machine extrema.

Actual source/Omega [Lean replay](../../../lean4/DerivationSources/N09Information/Der9115/Evidence/E11Oracle.lean) covers all 37,449 ordered lists through length five, reusing the unchanged [E6](der_9110/evidence/comparison.tsv) and [E2](der_9106/evidence/comparison.tsv) occurrence tables. Rust freshly regenerates them and checks its independently counted local and NGD values against their entries. Its LGG count is compared with local-minus-NGD; Lean checks that same residue against the actual source and Omega LGG counters, as well as the additive split, bound, zero/positive implications, other class counts, signed sums and occurrence identity. No duplicate megabyte fixture is added. The finite replay supplements the arbitrary-list theorems.

Fifteen corrupted paired tables exercise the NGD bound, decomposition, length bound, LGG/NGD distinction, global verdicts, signed totals, false balanced records, class counts, identity, coverage and occurrence flags. Eleven [Lean mutants](../../../code/rust/checks/checks_g09/tests/test_lggr_ngd_exposure.rs) target all five source statements, the root, the Omega bound, both LGG maps and both source definitions. Each false variant is rejected and the original compiles. [Numerical execution](der_9115/evidence/numerical_execution.json), [raw log](der_9115/evidence/numerical_execution.txt), [validation](der_9115/evidence/validation.json) and [author review](der_9115/evidence/author_review.md) retain the actual checks and limits.

## Boundary

The DAG admits the Lean core host, supplied Boolean verdicts and finite-list carrier through OWE-01. Parents are DER-162, DER-9105, DER-9106, DER-9110 and DER-9114. Counts and exact arithmetic do not establish evaluator adequacy, nonbinary behavior or a physical measurement. The source-compatible conditional rate is separate from an all-sample failure rate. Remote-main integration and complete publication migration remain separate. The PR stays unmerged and LGGR deletion is disabled.
