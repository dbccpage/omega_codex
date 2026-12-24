# DER-9122 — LGGR Volume I E18: global-failure partition

E18: every list of supplied Boolean verdict triples has global-failure count equal to NGD count plus LRGR count. The three supporting source proof texts and published root are retained unchanged; the exact predicates and counters are identified with current Omega, and failures_eq_ngd_add_lrgr is reused through the existing E1/E2 count adapters. Pointwise classes are disjoint and cover exactly global failures. The strict inequality NGD < failures is equivalent to an LRGR occurrence; the legacy helper deliberately requires both NGD and LRGR occurrences. Fourteen active declarations: eight axiom-free and six using propext plus Quot.sound. Rust and actual Lean check all 37,449 Boolean lists of lengths 0..5 using the retained E6/E2 occurrence tables. Rust separately preserves the exact historical four-trace fixture and empty-input/both-witness refusals, checks duplicate occurrences and rejects inconsistent or overflowing supplied counts. The count theorem includes empty lists; the legacy report API does not. No evaluator adequacy, external truth classifier, physical result or complete publication migration is inferred. LGGR deletion remains disabled.

## Exact source and Omega reuse

LGGR source 5a132051a6ca5f44eed0d3e72c964d524b04208f and Omega remote main 0fe1da579f0bb67baf650fe6ee79447f995c61bc are pinned. E18 is stacked on E17 PR #155 at 5dcc0314ce8c46d7d2c73382cb40ea80226dd051. Rung R4 records a finite count/readout distinction on admitted Boolean evaluations. The mathematical prerequisites are DER-162 and the source/count adapters retained by E1/E2. The E6/E2 tables are reused as executable evidence.

The four source definitions isLRGRTriple, isGlobalFailureTriple, globalFailureCount and lrgrCount are unchanged. All three supporting leaf proof texts (pass/failure complement, pointwise indicator split, arbitrary-list count split) and the E18 root delegation are unchanged after LF normalization. Explicit source_lrgr/source_failure and count adapters identify their values with current Omega. source_partition_from_omega applies the existing failures_eq_ngd_add_lrgr theorem to the mapped list.

The 14 active declarations comprise eight axiom-free and six with propext plus Quot.sound. Historical replay of the four unchanged proof texts in the retained E1/E2 definition context has one axiom-free and three with propext plus Quot.sound. The original whole-paper root inventory reports Classical.choice as well; it remains preserved separately. This slice does not claim a fresh build of the entire original paper or overwrite that earlier inventory.

## Count and API boundaries

Global failure is the complement of the supplied global Boolean verdict. NGD is local-green/global-red, LRGR is local-red/global-red; they are disjoint and cover exactly global failure. Counts are over occurrences, including duplicates. Empty lists satisfy all three zero counts.

The strict inequality NGD < failures is equivalent to an LRGR occurrence; a list containing only LRGR illustrates that NGD positivity is unnecessary for this inequality. The published helper nevertheless requires both NGD and LRGR witnesses. Rust preserves that guard and the published empty-input refusal. The exact four-trace fixture is [(1,1,0),(0,0,0),(1,1,1),(0,1,1)], giving (failure,NGD,LRGR)=(2,1,1). Its helper returns true, an NGD-only list is refused, and empty input is refused. Raw counts remain available on empty lists.

The supplied-count validator checks both additive equations with checked arithmetic. It does not infer a real sample or evaluator from a valid count record. Exhaustive small-record tests and usize overflow controls reject inconsistent records.

## Executable evidence

Three Rust tests pass, including actual Lean on all 37,449 ordered Boolean lists of lengths 0..5, repeats and empty input. Independently counted failure/NGD/LRGR values are checked against regenerated existing E6/E2 occurrence tables; no duplicate large fixture is introduced. Lean evaluates the actual source and Omega counters, pointwise classifiers, positive-count witnesses, signed counts and occurrence fields. Twenty corrupted table pairs are rejected, including a balanced false packet, invalid counts, changed occurrence fields, row order and missing coverage. Sixteen false Lean variants cover all 14 active declarations and both failure-class definitions.

The full archived leaf 22 is preserved. Its remaining DetectorAdequacy, false-red and structural-guard claims, blind-spot capacity and BSC-CERT are not discharged by E18. All published papers and earlier receipts remain unchanged.

## Evidence links

- [Lean](../../../lean4/WitnessedDifference/LggrIGlobalFailure.lean), [receipt](der_9122/evidence/lean.json), [types/axioms](der_9122/evidence/theorem_types.txt).
- [Source custody](der_9122/evidence/source_custody.json), [historical replay](../../../lean4/DerivationSources/N09Information/Der9122/Evidence/LegacyProofAudit.lean), [historical log](der_9122/evidence/legacy_proof_audit.txt), [legacy checker reference](der_9122/evidence/legacy_checker_reference.json).
- [Rust](../../../code/rust/math/information_theory/information/lggr_global_failure.rs), [mutation/custody checks](../../../code/rust/checks/checks_g09/tests/test_lggr_global_failure.rs), [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9122/Evidence/E18Oracle.lean), [E6 table](der_9110/evidence/comparison.tsv), [E2 table](der_9106/evidence/comparison.tsv).
- [Numerical execution](der_9122/evidence/numerical_execution.json), [validation](der_9122/evidence/validation.json), [author review](der_9122/evidence/author_review.md), [gated receipt](../integration/verification/evidence/gated_execution_receipts/test_lggr_global_failure.json).
- [Atlas](../../../atlas/documentation/claims_and_dag/atlas.md), [ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9122), [DAG](../../derivation_dag.json), [spine](../../codex_spine.json).
