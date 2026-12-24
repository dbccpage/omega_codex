# DER-9120 — LGGR Volume I E16: Boolean key obstruction

E16: no Boolean key exactly represents diagnostic equivalence on the eight supplied-verdict traces. All three source leaf statements and the published root are retained; one leaf proof term and the root are reused unchanged after LF normalization, and two leaf proofs are constructively adapted with originals replayed separately. Existing Omega no-Bool, no-Fin-3 and exact-Fin-4 results transfer across the source/target equivalence. Actual diagnostic quotient functions have checked inverse laws with Fin 4, unique on representatives and compatible with the Omega quotient. The published ledger says three-class diagnostic quotient; only the claim that three distinct classes suffice to rule out Bool is valid. The actual quotient has four classes, with fibers 3,3,1,1; this discrepancy is recorded without changing the publication. Nineteen active theorems: eight axiom-free, six using propext and five using propext plus Quot.sound. Rust enumerates all 72,353 two-, three- and four-valued trace keys. Actual Lean checks all 256 Boolean trace keys and 353 quotient readouts, with 33 corrupted tables rejected. The cost is the number of key values for exact diagnostic equality; no physical bit, evaluator adequacy or complete publication migration claim. LGGR deletion remains disabled.

## Exact source coverage

| Source item | Retained result | Proof treatment |
|---|---|---|
| three_pairwise_distinct_diagnostic_classes | 111, 110 and 000 are pairwise diagnostically distinct | Same statement; constructive decision |
| bool_dashboard_cannot_be_exact_diagnostic_dashboard | No exact Boolean trace key exists | Same statement; existing Omega pigeon_three |
| exact_diagnostic_dashboard_needs_non_bool_key | Every Boolean key fails exactness | Exact source proof term |
| E16_bool_dashboard_cannot_be_exact | Published root impossibility statement | Exact root delegation |

All original leaf proofs and the root are also replayed in their original prerequisite context. They use propext, Classical.choice and Quot.sound; the four active source/root declarations are axiom-free. The full active module has 19 declarations: eight axiom-free, six using propext only and five using propext plus Quot.sound.

## Published wording and the actual quotient

The unchanged published ledger, line 65, says “No Boolean key exactly represents the three-class diagnostic quotient.” Its valid no-Boolean conclusion is preserved. The proof exhibits three distinct classes, not exactly three classes. [The correction record](der_9120/evidence/claim_correction.json) binds the original line and its source hash to the four-class result. No paper, archived ledger or original proof is edited.

| Local | Global | Representative | Key | Fiber size |
|---|---|---|---:|---:|
| false | false | 000 | 0 | 3 |
| false | true | 001 | 1 | 3 |
| true | false | 110 | 2 | 1 |
| true | true | 111 | 3 | 1 |

These four absolute diagnostic classes differ from E15’s three defect-kind/packet classes. Task: exactly characterize diagnostic equality by key equality. Comparison class: two-, three- and four-valued keys on the supplied carrier. Cost: number of key values. This is not a physical memory lower bound.

## Current Omega derivation

Destination: Omega Codex rung R4 (local/global quotients and information). The key obstruction follows from Omega’s existing quotient and finite-key results. This module supplies the exact published LGGR statements, witness transport and custody; it does not introduce a separate general key theorem in LGGR.

Remote main 0fe1da579f0bb67baf650fe6ee79447f995c61bc already provides no_bool_key_exact, no_three_valued_key_exact and key4_exact. The E4 inverse trace map and E12 relation correspondence transport them to the exact source carrier. The three source witnesses correspond to the existing Omega witnesses. The source quotient has actual sourceKeyFactor and classForKey functions with both inverse laws; representatives are pairwise distinct and the factor is unique. The actual Omega quotient factor commutes with the E12 quotient map. No exact Bool or Fin 3 key exists on the quotient itself.

## Rust and actual Lean execution

Rust independently enumerates all 72,353 full trace keys for alphabets of size 2, 3 and 4. The congruent counts are 16, 81 and 256, and the exact counts are 0, 0 and 24. Every Boolean key has a collision among the three original named classes. Constant keys are congruent but not exact; keys that split a diagnostic class also fail exactness. Invalid alphabets, lengths and out-of-range byte values are refused.

The 688-row comparison checks eight traces, 64 pairs, four quotient representatives/inverse computations, 256 Boolean trace keys, 353 quotient readouts and three census summaries. Actual Lean executes source and Omega quotient functions and all those readouts. It does not enumerate all noncongruent three- or four-valued trace keys; the independent Rust exhaustive census does that. The Lean summary uses the four-class theorem, explicit quotient readout enumeration and alphabet powers. Thirty-three corrupted tables exercise every semantic field and coverage. Nineteen false Lean statement variants cover every active declaration; they demand false collisions, exact keys or constant/noncommuting inverse/factor behavior.

## Evidence

- [Lean](../../../lean4/WitnessedDifference/LggrIBoolKeyMinimality.lean), [receipt](der_9120/evidence/lean.json), [types and axioms](der_9120/evidence/theorem_types.txt).
- [Source custody](der_9120/evidence/source_custody.json), [historical proof replay](../../../lean4/DerivationSources/N09Information/Der9120/Evidence/LegacyProofAudit.lean), [historical axiom log](der_9120/evidence/legacy_proof_audit.txt), [wording correction](der_9120/evidence/claim_correction.json).
- [Rust](../../../code/rust/math/information_theory/information/lggr_bool_key.rs), [mutation/custody checks](../../../code/rust/checks/checks_g09/tests/test_lggr_bool_key.rs), [comparison](der_9120/evidence/comparison.tsv), [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9120/Evidence/E16Oracle.lean).
- [Numerical execution](der_9120/evidence/numerical_execution.json), [validation](der_9120/evidence/validation.json), [author review](der_9120/evidence/author_review.md), [gated execution](../integration/verification/evidence/gated_execution_receipts/test_lggr_bool_key.json).
- [Atlas](../../../atlas/documentation/claims_and_dag/atlas.md), [ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9120), [DAG](../../derivation_dag.json), [spine](../../codex_spine.json).

The parent is E15 PR #153 at 3233c54d1f6a32bb462b137bf2d9dc2571df58aa. Branch verification is not integration into main. Published papers and historical receipts remain unchanged; LGGR deletion remains disabled.
