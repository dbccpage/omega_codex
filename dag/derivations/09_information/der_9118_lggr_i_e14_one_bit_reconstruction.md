# DER-9118 — LGGR Volume I E14: one-bit reconstruction

E14 one-bit reconstruction for the complete five-field defect packet. Both packet-plus-local and packet-plus-global equality are equivalent to diagnostic equality; either supplied absolute verdict determines the other, and both packet/bit pairs factor through the diagnostic quotient. All six source leaf statements, both pair definitions and the published root are retained. Four leaf proof terms and the root are reused unchanged after LF normalization; two finite equivalence statements have constructive replacements, with original terms and prerequisite proofs preserved and replayed separately. Full-packet bridges invoke current Omega delta reconstruction and kind/bit equivalences; actual source/Omega quotient factors, computation, correspondence, source uniqueness and transported factor existence connect the entire source result. Twenty-three active declarations are checked: eight axiom-free and fifteen using only propext and/or Quot.sound. Rust reuses the finite factor engine and independently reconstructs both verdicts, rejecting malformed packets and incompatible packet/bit combinations. The executable comparison covers all eight traces, all 64 ordered pairs and all 8192 signed-i8 packet/bit inputs in both directions. Four admissible inputs per direction correspond to the four absolute dashboards. This is a supplied finite Boolean-verdict theorem, not evaluator adequacy, physical reconstruction or complete publication migration. Published papers are unchanged and LGGR deletion remains disabled.

## Exact source coverage

| Source item | Result | Proof treatment |
|---|---|---|
| defect_packet_with_local_eq_iff_diagnostic_dashboard_zero | Full packet/local pair equality iff diagnostic equality | Exact statement; constructive finite decision; original replay retained |
| defect_packet_with_global_eq_iff_diagnostic_dashboard_zero | Full packet/global pair equality iff diagnostic equality | Exact statement; constructive finite decision; original replay retained |
| defect_packet_plus_local_determines_global | Packet and local verdict determine global verdict | Exact leaf proof term |
| defect_packet_plus_global_determines_local | Packet and global verdict determine local verdict | Exact leaf proof term |
| defect_packet_with_local_factors_through_diagnostic_dashboard | Full packet/local pair factors through the actual quotient | Exact leaf proof term |
| defect_packet_with_global_factors_through_diagnostic_dashboard | Full packet/global pair factors through the actual quotient | Exact leaf proof term |
| E14_defect_packet_plus_local_determines_global | Complete published root implication | Exact root delegation |

The full packet contains signed delta, NGD, PGD, ZDR and EGD. Current remote main `0fe1da579f0bb67baf650fe6ee79447f995c61bc` already supplies both delta-plus-verdict implications and kind-plus-verdict diagnostic equivalences. This slice explicitly connects those claims to the full source packet. Parent E13 PR #151 is unmerged at `9c521805c5568528b4e5261912d22271c517d6e2`.

Source and Omega quotient factors are actual executable functions, not only existence statements. Their computations and source/Omega correspondence are checked, with source uniqueness through the existing generic factor theorem. The current Omega factors also supply the complete source existential statements. E12 supplies the exact quotient transport; E13 supplies the full packet bridge and explains why the added absolute bit is necessary.

## Guarded reconstruction

For a legal packet, global = local + delta and local = global - delta. Rust uses signed widened arithmetic and validates all five packet fields before accepting this calculation. It rejects malformed packets separately from legal packets paired with an impossible verdict. It does not treat an arbitrary packet/bit input as evidence that an actual trace exists.

| Packet delta | Given local | Reconstructed global | Given global | Reconstructed local |
|---|---|---|---|---|
| -1 | true | false | false | true |
| 0 | false | false | false | false |
| 0 | true | true | true | true |
| +1 | false | true | true | false |

The 8,264-row comparison includes eight full packet/bit factor outputs, all 64 ordered trace pairs and all 8,192 signed-i8 packet/bit inputs in both directions. The independent trace oracle checks 16,384 reconstruction calls: four accepted inputs per direction, four incompatible-direction inputs and 16,372 malformed-direction inputs. Actual Lean executes both source/Omega quotient factors and independently searches the eight traces for admissibility; the Rust arithmetic does not supply those labels. Twenty-four corrupted tables cover all fields, both reconstruction directions, both source/target factors, pair equivalences, admission, identity and coverage.

Twenty false Lean variants cover both equivalences and implications, both factor existentials, the root, both verdict assumptions, full-packet transport, nonconstant quotient outputs and factor uniqueness. The altered factor existential asks one class output to equal the output of every class, which is false; the controls do not substitute merely different witnesses for a still-true existential. Compilation rejection is scoped evidence about these variants.

## Evidence

- [Lean](../../../lean4/WitnessedDifference/LggrIOneBitReconstruction.lean), [receipt](der_9118/evidence/lean.json) and [full types and axioms](der_9118/evidence/theorem_types.txt).
- [Source custody](der_9118/evidence/source_custody.json), [historical proof replay](../../../lean4/DerivationSources/N09Information/Der9118/Evidence/LegacyProofAudit.lean) and [original axiom log](der_9118/evidence/legacy_proof_audit.txt).
- [Rust](../../../code/rust/math/information_theory/information/lggr_one_bit_reconstruction.rs), [mutation and custody checks](../../../code/rust/checks/checks_g09/tests/test_lggr_one_bit_reconstruction.rs), [fixture](der_9118/evidence/comparison.tsv) and [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9118/Evidence/E14Oracle.lean).
- [Numerical execution](der_9118/evidence/numerical_execution.json), [validation](der_9118/evidence/validation.json), [author review](der_9118/evidence/author_review.md) and [gated execution](../integration/verification/evidence/gated_execution_receipts/test_lggr_one_bit_reconstruction.json).
- [Atlas](../../../atlas/documentation/claims_and_dag/atlas.md), [claim ledger](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9118), [DAG](../../derivation_dag.json) and [spine](../../codex_spine.json).

All seven historically replayed source/root declarations depend on propext, Classical.choice and Quot.sound in the retained original-proof context. The active 23-declaration census has eight axiom-free declarations and fifteen using only propext and/or Quot.sound. Published archive bytes and earlier evidence remain unchanged. This slice does not certify complete Volume I migration, merge into main, or LGGR deletion.
