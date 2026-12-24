# PG-MSS0-ONLY-DIAMOND

Stage: [GENESIS](../stages/GENESIS.md). Status: `DEFINITION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Genesis stage MSS-0: the only admissible node at stage 0 is the inscription \<\>; every other node needs stage \>= 1. The gate returns STRUCTURAL_ONLY, never mathematical or empirical certification.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Python profile gate only; no Rust or Lean counterpart found for 'MSS-0' (grep returned only Python and archive docs). The Rust analogue is GenesisConstruction::pre_genesis.

## Source status

MSS-0 admits only \<\> (Python tower profile gate)

## Review

- PFP review: [dag/derivations/evidence/results/PG-MSS0-ONLY-DIAMOND/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-MSS0-ONLY-DIAMOND/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `reviewed_with_targeted_native_integration`; scope effect `consistent`; prior status `DEFINITION`; qualifies for E4: yes.
  - narrowest claim: Exact declared stage-zero/node eligibility controls and an explicit structural-only authority ceiling are kernel/native checked.
  - does not support: Connect these tags to the actual profile registry and separate real mathematical/empirical validation. This structural rule supplies no physical, proof or authority certificate.
  - next test: Connect these tags to the actual profile registry and separate real mathematical/empirical validation. This structural rule supplies no physical, proof or authority certificate.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.pg_gen_rewriting_commutation_and_obstruction_persistence` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.pg_gen_rewriting_commutation_and_obstruction_persistence` |
| `QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.pg_root_coproduct_inert_diamond_and_six_operation_separation` |

- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/genesis/paper.md`

- file: `atlas/finite_obstruction_calculus/genesis/paper.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0377_mss0_only_inscription.md`

- file: [dag/derivations/02_genesis/tfq_0377_mss0_only_inscription.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0377_mss0_only_inscription.md)
- sha256 (`lf-normalised`): `7d669f5d86f71b8aed3828d940580544e2521f5c38152a57f2a727aee4a29e39`
- generated view: listed, not counted
- cited in: record TFQ-0377
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:101e8427c1ba1531e0570879a9bc1c4d6e04f629d2220d1c34c6e64fc5587c1d:63-65`
- `external:sha256:2252c69f4bba9c28eb9ab8a435a9a62ed96fb8314f053e8de431be4b50ed2526::GenesisConstruction`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_genesis_rewriting_and_sameness_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`

## Absences recorded by the TFQ records

- TFQ-0377 lean4: missing declaration obligation: no MSS-0 name was seen in the opened Inertia.lean header
- TFQ-0377 lean4: no local lean twin located for atlas/papers/finite_obstruction_calculus/genesis/lean4/Derivation/Inertia.lean
- TFQ-0377 python: missing obligation: the tower profile cited by the DAG was not opened; a local stage-0 check is still required in genesis/code/genesis_checks.py
- TFQ-0377 rust: missing obligation: an MSS-0 symbol was not confirmed in wire_primitives
- TFQ-0377 rust: no local rust twin located for atlas/papers/finite_obstruction_calculus/genesis/code/rust/src/profile.rs

## Routes

Incoming (1):

- `PG-R-DIAMOND-TO-MSS0` `DERIVED_LEAN`: [PG-INERT-DIAMOND](PG-INERT-DIAMOND.md) (DEFINITION)

Outgoing (2):

- `PG-R-MSS0-TO-REGIME` `DERIVED_LEAN`: [PG-GEN-REGIME-EVENTS](PG-GEN-REGIME-EVENTS.md) (DEFINITION)
- `PGW-R-MSSN-ROWS-1-TO-6-SPECIFIED` `DERIVED_PROSE`: [PGW-MSSN-ROWS-1-TO-6-SPECIFIED](PGW-MSSN-ROWS-1-TO-6-SPECIFIED.md) (DEFINITION)
