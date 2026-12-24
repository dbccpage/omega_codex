# DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT

Stage: [FINITE_QM_STRUCTURE](../stages/FINITE_QM_STRUCTURE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E4**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Measurement as finite descent is derived structure (C15), but the projection postulate (E^2=E with spectral structure) and the observer pairing and normalization behind probability-like outputs are imported; O024 audits seven pairings and does not select a unique Born rule.

## Grade

Evidence grade **E4** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 8
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 4
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: none: all E4 conditions hold

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- projection postulate / spectral structure (assumption)
- probability pairing and normalization (assumption)

## Bottleneck

Overlaps L1_TO_L2 Born nodes (QM_020, other fragment).

## Source status

\[SCOPE FENCE — projection postulate IMPORTED\] (QM-030-C16); C12 \[PROVEN, CONDITIONAL — pairing + normalization IMPORTED\]; C13 \[REFUSED unique Born\]

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT/reviews/20261019_resources_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT/reviews/20261019_resources_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `IMPORTED_ASSUMPTION`; qualifies for E4: yes.
  - narrowest claim: Scalar idempotence holds exactly at 0 and 1 in Lean; retained diagonal effect controls and two different normalized pairings are exact.
  - does not support: Derive or explicitly admit the spectral/projector structure and the physical observer pairing. The bare finite carrier does not select the Born rule or an actual event.
  - next test: Derive or explicitly admit the spectral/projector structure and the physical observer pairing. The bare finite carrier does not select the Born rule or an actual event.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean)
- sha256 (`bytes`): `1a25c045a339b3b72e372dec8ea59683a40558820e302ab6f44bd0d8b518ee29`
- cited in: node.lean, record TFQ-0236 (shared), record TFQ-0241
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) (module `BornPairingBoundary`): recorded sha256 `1a25c045a339b3b72e372dec8ea59683a40558820e302ab6f44bd0d8b518ee29` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornPairingBoundary`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `born_pairing_boundary` | yes | yes | yes | module-level | `#print axioms born_pairing_boundary` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0236 (shared), record TFQ-0241
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_gap_measurement_projection_cptp_and_continuous_time_generator_countermodels` | yes | yes | yes | propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_gap_measurement_projection_cptp_and_continuous_time_generator_countermodels` |
| `QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning` |
| `QuantumMechanics.DerivationDagQMClosure.qm021_idempotent_conditioning_and_order_sensitivity` | no | yes | yes | propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.qm021_idempotent_conditioning_and_order_sensitivity` |

- counts toward the grade: yes

### Lean: `lean4/FiniteDynamicsInstrumentsPathSums.lean`

- file: [lean4/FiniteDynamicsInstrumentsPathSums.lean](../../../../../../lean4/FiniteDynamicsInstrumentsPathSums.lean)
- sha256 (`bytes`): `4cbe310cd2c915acbff1235db82ff469c3882a9ff208eb0749d7d038b2fb9149`
- cited in: record TFQ-0236 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteDynamicsInstrumentsPathSums`): recorded sha256 `4cbe310cd2c915acbff1235db82ff469c3882a9ff208eb0749d7d038b2fb9149` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteDynamicsInstrumentsPathSums`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FiniteDynamicsInstrumentsPathSums.finite_instrument_trace_preservation_and_idempotence` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteDynamicsInstrumentsPathSums.finite_instrument_trace_preservation_and_idempotence` |

- counts toward the grade: no

### Lean: `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FiniteQM.lean](../../../../../../lean4/FiniteQM.lean)
- sha256 (`bytes`): `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726`
- cited in: record TFQ-0236 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteQM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FiniteQM.kraus_two_branch_trace_and_heisenberg_duality` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteQM.kraus_two_branch_trace_and_heisenberg_duality` |

- counts toward the grade: no

### Lean: `lean4/GleasonTheorem.lean`

- file: [lean4/GleasonTheorem.lean](../../../../../../lean4/GleasonTheorem.lean)
- sha256 (`bytes`): `881e01ee20e9af8f1d0f184edb5062447928fc98916c7a18f546d700fc839343`
- cited in: node.lean, record TFQ-0236 (shared), record TFQ-0241
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `GleasonTheorem`): recorded sha256 `881e01ee20e9af8f1d0f184edb5062447928fc98916c7a18f546d700fc839343` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonTheorem`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `d2_binary_non_bornian_obstruction` | yes | yes | yes | Quot.sound, propext | `#print axioms d2_binary_non_bornian_obstruction` |

- counts toward the grade: yes

### Rust: `code/rust/math/finite_probability/born_boundary_exact.rs`

- file: [code/rust/math/finite_probability/born_boundary_exact.rs](../../../../../../../../code/rust/math/finite_probability/born_boundary_exact.rs)
- sha256 (`bytes`): `3011c92a8f4dd23e90151024aeeae2ca7a447293c10cabdba805ebe8ae127593`
- cited in: record TFQ-0241

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `evaluate` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/math/finite_probability/dynamics_exact.rs`

- file: [code/rust/math/finite_probability/dynamics_exact.rs](../../../../../../../../code/rust/math/finite_probability/dynamics_exact.rs)
- sha256 (`bytes`): `1233798e9730295343d8f59a286b5d6e1d93e4fdf89df41cc19bf4ce574fd482`
- cited in: record TFQ-0236 (shared), record TFQ-0241
- check: `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dynamics_path` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path` |
| `evaluate` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/born_normalization.rs`

- file: [code/rust/src/qm/campaigns/born_normalization.rs](../../../../../../code/rust/src/qm/campaigns/born_normalization.rs)
- sha256 (`bytes`): `0ee2f7ba8d1518d314b4e268a85ed590de40a41c28b7854ae69f1a34c06e8adc`
- cited in: node.rust, record TFQ-0241

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/cptp_channel.rs`

- file: [code/rust/src/qm/campaigns/cptp_channel.rs](../../../../../../code/rust/src/qm/campaigns/cptp_channel.rs)
- sha256 (`bytes`): `feb12faf8fe877adb92ac05e8c5ebfd9f1a92a5b8bc05b6b5c83e4380887eb43`
- cited in: record TFQ-0236 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_trace_preserved` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/campaigns/sector_conditioning.rs`

- file: [code/rust/src/qm/campaigns/sector_conditioning.rs](../../../../../../code/rust/src/qm/campaigns/sector_conditioning.rs)
- sha256 (`bytes`): `4ab8d3130ea73c0e355562cc40e3a39a4b852fc7941ca20a620982454e31a7e0`
- cited in: record TFQ-0236 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `sector_probability` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-0236 (shared), record TFQ-0241

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_ds_qm_dynamics_structure_and_majorana_witness` (rust_symbol) | no | yes | yes | - | - |
| `verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0236_declared_instruments_and_conditional_record_updates.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0236_declared_instruments_and_conditional_record_updates.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0236_declared_instruments_and_conditional_record_updates.md)
- sha256 (`lf-normalised`): `dcb22a88fc50e0ee171d86b3ab8a4de24df4983dc145fec652d65c54f02bed98`
- generated view: listed, not counted
- cited in: record TFQ-0236 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0241_projection_postulate_and_born_pairing_remain_imported.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0241_projection_postulate_and_born_pairing_remain_imported.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0241_projection_postulate_and_born_pairing_remain_imported.md)
- sha256 (`lf-normalised`): `7bcdfff2841c5ea2115a57582385771521f170b7449af5624fb046f863e65951`
- generated view: listed, not counted
- cited in: record TFQ-0241
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche13_ds_qm_final_16_second_witness_closure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:e5ae08fbe8e7f3276392db13249b8444caff1fa746dec306f66e0a26fbbf9d2e#QM-030-C12`
- `external:sha256:e5ae08fbe8e7f3276392db13249b8444caff1fa746dec306f66e0a26fbbf9d2e#QM-030-C13`
- `external:sha256:e5ae08fbe8e7f3276392db13249b8444caff1fa746dec306f66e0a26fbbf9d2e#QM-030-C16`

## Routes

Incoming (2):

- `DS-R-BORN-IMPORT` `DERIVED_LEAN`: [DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY](DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY.md) (IMPORTED_ASSUMPTION)
- `DS-R-MEASUREMENT-UPDATE` `GAP_NO_DERIVATION`: [DS-QM021-IDEMPOTENT-CONDITIONING](DS-QM021-IDEMPOTENT-CONDITIONING.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

