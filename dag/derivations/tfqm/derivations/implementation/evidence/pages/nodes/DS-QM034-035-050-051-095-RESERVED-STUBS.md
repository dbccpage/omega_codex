# DS-QM034-035-050-051-095-RESERVED-STUBS

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Unitary finite shadow, Hamiltonian generator admission, Dirac equation admission, spinor structure admission, Copenhagen as authority shadow and the 200-series slots 200/202/203/204/205 have 1-row ledgers that only reserve a slot. They contain no claim; recorded as OPEN, not as results. Papers carry release headers over internal stub bodies where I opened them (034, 035, 050, 051, 202, 203, 205).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- unitary group (assumption)
- Hamiltonian generator (assumption)
- Dirac gamma matrices / spinors (assumption)

## Bottleneck

Finite rational Cayley unitary shadow U=(I-tJ)(I+tJ)^{-1} and 2D Dirac/Clifford spinor relations are mechanized in DerivationDagQMClosure.lean; full monograph expansions remain conditional on unitary/Hamiltonian/spinor imports.

## Source status

Finite rational Cayley unitary shadow U=(I-tJ)(I+tJ)^{-1}, exact quadratic norm preservation vs Euler inflation, and 2D Dirac/Clifford spinor relations mechanized in DerivationDagQMClosure.lean

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM034-035-050-051-095-RESERVED-STUBS/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM034-035-050-051-095-RESERVED-STUBS/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: Declared Cayley matrices are orthogonal while Euler expands norm at nonzero t; concrete two-generator Clifford identities are recomputed.
  - does not support: Supply spinor/Dirac carrier, Hamiltonian, dynamics and formal matrix bridges before closing the reserved paper stubs.
  - next test: Supply spinor/Dirac carrier, Hamiltonian, dynamics and formal matrix bridges before closing the reserved paper stubs.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/DerivationDagQMClosure.lean`

- file: [fm/lean/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0245 (shared), record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm` |
| `QuantumMechanics.DerivationDagQMClosure.fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness` |
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` |

- counts toward the grade: yes

### Lean: `lean4/DiscreteDynamicsStone.lean`

- file: [lean4/DiscreteDynamicsStone.lean](../../../../../../lean4/DiscreteDynamicsStone.lean)
- sha256 (`bytes`): `02c2108be73f205cca1ec29fbbd5c897ff957547991f7371c12b53ff1dbab102`
- cited in: record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DiscreteDynamicsStone`): recorded sha256 `02c2108be73f205cca1ec29fbbd5c897ff957547991f7371c12b53ff1dbab102` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DiscreteDynamicsStone`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `no_bool_half_step` | no | yes | yes | none | `#print axioms no_bool_half_step` |
| `stone_continuum_interface_priced` | no | yes | yes | Quot.sound, propext | `#print axioms stone_continuum_interface_priced` |
| `stone_discrete_generator_ambiguity` | no | yes | yes | Quot.sound, propext | `#print axioms stone_discrete_generator_ambiguity` |

- counts toward the grade: no

### Lean: `lean4/DiscreteTimeStoneSpec.lean`

- file: [lean4/DiscreteTimeStoneSpec.lean](../../../../../../lean4/DiscreteTimeStoneSpec.lean)
- sha256 (`bytes`): `f93836d6e4d23d84f1ef8859d0b27fc1dad268491062abbac01830e5bb25e225`
- cited in: record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DiscreteTimeStoneSpec`): recorded sha256 `f93836d6e4d23d84f1ef8859d0b27fc1dad268491062abbac01830e5bb25e225` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DiscreteTimeStoneSpec`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.DiscreteTime.no_qparam_group_through_R345` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_qparam_group_through_R345` |
| `BornFinite.DiscreteTime.no_rational_half_step` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_rational_half_step` |

- counts toward the grade: no

### Lean: `lean4/DynamicsDichotomy.lean`

- file: [lean4/DynamicsDichotomy.lean](../../../../../../lean4/DynamicsDichotomy.lean)
- sha256 (`bytes`): `05fb05316c51102e92e1d613434e93b41e84b96b51308a1e34a5fb60f3318c9a`
- cited in: record TFQ-0245 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DynamicsDichotomy`): recorded sha256 `05fb05316c51102e92e1d613434e93b41e84b96b51308a1e34a5fb60f3318c9a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DynamicsDichotomy`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `periodic_sector_requires_declaration` | no | yes | yes | none | `#print axioms periodic_sector_requires_declaration` |
| `pythagorean_rotation_order_infinite` | no | yes | yes | Quot.sound, propext | `#print axioms pythagorean_rotation_order_infinite` |

- counts toward the grade: no

### Lean: `fm/lean/FiniteQM.lean`

- file: [fm/lean/FiniteQM.lean](../../../../../../lean4/FiniteQM.lean)
- sha256 (`bytes`): `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726`
- cited in: record TFQ-0245 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteQM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FiniteQM.cayley_planar_step_norm_preserving` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteQM.cayley_planar_step_norm_preserving` |

- counts toward the grade: no

### Rust: `code/rust/src/finite_probability/dynamics_exact.rs`

- file: [code/rust/src/finite_probability/dynamics_exact.rs](../../../../../../code/rust/src/finite_probability/dynamics_exact.rs)
- sha256 (`bytes`): `1233798e9730295343d8f59a286b5d6e1d93e4fdf89df41cc19bf4ce574fd482`
- cited in: record TFQ-0245 (shared)
- check: `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dynamics_path` (rust_test) | no | yes | yes | - | `cd code/rust && cargo test -p tfqm_finite_probability dynamics_path` |
| `evaluate` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/campaigns/dynamics.rs`

- file: [code/rust/src/qm/campaigns/dynamics.rs](../../../../../../code/rust/src/qm/campaigns/dynamics.rs)
- sha256 (`bytes`): `f2f9002a5387a9b2031305467da93ea10e8e3763de85bb8e07a188464a7a10c4`
- cited in: record TFQ-0246 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `price_stone_theorem_interface` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/campaigns/dynamics_dichotomy.rs`

- file: [code/rust/src/qm/campaigns/dynamics_dichotomy.rs](../../../../../../code/rust/src/qm/campaigns/dynamics_dichotomy.rs)
- sha256 (`bytes`): `834e18ad93442855b498fb3443b2cb84a04221350d1033148c7bf72598b4bc85`
- cited in: node.rust, record TFQ-0245 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_pythagorean_infinite_order` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-0245 (shared), record TFQ-0246 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche4_edgewise_l1_u1_holonomy_chsh_and_cayley_witness` (rust_symbol) | yes | yes | yes | - | - |
| `verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/discrete_time_stone.rs`

- file: [code/rust/src/qm/discrete_time_stone.rs](../../../../../../code/rust/src/qm/discrete_time_stone.rs)
- sha256 (`bytes`): `ef82e159783288894401f0be81f20f5a5ffc7ba95c9eac538984303126e3f210`
- cited in: record TFQ-0246 (shared)
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_rotation_and_point`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `has_rational_half_step` (rust_symbol) | no | yes | yes | - | - |
| `no_rational_half_step_certificate` (rust_symbol) | no | yes | yes | - | - |
| `test_rotation_and_point` (rust_test) | no | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_rotation_and_point` |

- counts toward the grade: no

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0245_unitary_finite_shadow_slot_still_reserved.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0245_unitary_finite_shadow_slot_still_reserved.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0245_unitary_finite_shadow_slot_still_reserved.md)
- sha256 (`lf-normalised`): `ea75072bca56d061bb2728bb4d1b953fb0cfd6e97787631e6b2281d786c99941`
- generated view: listed, not counted
- cited in: record TFQ-0245 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md)
- sha256 (`lf-normalised`): `d42392767fe45539a90f8e9df1f136707b7534798d387b249ce3df3721fa9b0a`
- generated view: listed, not counted
- cited in: record TFQ-0246 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/13_finite_qm_information/tfq_0278_copenhagen_slot_reserved_as_an_authority_shadow.md`

- file: [dag/derivations/13_finite_qm_information/tfq_0278_copenhagen_slot_reserved_as_an_authority_shadow.md](../../../../../../dag/derivations/13_finite_qm_information/tfq_0278_copenhagen_slot_reserved_as_an_authority_shadow.md)
- sha256 (`lf-normalised`): `f3827289e778759e9f24d3804b03a2297f9d35d78290a11a6ad3d0b992f2c724`
- generated view: listed, not counted
- cited in: record TFQ-0278 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:1494bf7bd4b575bf4fd55f701625313b640d6bb6da9cc7d8bdb0fcf61b7356b7#QM_203-C0`
- `external:sha256:2146758ae7ffadfd070bcf96aa58f57462830217e4e29483e28a545aefe01ea2#QM_034-C0`
- `external:sha256:2e330e8070370c47aa7ce824d0a91b49d9fd057458c5646e4e0440c106eb403d#QM_051-C0`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche4_edgewise_l1_u1_holonomy_chsh_and_cayley_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness`
- `external:sha256:9a029ebf407a2437256e94496d09add63ef1b27449ec9543b88f64b4f73f9b86#QM_035-C0`
- `external:sha256:a0c447cab768c3fe12823d4618525f4335d3ed27a61d7d7e00c363426865ab57#QM_205-C0`
- `external:sha256:a0f370963e9ed2fa38ebc7e309fff86340e17a90e6f342ccc8d0d29391290164#QM_050-C0`
- `external:sha256:b5b7f6d366f589b342d69bcd0cc6206ad025317ad0837a2059b51ec8ab822cf8#QM_095-C0`
- `external:sha256:ecea5df07ecd8ffaabcfccbca41f85aa940dcf0b051bc9ee69481bc1f700c04e#QM_202-C0`

## Routes

Incoming (2):

- `DS-R-QM034-051-FINITE-SHADOWS` `CONDITIONAL_ON_IMPORT`: [DS-QM033-SCHRODINGER-DISCRETE-COCHAIN](DS-QM033-SCHRODINGER-DISCRETE-COCHAIN.md) (COMPUTATIONALLY_CHECKED)
- `DS-R-UNITARY-SHADOW-STUB` `CONDITIONAL_ON_IMPORT`: [DS-QM033-SCHRODINGER-DISCRETE-COCHAIN](DS-QM033-SCHRODINGER-DISCRETE-COCHAIN.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

