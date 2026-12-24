# FQ-DISCRETE-TIME-STONE-AMBIGUITY

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The two-state toggle has no report-level square root (no_bool_half_step); complex interpolants are not unique because of matrix-logarithm branches (interpolant_not_unique, branch_ambiguity_distinct, stone_discrete_generator_ambiguity); dense-orbit closure already uses an ambient topology and selects no one-parameter interpolation.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `computational_no_runnable_test`: 2 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

- complex logarithm branch choice (assumption)

## Bottleneck

Lean states that the Boolean toggle has no square root as a map Bool -\> Bool (no_bool_half_step). The non-uniqueness of complex interpolants rests on two explicit Gaussian matrices checked natively; the cited branch theorems distinguish labels only.

## Source status

H055 header carries PR #205 scope correction; H016 import boundary

## Review

- PFP review: [dag/derivations/evidence/results/FQ-DISCRETE-TIME-STONE-AMBIGUITY/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-DISCRETE-TIME-STONE-AMBIGUITY/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `status_lowered`; prior status `PROVED_LEAN`; qualifies for E4: no.
  - narrowest claim: The report-map obstruction and two distinct scaled Gaussian roots are kernel checked; native enumeration and normalized unitarity are replayed.
  - does not support: Construct logarithms, an actual continuous one-parameter group, topology and a generator selection rule. Tags do not supply analytic branches.
  - next test: Construct logarithms, an actual continuous one-parameter group, topology and a generator selection rule. Tags do not supply analytic branches.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` |

- counts toward the grade: no

### Lean: `lean4/DiscreteDynamicsStone.lean`

- file: [lean4/DiscreteDynamicsStone.lean](../../../../../../lean4/DiscreteDynamicsStone.lean)
- sha256 (`bytes`): `02c2108be73f205cca1ec29fbbd5c897ff957547991f7371c12b53ff1dbab102`
- cited in: node.lean, record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DiscreteDynamicsStone`): recorded sha256 `02c2108be73f205cca1ec29fbbd5c897ff957547991f7371c12b53ff1dbab102` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DiscreteDynamicsStone`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `no_bool_half_step` | yes | yes | yes | none | `#print axioms no_bool_half_step` |
| `stone_continuum_interface_priced` | yes | yes | yes | Quot.sound, propext | `#print axioms stone_continuum_interface_priced` |
| `stone_discrete_generator_ambiguity` | yes | yes | yes | Quot.sound, propext | `#print axioms stone_discrete_generator_ambiguity` |

- counts toward the grade: yes

### Lean: `lean4/DiscreteTimeStoneSpec.lean`

- file: [lean4/DiscreteTimeStoneSpec.lean](../../../../../../lean4/DiscreteTimeStoneSpec.lean)
- sha256 (`bytes`): `f93836d6e4d23d84f1ef8859d0b27fc1dad268491062abbac01830e5bb25e225`
- cited in: record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DiscreteTimeStoneSpec`): recorded sha256 `f93836d6e4d23d84f1ef8859d0b27fc1dad268491062abbac01830e5bb25e225` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DiscreteTimeStoneSpec`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.DiscreteTime.no_qparam_group_through_R345` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_qparam_group_through_R345` |
| `BornFinite.DiscreteTime.no_rational_half_step` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_rational_half_step` |

- counts toward the grade: no

### Rust: `code/rust/src/qm/campaigns/dynamics.rs`

- file: [code/rust/src/qm/campaigns/dynamics.rs](../../../../../../code/rust/src/qm/campaigns/dynamics.rs)
- sha256 (`bytes`): `f2f9002a5387a9b2031305467da93ea10e8e3763de85bb8e07a188464a7a10c4`
- cited in: node.rust, record TFQ-0246 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `price_stone_theorem_interface` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: record TFQ-0246 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/discrete_time_stone.rs`

- file: [code/rust/src/qm/discrete_time_stone.rs](../../../../../../code/rust/src/qm/discrete_time_stone.rs)
- sha256 (`bytes`): `ef82e159783288894401f0be81f20f5a5ffc7ba95c9eac538984303126e3f210`
- cited in: node.rust, record TFQ-0246 (shared)
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_rotation_and_point`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `has_rational_half_step` (rust_symbol) | yes | yes | yes | - | - |
| `no_rational_half_step_certificate` (rust_symbol) | no | yes | yes | - | - |
| `test_rotation_and_point` (rust_test) | no | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_rotation_and_point` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0246_hamiltonian_generator_admission_still_reserved.md)
- sha256 (`lf-normalised`): `d42392767fe45539a90f8e9df1f136707b7534798d387b249ce3df3721fa9b0a`
- generated view: listed, not counted
- cited in: record TFQ-0246 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:1021ae73186e67c501f0b2ecf0234074c4bdbf2a08bbc2af5a5a1794604a140b::reversible_dilation_count`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche13_ds_qm_final_16_second_witness_closure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`

## Routes

Incoming (1):

- `FQ-R-STONE-AMBIGUITY` `COMPUTED`: [FQ-DISCRETE-DYNAMICS-DICHOTOMY](FQ-DISCRETE-DYNAMICS-DICHOTOMY.md) (COMPUTATIONALLY_CHECKED)

Outgoing (1):

- `FQ-R-GAP-STONE` `CONDITIONAL_ON_IMPORT`: [FQ-GAP-STONE-CONTINUOUS-TIME](FQ-GAP-STONE-CONTINUOUS-TIME.md) (CONDITIONAL)
