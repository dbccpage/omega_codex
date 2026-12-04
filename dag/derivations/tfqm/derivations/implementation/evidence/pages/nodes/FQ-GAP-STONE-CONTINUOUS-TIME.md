# FQ-GAP-STONE-CONTINUOUS-TIME

Stage: [FINITE_QM_DYNAMICS](../stages/FINITE_QM_DYNAMICS.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Continuous time and the Stone theorem are not constructed: strong continuity, one-parameter group and generator selection are priced interfaces; rational entries alone do not imply infinite order. Causal order between events is also admitted externally (GAP-C1000-001, declared_assumption, non-blocking): Q(zeta_n) carriers supply no relation between spacetime events.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 8
- cited Lean, Rust or Python symbols found in their in-repo files: 19
- distinct cited Lean declarations covered by a current replay receipt: 11
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test)

## Flags

- `receipt_not_current`: lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.

## Imported structure

- continuous time / Stone theorem (assumption; on the finite carrier the strongest available notion is a Q-parameter group, and no Q-parameter group of invertible rational 2x2 matrices has the Pythagorean rotation as its unit step; over Q(i) or larger carriers the question is open)
- generator selection (assumption: half-steps come in pairs, no canonical choice)
- external causal order datum (assumption)

## Bottleneck

Standing slice: the integers 3, 4 and 5 satisfy 3 * 3 + 4 * 4 = 5 * 5, and for all natural numbers a and b, if 5 * a * a = 4 * b * b then a = 0 and b = 0. Outside this slice, continuous time and the Stone theorem are not constructed: strong continuity, one-parameter group and generator selection are priced interfaces; rational entries alone do not imply infinite order. Causal order between events is also admitted externally (GAP-C1000-001, declared_assumption, non-blocking): Q(zeta_n) carriers supply no relation between spacetime events. Specified on the carrier: continuous time = a Q-parameter group extending the Z-action of a unit step; this needs roots of every order, which the rational 2x2 Pythagorean rotation lacks already at order two (no rational half-step; a half-step exists only after adjoining sqrt 5), so continuous time requires a carrier extension and a generator choice. Discrete Cayley unitary steps U_H(t) = (I - i t H)(I + i t H)^(-1) on 2x2 Hermitian Q(i) generators (with projective-tangent composition law (t1+t2)/(1 - t1*t2*||H||^2), south-pole collision -I_2 at t1*t2*||H||^2 = 1, and Born trace invariance) are kernel-checked. Open: the general triviality of Q-parameter groups over Q(i) (needs unique factorisation in Z\[i\]); strong continuity and the R-completion remain declared external imports. Discrete step aliasing and non-trivial Pythagorean rotation powers without rational angle logarithms remain mechanized.

## Source status

Carrier-level specification kernel-checked in dag/derivations/evidence/results/FQ-GAP-STONE-CONTINUOUS-TIME/runs/20261020T225000Z_discrete_time_spec (lean4/DiscreteTimeStoneSpec.lean): a Q-parameter group (QParamGroup) restricts to the Z-action of its unit step (U_eq_discreteEvolution) and needs roots of every order (roots_of_all_orders); half-steps come in pairs +-V, so generator selection is a choice (matrix_half_step_not_unique); the rational 2x2 Pythagorean rotation R345 is a reversible discrete evolution (R345_pow_orthogonal) with no rational half-step (no_rational_half_step: any root is p*1 + r*J with p^2 = 4/5, whose denominator 5 is not a square), hence no Q-parameter group of rational 2x2 matrices passes through it (no_qparam_group_through_R345). Exact replays: code/rust/src/qm/discrete_time_stone.rs, code/rust/src/qm/discrete_time_stone.rs. Discrete Cayley unitary step U_H(t) = (I - i t H)(I + i t H)^(-1) on 2x2 traceless Hermitian matrices over Q(i) (exact resolvent identity, left/right unitarity, det = 1, projective-tangent composition law when 1 - t1*t2*||H||^2 != 0, south-pole collision -I_2 when 1 - t1*t2*||H||^2 = 0, and Born trace invariance) kernel-checked in lean4/U1QuadraticTowerAndCayleyStone.lean and lean4/U1PhaseSynthesis.lean (run 20261020T223000Z_u1_phase_completion_lean) and replayed in code/rust/src/qm/u1_phase_completion.rs and code/rust/src/qm/u1_phase_completion.rs. Earlier: Pythagorean rotation powers (3+4i)^k (k=1..4) and discrete modular frequency aliasing (k + N) % N = k % N mechanized in DerivationDagQMClosure.lean; continuous-time Stone generator remains an external import

## Review

- PFP review: [dag/derivations/evidence/results/FQ-GAP-STONE-CONTINUOUS-TIME/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-GAP-STONE-CONTINUOUS-TIME/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: All-integer modulo-four aliasing is kernel checked; exact modulo-eight controls distinguish declared half-step tags.
  - does not support: Supply topology, strong continuity, actual exponentials and generator domains before invoking Stone; finite tags do not prove existence.
  - next test: Supply topology, strong continuity, actual exponentials and generator domains before invoking Stone; finite tags do not prove existence.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/DerivationDagQMClosure.lean`

- file: [fm/lean/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_aliasing_and_real_embedding_conjugate` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_aliasing_and_real_embedding_conjugate` |
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` |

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
- cited in: node.lean, record TFQ-0246 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `DiscreteTimeStoneSpec`): recorded sha256 `f93836d6e4d23d84f1ef8859d0b27fc1dad268491062abbac01830e5bb25e225` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DiscreteTimeStoneSpec`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.DiscreteTime.QParamGroup` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.QParamGroup` |
| `BornFinite.DiscreteTime.QParamGroup.U_eq_discreteEvolution` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.QParamGroup.U_eq_discreteEvolution` |
| `BornFinite.DiscreteTime.QParamGroup.roots_of_all_orders` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.QParamGroup.roots_of_all_orders` |
| `BornFinite.DiscreteTime.R345_pow_orthogonal` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.R345_pow_orthogonal` |
| `BornFinite.DiscreteTime.matrix_half_step_not_unique` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.matrix_half_step_not_unique` |
| `BornFinite.DiscreteTime.no_qparam_group_through_R345` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_qparam_group_through_R345` |
| `BornFinite.DiscreteTime.no_rational_half_step` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.DiscreteTime.no_rational_half_step` |

- counts toward the grade: yes

### Lean: `lean4/StoneContinuousTimeIntegerSlice.lean`

- file: [lean4/StoneContinuousTimeIntegerSlice.lean](../../../../../../lean4/StoneContinuousTimeIntegerSlice.lean)
- sha256 (`bytes`): `515389319bd41d8a4ed33375efafc1e42654552641b45a82430d30614b9bde4c`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-stone-continuous-time_lean_replay.json (StoneContinuousTimeIntegerSlice), receipt dag/derivations/evidence/lean_receipts/pr_373_review_replay.json (StoneContinuousTimeIntegerSlice)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-stone-continuous-time_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-stone-continuous-time_lean_replay.json) (module `StoneContinuousTimeIntegerSlice`): recorded sha256 `515389319bd41d8a4ed33375efafc1e42654552641b45a82430d30614b9bde4c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_373_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_373_review_replay.json) (module `StoneContinuousTimeIntegerSlice`): recorded sha256 `515389319bd41d8a4ed33375efafc1e42654552641b45a82430d30614b9bde4c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build StoneContinuousTimeIntegerSlice`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `StoneContinuousTimeIntegerSlice.fiveMulSqEqFourMulSq` | yes | yes | yes | Quot.sound, propext | `#print axioms StoneContinuousTimeIntegerSlice.fiveMulSqEqFourMulSq` |
| `StoneContinuousTimeIntegerSlice.pythagorean345` | yes | yes | yes | none | `#print axioms StoneContinuousTimeIntegerSlice.pythagorean345` |

- counts toward the grade: yes

### Lean: `lean4/U1PhaseSynthesis.lean`

- file: [lean4/U1PhaseSynthesis.lean](../../../../../../lean4/U1PhaseSynthesis.lean)
- sha256 (`bytes`): `5e386655bfce8c9cfbe9a515fd9946f2bac8ce38a8d49f47f4a9c9e6de56c38a`
- cited in: node.lean
- replay: `failed`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `U1PhaseSynthesis`): recorded sha256 `5e386655bfce8c9cfbe9a515fd9946f2bac8ce38a8d49f47f4a9c9e6de56c38a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: no; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build U1PhaseSynthesis`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `U1Finite.PhaseSynthesis.iterated_quadratic_tower_and_cayley_stone_bridge` | yes | yes | yes | - | `#print axioms U1Finite.PhaseSynthesis.iterated_quadratic_tower_and_cayley_stone_bridge` |

- counts toward the grade: yes

### Lean: `lean4/U1QuadraticTowerAndCayleyStone.lean`

- file: [lean4/U1QuadraticTowerAndCayleyStone.lean](../../../../../../lean4/U1QuadraticTowerAndCayleyStone.lean)
- sha256 (`bytes`): `e89dc4485bffa69d0d7718ed3367b7a4bca45f4e0c4447cdd20fd352d1505a55`
- cited in: node.lean
- replay: `failed`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `U1QuadraticTowerAndCayleyStone`): recorded sha256 `e89dc4485bffa69d0d7718ed3367b7a4bca45f4e0c4447cdd20fd352d1505a55` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: no; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build U1QuadraticTowerAndCayleyStone`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_pole` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_pole` |
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_regular` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_regular` |
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_preserves_born_trace` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_preserves_born_trace` |
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_resolvent_right` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_resolvent_right` |
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_unitary_left` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_unitary_left` |

- counts toward the grade: yes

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

### Documents and data: `dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md`

- file: [dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md](../../../../../../dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md)
- sha256 (`lf-normalised`): `b614990697381ccceda125f3f629edfbae4bd0a5cf4845b52edcb3e15268253f`
- generated view: listed, not counted
- cited in: record TFQ-0083 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche3_emergence_dynamics_heisenberg_and_qec_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness`

## Absences recorded by the TFQ records

- TFQ-0083 lean4: not located
- TFQ-0083 python: not located
- TFQ-0083 rust: no local rust twin located for external:sha256:2d9da71f2a615ba2de86c6896030b306594bc1169d72e912cd6e525b06887b66

## Routes

Incoming (1):

- `FQ-R-GAP-STONE` `CONDITIONAL_ON_IMPORT`: [FQ-DISCRETE-TIME-STONE-AMBIGUITY](FQ-DISCRETE-TIME-STONE-AMBIGUITY.md) (COMPUTATIONALLY_CHECKED), [FQ-COMMUTATOR-TRACE-OBSTRUCTION](FQ-COMMUTATOR-TRACE-OBSTRUCTION.md) (PROVED_PROSE)

Outgoing (1):

- `FRO-R-CQFT-REEH-SCHLIEDER-THEOREM-IMPORT-X1` `GAP_NO_DERIVATION`: [CQFT-REEH-SCHLIEDER-THEOREM-IMPORT](CQFT-REEH-SCHLIEDER-THEOREM-IMPORT.md) (IMPORTED_ASSUMPTION)
