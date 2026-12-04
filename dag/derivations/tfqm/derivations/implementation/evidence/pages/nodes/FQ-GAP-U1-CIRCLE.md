# FQ-GAP-U1-CIRCLE

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The circle group U(1) is not constructed on the finite host; continuity of a one-parameter phase group remains a hypothesis. In Q(i), u=(3+4i)/5 has no square root and n -\> u^n is injective, so no homomorphism (Q,+) -\> U(1)(Q(i)) sends 1 to u.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 8
- cited Lean, Rust or Python symbols found in their in-repo files: 14
- distinct cited Lean declarations covered by a current replay receipt: 7
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

- `receipt_not_current`: lean4/U1CayleyProjectiveCircle.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1CayleyProjectiveCircle.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1PythagoreanObstruction.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.
- `receipt_not_current`: lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s). A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit.

## Imported structure

- circle group U(1) (assumption)
- continuity of one-parameter phase group (assumption)

## Bottleneck

Still open: the circle group U(1) on the finite host and continuity of a one-parameter phase group. Injectivity of n mapped to u^n for u = (3+4i)/5 and the absence of a homomorphism from (Q, +) into U(1)(Q(i)) sending 1 to u are kernel-checked in the superseding run (u345IntPow_injective, no_rat_add_to_rat_circle_hom_u345). Projective Cayley, the 5-adic half-angle, mod-5 Gaussian powers, Q/Z torsion, the quadratic sqrt(5) tower, Chebyshev and Taylor approximations, 4D Hermitian Born traces, and discrete Cayley steps stay outside this integer witness. Compact continuous R/Z remains an external completion.

## Source status

The Q(i) integer witness and other retained declarations have source files in this checkout. Nine previously listed U1 declarations are absent from their cited files and have been removed from the Lean witness list. The quadratic tower, Chebyshev/Taylor completion, Hermitian Born-trace and Cayley-step claims remain research interfaces; a compact continuous circle is not established on the finite host.

## Review

- PFP review: [dag/derivations/evidence/results/FQ-GAP-U1-CIRCLE/reviews/20261019_scope_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-GAP-U1-CIRCLE/reviews/20261019_scope_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: The rational Cayley parametrization satisfies the unit-circle equation on retained points, with exact inverse t=y/(x+1), and a general cleared identity. The square-root equations force a^2=4/5; bounded powers are computed exactly.
  - does not support: Prove 4/5 is not a rational square, full power-map injectivity, and the additive-Q homomorphism obstruction without bounded-search substitution; compact continuous U(1) remains imported.
  - next test: Prove 4/5 is not a rational square, full power-map injectivity, and the additive-Q homomorphism obstruction without bounded-search substitution; compact continuous U(1) remains imported.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/DerivationDagQMClosure.lean`

- file: [fm/lean/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0253 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_u1_circle_pythagorean_half_exponent_obstruction` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_u1_circle_pythagorean_half_exponent_obstruction` |
| `QuantumMechanics.DerivationDagQMClosure.fq_u1_selector_split_real_zero_divisors_and_cayley_unit_circle` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_u1_selector_split_real_zero_divisors_and_cayley_unit_circle` |

- counts toward the grade: yes

### Lean: `lean4/U1CayleyProjectiveCircle.lean`

- file: [lean4/U1CayleyProjectiveCircle.lean](../../../../../../lean4/U1CayleyProjectiveCircle.lean)
- sha256 (`bytes`): `f2134e62fa16f42a34052a2dd2e7f2f985ecdee198bde1ef92904f2104b406fb`
- cited in: node.lean
- replay: `failed`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `U1CayleyProjectiveCircle`): recorded sha256 `f2134e62fa16f42a34052a2dd2e7f2f985ecdee198bde1ef92904f2104b406fb` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: no; axioms recorded: none (not itemised); only standard axioms: yes
- check: `cd lean4 && lake build U1CayleyProjectiveCircle`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `U1Finite.CayleyProjectiveCircle.homCayley_projMul` | yes | yes | yes | - | `#print axioms U1Finite.CayleyProjectiveCircle.homCayley_projMul` |
| `U1Finite.CayleyProjectiveCircle.homCayley_surjective` | yes | yes | yes | - | `#print axioms U1Finite.CayleyProjectiveCircle.homCayley_surjective` |

- counts toward the grade: yes

### Lean: `lean4/U1CircleIntegerWitness.lean`

- file: [lean4/U1CircleIntegerWitness.lean](../../../../../../lean4/U1CircleIntegerWitness.lean)
- sha256 (`bytes`): `3e245462359a9d35ed183b5d58ea6ff325d026c371f64d545a9c08d3e3243dcd`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-u1-circle_lean_replay.json (U1CircleIntegerWitness), receipt dag/derivations/evidence/lean_receipts/pr_366_review_replay.json (U1CircleIntegerWitness)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-u1-circle_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-u1-circle_lean_replay.json) (module `U1CircleIntegerWitness`): recorded sha256 `3e245462359a9d35ed183b5d58ea6ff325d026c371f64d545a9c08d3e3243dcd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_366_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_366_review_replay.json) (module `U1CircleIntegerWitness`): recorded sha256 `3e245462359a9d35ed183b5d58ea6ff325d026c371f64d545a9c08d3e3243dcd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build U1CircleIntegerWitness`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `clearedDenominatorForcesFourFifths` | yes | yes | yes | Quot.sound, propext | `#print axioms clearedDenominatorForcesFourFifths` |
| `fiveFourSquareForcesZero` | yes | yes | yes | Quot.sound, propext | `#print axioms fiveFourSquareForcesZero` |
| `noNonzeroClearedSquareRoot` | yes | yes | yes | Quot.sound, propext | `#print axioms noNonzeroClearedSquareRoot` |
| `pythagorean345` | yes | yes | yes | none | `#print axioms pythagorean345` |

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
| `U1Finite.PhaseSynthesis.chebyshev_taylor_and_hermitian_qi_bridge` | yes | yes | yes | - | `#print axioms U1Finite.PhaseSynthesis.chebyshev_taylor_and_hermitian_qi_bridge` |
| `U1Finite.PhaseSynthesis.iterated_quadratic_tower_and_cayley_stone_bridge` | yes | yes | yes | - | `#print axioms U1Finite.PhaseSynthesis.iterated_quadratic_tower_and_cayley_stone_bridge` |

- counts toward the grade: yes

### Lean: `lean4/U1PowerMapInjectivity.lean`

- file: [lean4/U1PowerMapInjectivity.lean](../../../../../../lean4/U1PowerMapInjectivity.lean)
- sha256 (`bytes`): `6d85984de1c08becebf70cd45a9ba1999e446203dbc8a0f90f9039f18f8325b5`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `U1PowerMapInjectivity`): recorded sha256 `6d85984de1c08becebf70cd45a9ba1999e446203dbc8a0f90f9039f18f8325b5` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build U1PowerMapInjectivity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `U1Finite.PowerMapInjectivity.u345_infinite_order` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms U1Finite.PowerMapInjectivity.u345_infinite_order` |

- counts toward the grade: yes

### Lean: `lean4/U1PythagoreanObstruction.lean`

- file: [lean4/U1PythagoreanObstruction.lean](../../../../../../lean4/U1PythagoreanObstruction.lean)
- sha256 (`bytes`): `9421e810e53425d9c9a4abdeb732be7b26c89929dd9936a3f2ec8a844aac2325`
- cited in: node.lean
- replay: `failed`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `U1PythagoreanObstruction`): recorded sha256 `9421e810e53425d9c9a4abdeb732be7b26c89929dd9936a3f2ec8a844aac2325` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: no; axioms recorded: none (not itemised); only standard axioms: yes
- check: `cd lean4 && lake build U1PythagoreanObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `U1Finite.PythagoreanObstruction.no_rat_add_to_rat_circle_hom_u345` | yes | yes | yes | - | `#print axioms U1Finite.PythagoreanObstruction.no_rat_add_to_rat_circle_hom_u345` |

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
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_regular` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_comp_regular` |
| `U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_preserves_born_trace` | yes | yes | yes | - | `#print axioms U1Finite.QuadraticTowerAndCayleyStone.TracelessHerm2Qi.cayleyStep_preserves_born_trace` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/08_l1_to_l2/tfq_0294_circle_phases_as_an_imported_unit_group.md`

- file: [dag/derivations/08_l1_to_l2/tfq_0294_circle_phases_as_an_imported_unit_group.md](../../../../../../dag/derivations/08_l1_to_l2/tfq_0294_circle_phases_as_an_imported_unit_group.md)
- sha256 (`lf-normalised`): `df8441ce84172c59358b7e666cb980d76106312954da0232d16dd8dedb9ea920`
- generated view: listed, not counted
- cited in: record TFQ-0294 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0253_conditional_complex_carrier_selector.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0253_conditional_complex_carrier_selector.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0253_conditional_complex_carrier_selector.md)
- sha256 (`lf-normalised`): `a33390cc6f3fa7c4b7acccc2a16beda94ee4eea9a7cb52d18c202d31f3c14a44`
- generated view: listed, not counted
- cited in: record TFQ-0253 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/14_finite_gauge/tfq_0053_each_language_must_carry_a_unit_gaussian_edge_connection_covariant_difference_vertex.md`

- file: [dag/derivations/14_finite_gauge/tfq_0053_each_language_must_carry_a_unit_gaussian_edge_connection_covariant_difference_vertex.md](../../../../../../dag/derivations/14_finite_gauge/tfq_0053_each_language_must_carry_a_unit_gaussian_edge_connection_covariant_difference_vertex.md)
- sha256 (`lf-normalised`): `817460af3a62d3aee6fc19cb1847d2a040c6e786a4736b54d8b8f4e33e65247b`
- generated view: listed, not counted
- cited in: record TFQ-0053 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/14_finite_gauge/tfq_0054_each_language_must_carry_pure_gauge_iff_every_off_forest_edge_is_1.md`

- file: [dag/derivations/14_finite_gauge/tfq_0054_each_language_must_carry_pure_gauge_iff_every_off_forest_edge_is_1.md](../../../../../../dag/derivations/14_finite_gauge/tfq_0054_each_language_must_carry_pure_gauge_iff_every_off_forest_edge_is_1.md)
- sha256 (`lf-normalised`): `d2908c84a7a127fc1df678e215a54df83657bd1f6c565674c9eaa0e82cf2a95b`
- generated view: listed, not counted
- cited in: record TFQ-0054 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md`

- file: [dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md](../../../../../../dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md)
- sha256 (`lf-normalised`): `d011974f9c2fd3a88ae700e91ce3b65e3d35c5674ae47765866cc655e199fdec`
- generated view: listed, not counted
- cited in: record TFQ-0055 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche9_bloch_gap_cayley_u1_hadamard_coherence_and_destructive_interference_witness`
- `external:sha256:77726675ace7bc93c8e8203260618f203aa20359b38d15cd48dee38f04c7a89f::half_exponent_obstruction`

## Absences recorded by the TFQ records

- TFQ-0053 lean4: not located
- TFQ-0053 python: not located
- TFQ-0053 rust: no local rust twin located for external:sha256:c2b85e3d42e7b05c158b418cbf2a803bdc86262cde384177ac8264c9c67ef6fe
- TFQ-0054 lean4: not located
- TFQ-0054 python: not located
- TFQ-0054 rust: no local rust twin located for external:sha256:e86ad3309b090c78f09e92fa9833a87b325a0513396663cbf2bd5c2ea1fd0c7b
- TFQ-0055 lean4: not located
- TFQ-0055 python: not located
- TFQ-0055 rust: no local rust twin located for external:sha256:e86ad3309b090c78f09e92fa9833a87b325a0513396663cbf2bd5c2ea1fd0c7b
- TFQ-0294 rust: no local rust twin located for external:sha256:726fa8afa05803e040d092cf665b4a775fb5f3626f1631071aac9763510e15d5
- TFQ-0294 rust: no local rust twin located for external:sha256:a2c0d7450948662c89ffb80f0ebcfa02f1f013179a207d3d24db3421e81e84c6
- TFQ-0294 rust: no local rust twin located for external:sha256:ddaee3d0d77722244a6451750ca1e5acf7a57b4f02e75ecec70e810976d57d9e

## Routes

Incoming (1):

- `FQ-R-GAP-U1` `CONDITIONAL_ON_IMPORT`: [FQ-U1-TRANSPORT-N-TORSION](FQ-U1-TRANSPORT-N-TORSION.md) (COMPUTATIONALLY_CHECKED), [FQ-IMPL-WDP-AMPLITUDE-BRIDGE](FQ-IMPL-WDP-AMPLITUDE-BRIDGE.md) (PROVED_LEAN)

Outgoing (1):

- `FRO-R-LQG-SPIN-NETWORK-STATES-IMPORT-X1` `GAP_NO_DERIVATION`: [LQG-SPIN-NETWORK-STATES-IMPORT](LQG-SPIN-NETWORK-STATES-IMPORT.md) (IMPORTED_ASSUMPTION)
