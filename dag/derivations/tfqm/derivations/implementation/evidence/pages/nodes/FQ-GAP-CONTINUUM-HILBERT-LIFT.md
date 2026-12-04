# FQ-GAP-CONTINUUM-HILBERT-LIFT

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The transition from the finite presented carrier (integer weights, finite report labels) to a continuous infinite-dimensional Hilbert space is not constructed in any source; QM_122 s6 refuses it. M_n(Z\[i\]) is recovered for finite report sets but is not M_n(C): Z\[i\] is not a field and a self-adjoint Gaussian-integer matrix need not have a Gaussian-integer eigenvalue (GAP-F001-S000-009). Construction half (split 2026-10-21): FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION records the completion once the scalar field and the l2 uniformity are supplied; this node keeps the selection of those two hypotheses, which no source derives.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 11
- cited Lean, Rust or Python symbols found in their in-repo files: 27
- distinct cited Lean declarations covered by a current replay receipt: 24
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- scalar field R or C, i.e. the completion of Q or of Q(i) (assumption; the lift is the Hausdorff completion of the finitely supported scalar sequences and nothing selects the field)
- l2 uniformity on the exact carrier (assumption; harmonic_separates_uniformities shows that l1 is a different choice with a different Cauchy structure)
- Cauchy convergence hypothesis: limits exist in the lift for rational-l2-Cauchy sequences of exact vectors and not on the exact carrier itself (harmonic_not_tendsTo)

## Bottleneck

Campaign integer slice: no integer a satisfies 2 * a = 1; for every integer t, 4 * (t * t - t - 1) + 5 = (2 * t - 1) * (2 * t - 1); no integer square equals 5; and t * t - t - 1 is not 0. Scalar-field selection, l2 uniformity, the completion, a Gaussian-integer eigenvalue and the matrix stay open. What remains at this node is the selection of the scalar field (R or C) and of the l2 uniformity from finite-theory primitives, which no source derives; the construction, the identification with l2(N, k), the intrinsic-uniformity completion and the lifting of bounded exact operators are recorded at FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION; dynamics and generators remain at FQ-GAP-STONE-CONTINUOUS-TIME. Z\[i\] non-field obstruction and discriminant-5 spectral exit from Q(i) remain mechanized.

## Source status

Split on 2026-10-21: the construction (completion, embeddings, l2 model, intrinsic-uniformity completion, bounded operator lift) is recorded at FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION (PROVED_LEAN with named hypotheses) from dag/derivations/evidence/results/FQ-GAP-CONTINUUM-HILBERT-LIFT/runs/20261020T230000Z_completion and dag/derivations/evidence/results/FQ-GAP-CONTINUUM-HILBERT-LIFT/runs/20261021T003000Z_lift_steps; this node keeps the selection question. Earlier record: Controlled completion kernel-checked in dag/derivations/evidence/results/FQ-GAP-CONTINUUM-HILBERT-LIFT/runs/20261020T230000Z_completion: the exact finite carriers Fin n -\> Q form a tower under zero padding whose directed union N -\>0 Q is exhausted by the finite stages (HilbertLiftFiniteTower: exhaustion, qinner_sq_le); the l2 Cauchy condition is stated with rational tolerances and the harmonic witness h_N = sum_{i\<N} e_i/(i+1) is l2-Cauchy with the explicit modulus k -\> k+1, is not l1-Cauchy, and converges to no exact vector (HilbertLiftRationalUniformity: harmonic_separates_uniformities); the Hausdorff completion of the pre-Hilbert carrier N -\>0 k (k = R or C) is a complete inner product space into which the exact carrier embeds inner-product-preservingly, injectively and compatibly with padding, Cauchy-ness in the lift is exactly the rational l2 condition, every such sequence converges, and over R the exact carrier is dense, continuous maps out of the lift are determined on exact vectors, and the lift is strictly larger than the exact carrier (HilbertLiftCompletion: controlled_completion); over C the Gaussian-rational pairs a + ib are dense with the exact inner-product identity and the lift is strictly larger (HilbertLiftComplexCarrier: controlled_completion_complex). Exact replays: code/rust/src/qm/hilbert_lift_completion.rs (16 tests), code/rust/src/qm/hilbert_lift_completion.rs (14 inline tests). Earlier: Z\[i\] non-field obstruction (2*(a^2+b^2) != 1) and symmetric integer matrix M=\[\[2,1\],\[1,1\]\] characteristic discriminant 5 non-square obstruction in Q(i) mechanized in DerivationDagQMClosure.lean

## Review

- PFP review: [dag/derivations/evidence/reviews/pr_374_current_scope_review.json](../../../../../../dag/derivations/evidence/reviews/pr_374_current_scope_review.json); file present and sha256 matches the node's record: yes; verdict `scoped_integer_result_reviewed`; scope effect `caveat_added`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: No integer a satisfies 2 * a = 1. For every integer t, 4 * (t * t - t - 1) + 5 = (2 * t - 1) * (2 * t - 1). For every integer n, n * n is not 5. For every integer t, t * t - t - 1 is not 0.
  - does not support: Scalar-field selection, a Gaussian-integer matrix eigenvalue, choice of l2 uniformity or an infinite-dimensional Hilbert completion.
  - next test: Replay the submitted integer proofs and independent audit on their current source hashes.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/QuantumInfo/BornNormalization.lean`

- file: [fm/lean/Math/QuantumInfo/BornNormalization.lean](../../../../../../lean4/BornNormalization.lean)
- sha256 (`bytes`): `83fdfac8a9b2d61cff987d7a8b8cd7acb809afd851d8d6d0369a3ae2b12004c8`
- cited in: record TFQ-0234 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) (module `BornNormalization`): recorded sha256 `83fdfac8a9b2d61cff987d7a8b8cd7acb809afd851d8d6d0369a3ae2b12004c8` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornNormalization`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `born_normalization_redundancy` | no | yes | yes | Quot.sound, propext | `#print axioms born_normalization_redundancy` |

- counts toward the grade: no

### Lean: `lean4/ContinuumHilbertLiftIntegerSlice.lean`

- file: [lean4/ContinuumHilbertLiftIntegerSlice.lean](../../../../../../lean4/ContinuumHilbertLiftIntegerSlice.lean)
- sha256 (`bytes`): `60e69b20a0335e3481c297d6a5b6e898678d9e3d06b2fa2463c2e33ab704b177`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-continuum-hilbert-lift_lean_replay.json (ContinuumHilbertLiftIntegerSlice), receipt dag/derivations/evidence/lean_receipts/pr_374_round2_replay.json (ContinuumHilbertLiftIntegerSlice)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-continuum-hilbert-lift_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-continuum-hilbert-lift_lean_replay.json) (module `ContinuumHilbertLiftIntegerSlice`): recorded sha256 `60e69b20a0335e3481c297d6a5b6e898678d9e3d06b2fa2463c2e33ab704b177` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_374_round2_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_374_round2_replay.json) (module `ContinuumHilbertLiftIntegerSlice`): recorded sha256 `60e69b20a0335e3481c297d6a5b6e898678d9e3d06b2fa2463c2e33ab704b177` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ContinuumHilbertLiftIntegerSlice`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ContinuumHilbertLiftIntegerSlice.discIdentity` | yes | yes | yes | Quot.sound, propext | `#print axioms ContinuumHilbertLiftIntegerSlice.discIdentity` |
| `ContinuumHilbertLiftIntegerSlice.fourMulSquare` | yes | yes | yes | propext | `#print axioms ContinuumHilbertLiftIntegerSlice.fourMulSquare` |
| `ContinuumHilbertLiftIntegerSlice.intPolyNeZero` | yes | yes | yes | Quot.sound, propext | `#print axioms ContinuumHilbertLiftIntegerSlice.intPolyNeZero` |
| `ContinuumHilbertLiftIntegerSlice.intSqNeFive` | yes | yes | yes | Quot.sound, propext | `#print axioms ContinuumHilbertLiftIntegerSlice.intSqNeFive` |
| `ContinuumHilbertLiftIntegerSlice.natSqNeFive` | yes | yes | yes | Quot.sound, propext | `#print axioms ContinuumHilbertLiftIntegerSlice.natSqNeFive` |
| `ContinuumHilbertLiftIntegerSlice.twoMulNeOne` | yes | yes | yes | Quot.sound, propext | `#print axioms ContinuumHilbertLiftIntegerSlice.twoMulNeOne` |

- counts toward the grade: yes

### Lean: `fm/lean/DerivationDagQMClosure.lean`

- file: [fm/lean/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0234 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm072_073_090_and_fq_import_boundary_certificates` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm072_073_090_and_fq_import_boundary_certificates` |
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction` |
| `QuantumMechanics.DerivationDagQMClosure.qm020_thm4_hilbert_lift_redundancy` | no | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.qm020_thm4_hilbert_lift_redundancy` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/FiniteDensity.lean`

- file: [fm/lean/Math/QuantumInfo/FiniteDensity.lean](../../../../../../lean4/FiniteDensity.lean)
- sha256 (`bytes`): `e62172019a4407f5101e62681d2139ff9fa2a7201e4424ad8b0a6143f5eae763`
- cited in: record TFQ-0086 (shared)
- replay: `none`
- check: `cd lean4 && lake build FiniteDensity`
- counts toward the grade: no

### Lean: `fm/lean/FiniteQM.lean`

- file: [fm/lean/FiniteQM.lean](../../../../../../lean4/FiniteQM.lean)
- sha256 (`bytes`): `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726`
- cited in: record TFQ-0234 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteQM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `FiniteQM.finite_qm_core_carrier_state_effect_pairing_gate` | no | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms FiniteQM.finite_qm_core_carrier_state_effect_pairing_gate` |

- counts toward the grade: no

### Lean: `lean4/HilbertLiftCompletion.lean`

- file: [lean4/HilbertLiftCompletion.lean](../../../../../../lean4/HilbertLiftCompletion.lean)
- sha256 (`bytes`): `2e188609f0a08148273e9ad7e6a0f931d0799b626df9872c7f26bda4c6dde106`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftCompletion`): recorded sha256 `2e188609f0a08148273e9ad7e6a0f931d0799b626df9872c7f26bda4c6dde106` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftCompletion`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.cauchySeq_lift_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.cauchySeq_lift_iff` |
| `HilbertLift.controlled_completion` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.controlled_completion` |
| `HilbertLift.denseRange_lift_real` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.denseRange_lift_real` |
| `HilbertLift.exists_limit_of_isCauchyL2` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.exists_limit_of_isCauchyL2` |
| `HilbertLift.inner_lift` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.inner_lift` |
| `HilbertLift.lift_not_surjective` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.lift_not_surjective` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftComplexCarrier.lean`

- file: [lean4/HilbertLiftComplexCarrier.lean](../../../../../../lean4/HilbertLiftComplexCarrier.lean)
- sha256 (`bytes`): `4151b5f8a74cdf10988dcf93ca24c2fbcc7562b6e53454cb4b3062d9dcac7309`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftComplexCarrier`): recorded sha256 `4151b5f8a74cdf10988dcf93ca24c2fbcc7562b6e53454cb4b3062d9dcac7309` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftComplexCarrier`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.controlled_completion_complex` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.controlled_completion_complex` |
| `HilbertLift.denseRange_liftPair` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.denseRange_liftPair` |
| `HilbertLift.inner_liftPair` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.inner_liftPair` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftFiniteTower.lean`

- file: [lean4/HilbertLiftFiniteTower.lean](../../../../../../lean4/HilbertLiftFiniteTower.lean)
- sha256 (`bytes`): `3b4e86865b4a0e63724cb7ca0b876479f3ac0a9d3364a030d6cc8d2de560e341`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftFiniteTower`): recorded sha256 `3b4e86865b4a0e63724cb7ca0b876479f3ac0a9d3364a030d6cc8d2de560e341` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftFiniteTower`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.exhaustion` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.exhaustion` |
| `HilbertLift.qinner_sq_le` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.qinner_sq_le` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftIntrinsicUniformity.lean`

- file: [lean4/HilbertLiftIntrinsicUniformity.lean](../../../../../../lean4/HilbertLiftIntrinsicUniformity.lean)
- sha256 (`bytes`): `25339d6949deb4aa4113a686415e8ba9d40c5ce957d7015d1b8f3d05d06af1ed`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftIntrinsicUniformity`): recorded sha256 `25339d6949deb4aa4113a686415e8ba9d40c5ce957d7015d1b8f3d05d06af1ed` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftIntrinsicUniformity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.intrinsic_completion` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.intrinsic_completion` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftL2Model.lean`

- file: [lean4/HilbertLiftL2Model.lean](../../../../../../lean4/HilbertLiftL2Model.lean)
- sha256 (`bytes`): `3fade85d7333f166567e8a5927b87219377aaede1e4602655ceb6043d90469ad`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftL2Model`): recorded sha256 `3fade85d7333f166567e8a5927b87219377aaede1e4602655ceb6043d90469ad` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftL2Model`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.l2_model_summary` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.l2_model_summary` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftOperators.lean`

- file: [lean4/HilbertLiftOperators.lean](../../../../../../lean4/HilbertLiftOperators.lean)
- sha256 (`bytes`): `d7ffd585fc01353bb69bf7534de6c788ca43525084bdb3654bc3161639b72573`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftOperators`): recorded sha256 `d7ffd585fc01353bb69bf7534de6c788ca43525084bdb3654bc3161639b72573` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftOperators`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.operator_lift_summary` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.operator_lift_summary` |

- counts toward the grade: yes

### Lean: `lean4/HilbertLiftRationalUniformity.lean`

- file: [lean4/HilbertLiftRationalUniformity.lean](../../../../../../lean4/HilbertLiftRationalUniformity.lean)
- sha256 (`bytes`): `554a6e9f0b593cbda1346c32126615e8b07c769b2ec800bb486cd21d2e6fd27d`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertLiftRationalUniformity`): recorded sha256 `554a6e9f0b593cbda1346c32126615e8b07c769b2ec800bb486cd21d2e6fd27d` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertLiftRationalUniformity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `HilbertLift.harmonic_hasModulus` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.harmonic_hasModulus` |
| `HilbertLift.harmonic_separates_uniformities` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms HilbertLift.harmonic_separates_uniformities` |

- counts toward the grade: yes

### Rust: `code/rust/src/finite_probability/born_boundary_exact.rs`

- file: [code/rust/src/finite_probability/born_boundary_exact.rs](../../../../../../code/rust/src/finite_probability/born_boundary_exact.rs)
- sha256 (`bytes`): `3011c92a8f4dd23e90151024aeeae2ca7a447293c10cabdba805ebe8ae127593`
- cited in: record TFQ-0234 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `evaluate` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: record TFQ-0234 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_l1_to_l2_bridges_and_ladder_witness` (rust_symbol) | no | yes | yes | - | - |

- counts toward the grade: no

### Rust: `code/rust/src/qm/hilbert_lift_completion.rs`

- file: [code/rust/src/qm/hilbert_lift_completion.rs](../../../../../../code/rust/src/qm/hilbert_lift_completion.rs)
- sha256 (`bytes`): `dd5e7d6aa4a5447328499f964867e2da125b9ed1fd74b6133dc8fcd8a10135e3`
- cited in: node.rust, record TFQ-0234 (shared)

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `grid_approximation` (rust_symbol) | yes | yes | yes | - | - |
| `harmonic_nonconvergence_bound_holds` (rust_symbol) | yes | yes | yes | - | - |
| `modulus_holds` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_0234_supplied_hilbert_carrier_after_the_conditional_lift.md`

- file: [dag/derivations/10_finite_qm_core/tfq_0234_supplied_hilbert_carrier_after_the_conditional_lift.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_0234_supplied_hilbert_carrier_after_the_conditional_lift.md)
- sha256 (`lf-normalised`): `2a61141a16d21e393dd5a7053dde10dc9cd740c63b12d92642fdb43907577651`
- generated view: listed, not counted
- cited in: record TFQ-0234 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md`

- file: [dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md](../../../../../../dag/derivations/14_finite_gauge/tfq_0055_each_language_must_carry_no_rational_homomorphism_supplies_the_missing_square_root.md)
- sha256 (`lf-normalised`): `d011974f9c2fd3a88ae700e91ce3b65e3d35c5674ae47765866cc655e199fdec`
- generated view: listed, not counted
- cited in: record TFQ-0055 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/15_finite_qed/tfq_0056_each_language_must_carry_clifford_admission_slash_square_exact_solution_rank_and_a.md`

- file: [dag/derivations/15_finite_qed/tfq_0056_each_language_must_carry_clifford_admission_slash_square_exact_solution_rank_and_a.md](../../../../../../dag/derivations/15_finite_qed/tfq_0056_each_language_must_carry_clifford_admission_slash_square_exact_solution_rank_and_a.md)
- sha256 (`lf-normalised`): `191cf1ab94a7add5cf8dc93aa734cdba7cc90bec51cad15b0f00e693b3ca984d`
- generated view: listed, not counted
- cited in: record TFQ-0056 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/15_finite_qed/tfq_0071_each_language_must_carry_hermitian_k_yields_a_unitary_cayley_s_on.md`

- file: [dag/derivations/15_finite_qed/tfq_0071_each_language_must_carry_hermitian_k_yields_a_unitary_cayley_s_on.md](../../../../../../dag/derivations/15_finite_qed/tfq_0071_each_language_must_carry_hermitian_k_yields_a_unitary_cayley_s_on.md)
- sha256 (`lf-normalised`): `65877833a8c5560f77d727ada1997967c75fd192b3a14e85b679f6d05918b2c6`
- generated view: listed, not counted
- cited in: record TFQ-0071 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/15_finite_qed/tfq_0073_each_language_must_carry_isotony_locality_and_optional_complement_duality_on_a.md`

- file: [dag/derivations/15_finite_qed/tfq_0073_each_language_must_carry_isotony_locality_and_optional_complement_duality_on_a.md](../../../../../../dag/derivations/15_finite_qed/tfq_0073_each_language_must_carry_isotony_locality_and_optional_complement_duality_on_a.md)
- sha256 (`lf-normalised`): `16eca6a0335f26a8e6e0d6e406aee2b77ad5d8068a7079c7b94a26bcfa202235`
- generated view: listed, not counted
- cited in: record TFQ-0073
- counts toward the grade: no

### Documents and data: `dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md`

- file: [dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md](../../../../../../dag/derivations/16_finite_electroweak/tfq_0083_each_language_must_carry_an_explicit_gap_record_the_finite_gauge_dirac.md)
- sha256 (`lf-normalised`): `b614990697381ccceda125f3f629edfbae4bd0a5cf4845b52edcb3e15268253f`
- generated view: listed, not counted
- cited in: record TFQ-0083 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md`

- file: [dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md](../../../../../../dag/derivations/19_finite_qg/tfq_0086_fq_gap_continuum_hilbert_lift_stays_unpaid_no_continuum_hilbert_space_is_admitted_at_the_root.md)
- sha256 (`lf-normalised`): `292c28b8ae8efb19762ef5a7895759d40615d9dd3ee0d41a89d7ee056d5260de`
- generated view: listed, not counted
- cited in: record TFQ-0086 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/19_finite_qg/tfq_0111_the_interface_stays_open_gap_f000_f002_001_and_gap_f002_s001_001_are_not_discharged.md`

- file: [dag/derivations/19_finite_qg/tfq_0111_the_interface_stays_open_gap_f000_f002_001_and_gap_f002_s001_001_are_not_discharged.md](../../../../../../dag/derivations/19_finite_qg/tfq_0111_the_interface_stays_open_gap_f000_f002_001_and_gap_f002_s001_001_are_not_discharged.md)
- sha256 (`lf-normalised`): `b6b5826369458f1af50968244bb88b8aa1e44a8a19ca289074548a9c00ae4ec5`
- generated view: listed, not counted
- cited in: record TFQ-0111
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_0115_gap_f002_limit_and_gap_f002_topology_stay_open_the_continuum_limit_is_not_discharged.md`

- file: [dag/derivations/20_continuum_interface/tfq_0115_gap_f002_limit_and_gap_f002_topology_stay_open_the_continuum_limit_is_not_discharged.md](../../../../../../dag/derivations/20_continuum_interface/tfq_0115_gap_f002_limit_and_gap_f002_topology_stay_open_the_continuum_limit_is_not_discharged.md)
- sha256 (`lf-normalised`): `26d7deb6d65e2f263aa78b394546ea6218473a319f86f71448229630bb872059`
- generated view: listed, not counted
- cited in: record TFQ-0115
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche8_tensor_stone_continuum_embedding_and_leftover_mnc_witness`

## Absences recorded by the TFQ records

- TFQ-0055 lean4: not located
- TFQ-0055 python: not located
- TFQ-0055 rust: no local rust twin located for external:sha256:e86ad3309b090c78f09e92fa9833a87b325a0513396663cbf2bd5c2ea1fd0c7b
- TFQ-0056 lean4: not located
- TFQ-0056 python: not located
- TFQ-0056 rust: no local rust twin located for external:sha256:6d09fe3d269514b28dde4a6f6dec6760ac77e87653e9f18c490226f9f26bb231
- TFQ-0071 lean4: not located
- TFQ-0071 python: not located
- TFQ-0071 rust: no local rust twin located for external:sha256:2d9da71f2a615ba2de86c6896030b306594bc1169d72e912cd6e525b06887b66
- TFQ-0073 lean4: not located
- TFQ-0073 python: not located
- TFQ-0073 rust: no local rust twin located for external:sha256:2c3063603fd3462c580b0cbfda3f2af787a0b06292ac7ea296360d6330ce0139
- TFQ-0083 lean4: not located
- TFQ-0083 python: not located
- TFQ-0083 rust: no local rust twin located for external:sha256:2d9da71f2a615ba2de86c6896030b306594bc1169d72e912cd6e525b06887b66
- TFQ-0111 lean4: no local lean twin located for external:sha256:fa138464a47b0fe8c8163b9ac1f3c690215350943ffa16316bf0f63650f45efc
- TFQ-0115 lean4: no local lean twin located for external:sha256:fa138464a47b0fe8c8163b9ac1f3c690215350943ffa16316bf0f63650f45efc
- TFQ-0115 python: no local python twin located for external:sha256:3aa4b5bfeec3b0c5d4cb3be6ec214de49e023c1f7e36b1617b0452100e39a8fb

## Routes

Incoming (2):

- `FQ-R-GAP-CONTINUUM` `CONDITIONAL_ON_IMPORT`: [FQ-COMMUTATOR-TRACE-OBSTRUCTION](FQ-COMMUTATOR-TRACE-OBSTRUCTION.md) (PROVED_PROSE), [FQ-CARRIER-CONTRACT-V2](FQ-CARRIER-CONTRACT-V2.md) (DEFINITION)
- `FQ-R-GAP-CONTINUUM-FROM-CONSTRUCTION` `GAP_NO_DERIVATION`: [FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION](FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION.md) (PROVED_LEAN)

Outgoing (10):

- `APP-R-DFM-CONTINUUM-INTERFACE` `GAP_NO_DERIVATION`: [DFM-CONTINUUM-INTERFACE](DFM-CONTINUUM-INTERFACE.md) (OPEN)
- `FRO-R-CQFT-REEH-SCHLIEDER-THEOREM-IMPORT-X1` `GAP_NO_DERIVATION`: [CQFT-REEH-SCHLIEDER-THEOREM-IMPORT](CQFT-REEH-SCHLIEDER-THEOREM-IMPORT.md) (IMPORTED_ASSUMPTION)
- `UDG-R-TFQ-0112` `RECORD_PARENT`: [TFQ-0112](TFQ-0112.md) (SOURCE_RECORD)
- `UDG-R-TFQ-0116` `RECORD_PARENT`: [TFQ-0116](TFQ-0116.md) (SOURCE_RECORD)
- `UDG-R-TFQ-0117` `GAP_NO_DERIVATION`: [TFQ-0117](TFQ-0117.md) (OPEN)
- `UDG-R-TFQ-0118` `GAP_NO_DERIVATION`: [TFQ-0118](TFQ-0118.md) (OPEN)
- `UDG-R-TFQ-0119` `GAP_NO_DERIVATION`: [TFQ-0119](TFQ-0119.md) (OPEN)
- `UDG-R-TFQ-0120` `RECORD_PARENT`: [TFQ-0120](TFQ-0120.md) (SOURCE_RECORD)
- `UDG-R-TFQ-0121` `RECORD_PARENT`: [TFQ-0121](TFQ-0121.md) (SOURCE_RECORD)
- `UDG-R-TFQ-0123` `GAP_NO_DERIVATION`: [TFQ-0123](TFQ-0123.md) (OPEN)
