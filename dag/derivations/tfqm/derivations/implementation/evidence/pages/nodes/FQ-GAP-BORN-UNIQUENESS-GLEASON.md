# FQ-GAP-BORN-UNIQUENESS-GLEASON

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E4**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Born uniqueness of the quadratic form needs imported Hilbert space, projection lattices and Gleason-type assumptions, with dimension n \>= 3; Gleason frame additivity at n \>= 3 is verified only over orthogonal frames of specific finite ray sets. The three-label cardinality surrogate (3 \<= |Q|) is false on Bool; the unit-effect contract already has two disagreeing pairings.

## Grade

Evidence grade **E4** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 33
- cited Lean, Rust or Python symbols found in their in-repo files: 181
- distinct cited Lean declarations covered by a current replay receipt: 162
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: none: all E4 conditions hold

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- rational matrix algebra with the quadratic-form preorder and unit identity (supplied carrier)
- effect additivity: v(E+F) = v(E)+v(F) whenever E, F and E+F are effects (assumption)
- Gleason theorem for d \>= 3 (assumption, projection-lattice route only)
- projection lattice (assumption, projection-lattice route only)
- Hilbert space (assumption)

## Bottleneck

The carrier (rational symmetric or Gaussian-rational Hermitian matrices with the Hermitian-form preorder) and effect additivity are supplied, not derived from primitives; the Gaussian-rational Hermitian case is kernel-checked in run 20261020T224000Z_gaussian_hermitian_carrier (BornGaussRat, BornHermitianCarrier with complex Cauchy-Schwarz and real-part trace representation, BornHermitianPsdDecomposition, BornHermitianTraceRepresentation: unique Hermitian rational-PSD trace-one rho with v(E) = re trace(rho E); exact twins code/rust/src/qm/born_hermitian_valuation.rs, code/rust/src/qm/born_hermitian_valuation.rs). Open: the operational justification of effect additivity and the projection-only frame-function route at n \>= 3; on rational rays the frame-function route is obstructed by the parity countermodel. Finite rational frame obstructions (Cabello 18-9, d=2 plane, d=3 rotated frame eliminating the quartic rival) remain mechanized. Gaussian-rational frame functions (Run F API run 20261022T193631Z, receipt dag/research/run_f_gleason_run2_lean_replay.json): over Q(i)^3 a frame function on nonzero vectors is constant on rays (frameFunction_smul); and a frame function whose value on every Gaussian-integer vector with not all of a+b, c+d, e+g even depends only on ((a+b) mod 2, (c+d) mod 2, (e+g) mod 2) has the value 1/3 on all of those vectors (parity_class_function_is_third). That excludes only this (1+i)-parity-class ansatz: other parity-type constructions (for example residues modulo 2 in Z\[i\]) are not covered, the identification of the class with (1+i)-divisibility is not formalised, and the 1/3 is not stated outside those vectors. Campaign run (receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json): over Q^3 the mod-4 function exotic(v) = (1 + sgn v)/3 on integer vectors not all even is a frame function on all rational rays, takes the values 0, 1/3, 2/3, and is not quadratic (BornRationalRayObstruction: exotic_frame_function, exotic_not_quadratic), so on the rational carrier frame additivity on all orthogonal triples does not select the Born form even among nonnegative frame functions; and over Q(i)^3 a frame function that is a residue-modulo-2 class function on (1+i)-primitive Gaussian-integer vectors is 1/3 there (BornGaussianMod2ClassRigidity: mod2_class_function_is_third, 56 explicit frames). In FQ-GLEASON-QI3-FRAME-FUNCTIONS (BornGaussianRationalNoColouring, BornGaussianRationalExtensionObstruction, BornGaussianTomographyReduction): no {0,1}-valued frame function exists on Q(i)^3; the exotic Q^3 frame function has no signed extension to Q(i)^3; nine-ray Hermitian tomography reconstructs a unique trace-1 Hermitian form; the explicit 3-adic and 7-adic bounded zero-weight residuals s3 and s7 and {0, 1/3, 2/3}-valued nonnegative frame functions exoticQi3 = (1 + s3)/3 and exoticQi7 = (1 + s7)/3 refute unregularized signed and nonnegative quadratic rigidity on Q(i)^3 and span a 2D linearly independent residual subspace combResidual37 c3 c7; the uniform prime-indexed inert residual family sp p (with InertPrimeSpec p, p = 11 instance sp11, 3D subspace combResidual3_7_11, and finite m-prime InertPrimeResidualSystem m, supplied as a hypothesis and instantiated in Lean only for m = 2) is kernel-checked and jointly eliminated by archimedean continuity at tomo_e1, by extension to Q(i, sqrt(p))^3 only when each extension is additionally assumed to vanish on supplied orthogonal partner frames, or by operator-space projector linearity (quadratic_rigidity_iff_factorsThroughRayProjLinear); Subsection 9F formalizes planar frame-rotation identities, the orthogonal parallelogram law SatisfiesOrthoParallelogramZero (refuted on s3, s7, sp11 and eliminating all coordinate-sign-symmetric zero-weight residuals), Piron's meridian-descent inequality and dense Pythagorean rational circle step (exists_pironStep_within_delta), and the nonnegativity/continuity bridge (nonneg_continuous_rigidity_iff_continuous_bounded_zero_residual); and Subsection 9G formalizes two-step Piron tangent algebra (eqTangentStep_comp_of_x_zero, eqTangentStep_cancel_of_x_zero), Kelvin-inverted meridian duality (meridian_kelvin_complement_of_pole_one), outward and inward radial monotonicity (piron_radial_scale_le_of_pole_one, piron_radial_inv_scale_ge_of_pole_one), the exact two-sided Piron-Pythagorean sandwich squeeze (pythagEqRot_sandwich_of_pole_one, pythagEqRot_archimedean_squeeze_of_pole_one), and equatorial-invariance vs. orthogonal parallelogram separation (sp_e1_add_pythagEqRot_eq, orthoParallelogram_at_e1_iff_zero_of_pythagEqRot_one_invariant). Across the nine-module Gleason audit (dag/derivations/evidence/lean_receipts/gleason_lean_audit.json, 1078 declarations in BornGaussianParallelogramRigidity, GleasonRealSphere, GleasonComplexSphere, GleasonGaussianBridge, GleasonBornCompletion, BornGaussianFiniteModel, GleasonContinuumShadow, GleasonContinuumDevelopment, ContinuumDerivationSpine), BornGaussianFiniteModel formalizes the rank-1 EffectValuation bridge (effectValuation_rankOne_eq_quadRay, no_effectValuation_induces_exoticQi3, no_effectValuation_induces_sp), the 108-frame pairwise-orthogonal Kochen-Specker scenario ksFiniteScenario over the 49 box rays and their frame completions (no_zero_one_scenarioValuation_ksFiniteScenario, ksFiniteScenario_admits_exoticQi3, tfq0307_operational_noncontextuality_four_tier_bridge), and the five-way signed residual equivalence (tfq1057_signed_residual_five_way_equivalence); GleasonContinuumShadow and GleasonContinuumDevelopment formalize the constructive Rayleigh modulus (isUniformlyRayContinuous_quadRay_constructive), d=2 non-quadratic frame counterexamples (dim2AxisCounterexample_not_quadratic, dim2_projection_measure_obstruction), d \>= 3 three-dimensional subspace restriction and overlap compatibility (isFrameFunctionC_restrict3D_of_basis, compat_submatrix3D_overlap, gleason_subspace3D_of_continuousD, pure_state_nonneg_gleason_subspace3D), and l^2(N) basis escape without tightness (basisEscapeState_escapes_to_zero_without_tightness); and ContinuumDerivationSpine packages the d \>= 3 continuum Kochen-Specker refutation and five-node Gleason/Born spine synthesis (no_zero_one_continuum_frameFunctionD, continuum_tfq0307_operational_born_synthesis, five_node_gleason_and_born_spine_synthesis). Operational justification of effect additivity or projector linearity from pre-quantum finite rules and unconditional vanishing of all archimedean-continuous bounded zero-weight residuals on Q(i)^3 (TFQ-1057) remain open.

## Source status

Effect-additive (Busch-type) route kernel-checked over Q in dag/derivations/evidence/results/FQ-GAP-BORN-UNIQUENESS-GLEASON/runs/20261020T205000Z_effect_valuation_lean: every positive normalized effect-additive valuation on rational n x n matrices is E -\> trace(rho E) for a unique symmetric rational-PSD trace-one rho (born_representation, density_is_state, born_rule, state_valuation_correspondence); the eight frozen targets of runs/20261020T004525Z_run_f51_born (val_zero .. val_sandwich) are discharged; the rational-sphere parity frame function (parity_frame_function, parity_not_quadratic) shows that additivity on orthogonal triples of rational rays in d=3 does not select the quadratic form. Continuum Gleason on S^{n-1} is not used; it remains an external import only for the projection-lattice route. Exact replays: code/rust/src/qm/born_effect_valuation.rs, code/rust/src/qm/born_effect_valuation.rs. Earlier: Born vs quartic rival separation on (3,4) and d=3 orthogonal frame additivity eliminating the quartic rival mechanized in DerivationDagQMClosure.lean

## Review

- PFP review: [dag/derivations/evidence/results/FQ-GAP-BORN-UNIQUENESS-GLEASON/reviews/20261019_next_ten_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-GAP-BORN-UNIQUENESS-GLEASON/reviews/20261019_next_ten_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `CONDITIONAL`; qualifies for E4: yes.
  - narrowest claim: Concrete weak-contract and quartic-frame countermodels with exact normalized values and literal kernel scope.
  - does not support: general Born/Gleason uniqueness from one rejected rival, or necessity/regularity assumptions inferred from flags.
  - next test: Challenge actual coordinates/dimension/readout values and refuse uniqueness promotion.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/LinearAlgebra/BornEffectValuation.lean`

- file: [fm/lean/Math/LinearAlgebra/BornEffectValuation.lean](../../../../../../lean4/BornEffectValuation.lean)
- sha256 (`bytes`): `c0c6c946120523644c5a8bb8a66bd72ace71c0c16ea3d1871e8f54670ec3395a`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornEffectValuation`): recorded sha256 `c0c6c946120523644c5a8bb8a66bd72ace71c0c16ea3d1871e8f54670ec3395a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornEffectValuation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.val_rat_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.val_rat_smul` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/Algebra/BornGaussRat.lean`

- file: [fm/lean/Math/Algebra/BornGaussRat.lean](../../../../../../lean4/BornGaussRat.lean)
- sha256 (`bytes`): `5e44685120e200cf66416fe13f3fe762da0cb072157b62b92454dc9f4089665b`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornGaussRat`): recorded sha256 `5e44685120e200cf66416fe13f3fe762da0cb072157b62b92454dc9f4089665b` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussRat`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussRat.instStarRing` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussRat.instStarRing` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`

- file: [fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean)
- sha256 (`bytes`): `da3667699509596e37169bc8c58f57c50e01218db88f2c8e0a748782208f2055`
- cited in: node.lean, node.source
- replay: `none`
- check: `cd lean4 && lake build BornGaussianFiniteModel`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFiniteModel.effectValuation_rankOne_eq_quadRay` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.effectValuation_rankOne_eq_quadRay` |
| `BornFinite.GaussianFiniteModel.ksFiniteScenario_admits_exoticQi3` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.ksFiniteScenario_admits_exoticQi3` |
| `BornFinite.GaussianFiniteModel.no_effectValuation_induces_exoticQi3` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.no_effectValuation_induces_exoticQi3` |
| `BornFinite.GaussianFiniteModel.no_effectValuation_induces_sp` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.no_effectValuation_induces_sp` |
| `BornFinite.GaussianFiniteModel.no_zero_one_scenarioValuation_ksFiniteScenario` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.no_zero_one_scenarioValuation_ksFiniteScenario` |
| `BornFinite.GaussianFiniteModel.tfq0307_operational_noncontextuality_four_tier_bridge` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.tfq0307_operational_noncontextuality_four_tier_bridge` |
| `BornFinite.GaussianFiniteModel.tfq1057_signed_residual_five_way_equivalence` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.tfq1057_signed_residual_five_way_equivalence` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianFrameRays.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianFrameRays.lean](../../../../../../lean4/BornGaussianFrameRays.lean)
- sha256 (`bytes`): `978b7e33c3accef4513c5d5151ee92bcd2612caf16b5bc084e095b764fadc7e6`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json (BornGaussianFrameRays)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json) (module `BornGaussianFrameRays`): recorded sha256 `978b7e33c3accef4513c5d5151ee92bcd2612caf16b5bc084e095b764fadc7e6` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianFrameRays`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFrames.exists_frame_completion` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.exists_frame_completion` |
| `BornFinite.GaussianFrames.frameFunction_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frameFunction_smul` |
| `BornFinite.GaussianFrames.inner_smul_left` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.inner_smul_left` |
| `BornFinite.GaussianFrames.nonZero_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.nonZero_smul` |

- counts toward the grade: yes

### Lean: `lean4/BornGaussianMod2ClassRigidity.lean`

- file: [lean4/BornGaussianMod2ClassRigidity.lean](../../../../../../lean4/BornGaussianMod2ClassRigidity.lean)
- sha256 (`bytes`): `ab4aceb7e4aac1f76ef2c7ad3d780f422796878ab6ab8d616f73d75d05386b9d`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json (BornGaussianMod2ClassRigidity)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json) (module `BornGaussianMod2ClassRigidity`): recorded sha256 `ab4aceb7e4aac1f76ef2c7ad3d780f422796878ab6ab8d616f73d75d05386b9d` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianMod2ClassRigidity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFrames.class_value2` | yes | yes | yes | Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.class_value2` |
| `BornFinite.GaussianFrames.mod2_class_function_is_third` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.mod2_class_function_is_third` |

- counts toward the grade: yes

### Lean: `lean4/BornGaussianRationalExtensionObstruction.lean`

- file: [lean4/BornGaussianRationalExtensionObstruction.lean](../../../../../../lean4/BornGaussianRationalExtensionObstruction.lean)
- sha256 (`bytes`): `aa68f3cdf925dcbe35b7aa2d23f51bc9bf1171963f060c8540988e5c77b1fb33`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json) (module `BornGaussianRationalExtensionObstruction`): recorded sha256 `aa68f3cdf925dcbe35b7aa2d23f51bc9bf1171963f060c8540988e5c77b1fb33` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianRationalExtensionObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianExtension.no_exotic_extension` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianExtension.no_exotic_extension` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianRationalFrameObstruction.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianRationalFrameObstruction.lean](../../../../../../lean4/BornGaussianRationalFrameObstruction.lean)
- sha256 (`bytes`): `5564b1a4dd947620281406208466d2df9792aedc5e7eeae3073b7ba52a8134c2`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json (BornGaussianRationalFrameObstruction)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/born_gaussian_frames_lean_replay.json) (module `BornGaussianRationalFrameObstruction`): recorded sha256 `5564b1a4dd947620281406208466d2df9792aedc5e7eeae3073b7ba52a8134c2` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianRationalFrameObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFrames.class_value` | yes | yes | yes | Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.class_value` |
| `BornFinite.GaussianFrames.frame_111_110` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_111_110` |
| `BornFinite.GaussianFrames.frame_e1_011` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_e1_011` |
| `BornFinite.GaussianFrames.frame_e2_101` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_e2_101` |
| `BornFinite.GaussianFrames.frame_e3_110` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_e3_110` |
| `BornFinite.GaussianFrames.frame_tri_011` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_tri_011` |
| `BornFinite.GaussianFrames.frame_tri_101` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_tri_101` |
| `BornFinite.GaussianFrames.frame_tri_110` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.frame_tri_110` |
| `BornFinite.GaussianFrames.parity_class_function_is_third` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.parity_class_function_is_third` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianRationalNoColouring.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianRationalNoColouring.lean](../../../../../../lean4/BornGaussianRationalNoColouring.lean)
- sha256 (`bytes`): `fffb58fbf26650d8e27fcabb2935937eda3d919dee03d9b481a21b67ea0ac778`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json) (module `BornGaussianRationalNoColouring`): recorded sha256 `fffb58fbf26650d8e27fcabb2935937eda3d919dee03d9b481a21b67ea0ac778` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianRationalNoColouring`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFrames.NoColouring.no_zero_one_frame_function` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianFrames.NoColouring.no_zero_one_frame_function` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean](../../../../../../lean4/BornGaussianTomographyReduction.lean)
- sha256 (`bytes`): `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a`
- cited in: node.lean, node.source
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json) (module `BornGaussianTomographyReduction`): recorded sha256 `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianTomographyReduction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianTomography.combResidual3_7_11_isZeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.combResidual3_7_11_isZeroWeightFrameFunction` |
| `BornFinite.GaussianTomography.cross_prime_frame_partner_norm_valuations_even` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.cross_prime_frame_partner_norm_valuations_even` |
| `BornFinite.GaussianTomography.distSqVec_pironStep_inv_nat` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.distSqVec_pironStep_inv_nat` |
| `BornFinite.GaussianTomography.distSqVec_radial_scale` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.distSqVec_radial_scale` |
| `BornFinite.GaussianTomography.eqOrtho_eqOrtho_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqOrtho_eqOrtho_of_x_zero` |
| `BornFinite.GaussianTomography.eqOrtho_eqTangentStep_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqOrtho_eqTangentStep_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_cancel_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_cancel_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_comp_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_comp_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_nonZero_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_nonZero_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_one_one_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_one_one_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_pythagEqRot_neg_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_pythagEqRot_neg_of_x_zero` |
| `BornFinite.GaussianTomography.eqTangentStep_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.eqTangentStep_x_zero` |
| `BornFinite.GaussianTomography.exists_pironStep_within_delta` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exists_pironStep_within_delta` |
| `BornFinite.GaussianTomography.exists_pythagEqRot_radial_within_delta` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exists_pythagEqRot_radial_within_delta` |
| `BornFinite.GaussianTomography.exoticComb37_archimedeanContinuousAt_tomo_e1_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticComb37_archimedeanContinuousAt_tomo_e1_iff` |
| `BornFinite.GaussianTomography.exoticComb37_isNonnegFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticComb37_isNonnegFrameFunction` |
| `BornFinite.GaussianTomography.exoticComb37_quadratic_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticComb37_quadratic_iff` |
| `BornFinite.GaussianTomography.exoticQi3_isNonnegFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticQi3_isNonnegFrameFunction` |
| `BornFinite.GaussianTomography.exoticQi3_not_quadratic` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticQi3_not_quadratic` |
| `BornFinite.GaussianTomography.exoticQi7_isNonnegFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticQi7_isNonnegFrameFunction` |
| `BornFinite.GaussianTomography.exoticQi7_not_quadratic` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.exoticQi7_not_quadratic` |
| `BornFinite.GaussianTomography.factorsThroughRayProjLinear_combResidual37_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.factorsThroughRayProjLinear_combResidual37_iff` |
| `BornFinite.GaussianTomography.factorsThroughRayProjLinear_combResidual3_7_11_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.factorsThroughRayProjLinear_combResidual3_7_11_iff` |
| `BornFinite.GaussianTomography.factorsThroughRayProjLinear_finCombResidual_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.factorsThroughRayProjLinear_finCombResidual_iff` |
| `BornFinite.GaussianTomography.factorsThroughRayProjLinear_ortho_add_sub` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.factorsThroughRayProjLinear_ortho_add_sub` |
| `BornFinite.GaussianTomography.finCombResidual_coeffs_zero_of_archimedeanContinuousAt_tomo_e1` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.finCombResidual_coeffs_zero_of_archimedeanContinuousAt_tomo_e1` |
| `BornFinite.GaussianTomography.finCombResidual_inertSystem37_eq_combResidual37` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.finCombResidual_inertSystem37_eq_combResidual37` |
| `BornFinite.GaussianTomography.finExoticComb_archimedeanContinuousAt_tomo_e1_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.finExoticComb_archimedeanContinuousAt_tomo_e1_iff` |
| `BornFinite.GaussianTomography.finExoticComb_isNonnegFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.finExoticComb_isNonnegFrameFunction` |
| `BornFinite.GaussianTomography.finExoticComb_quadratic_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.finExoticComb_quadratic_iff` |
| `BornFinite.GaussianTomography.frameFunction_rotPair_sum` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.frameFunction_rotPair_sum` |
| `BornFinite.GaussianTomography.frameFunction_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.frameFunction_smul` |
| `BornFinite.GaussianTomography.frame_vpRat_sum_even` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.frame_vpRat_sum_even` |
| `BornFinite.GaussianTomography.inertPrimeResidualSystem_linearIndependent` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.inertPrimeResidualSystem_linearIndependent` |
| `BornFinite.GaussianTomography.inertPrimeSpec_eleven` | yes | yes | yes | propext | `#print axioms BornFinite.GaussianTomography.inertPrimeSpec_eleven` |
| `BornFinite.GaussianTomography.inner_rotPairU_rotPairV_eq_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.inner_rotPairU_rotPairV_eq_zero` |
| `BornFinite.GaussianTomography.isFrameSqrt11_witness_p11_norms` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.isFrameSqrt11_witness_p11_norms` |
| `BornFinite.GaussianTomography.isFrame_hermCross` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.isFrame_hermCross` |
| `BornFinite.GaussianTomography.isFrame_rotPair` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.isFrame_rotPair` |
| `BornFinite.GaussianTomography.joint_field_extension_eliminates_finCombResidual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.joint_field_extension_eliminates_finCombResidual` |
| `BornFinite.GaussianTomography.joint_sqrt3_sqrt7_even_valuation_eliminates_combResidual37` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.joint_sqrt3_sqrt7_even_valuation_eliminates_combResidual37` |
| `BornFinite.GaussianTomography.kelvinEq_nonZero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.kelvinEq_nonZero` |
| `BornFinite.GaussianTomography.kelvinEq_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.kelvinEq_x_zero` |
| `BornFinite.GaussianTomography.meridian_complement_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.meridian_complement_of_pole_one` |
| `BornFinite.GaussianTomography.meridian_kelvin_complement_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.meridian_kelvin_complement_of_pole_one` |
| `BornFinite.GaussianTomography.nonneg_continuous_rigidity_iff_continuous_bounded_zero_residual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.nonneg_continuous_rigidity_iff_continuous_bounded_zero_residual` |
| `BornFinite.GaussianTomography.nonneg_eq_zero_on_perp_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.nonneg_eq_zero_on_perp_of_pole_one` |
| `BornFinite.GaussianTomography.nonneg_pole_perturbation_vanishes_on_equator` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.nonneg_pole_perturbation_vanishes_on_equator` |
| `BornFinite.GaussianTomography.nonneg_rigidity_iff_bounded_zero_residual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.nonneg_rigidity_iff_bounded_zero_residual` |
| `BornFinite.GaussianTomography.normSqVec_add_eq_normSqVec_sub_of_ortho` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_add_eq_normSqVec_sub_of_ortho` |
| `BornFinite.GaussianTomography.normSqVec_eqTangentStep_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_eqTangentStep_of_x_zero` |
| `BornFinite.GaussianTomography.normSqVec_kelvinEq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_kelvinEq` |
| `BornFinite.GaussianTomography.normSqVec_pythagEqRot` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_pythagEqRot` |
| `BornFinite.GaussianTomography.normSqVec_rotPairU` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_rotPairU` |
| `BornFinite.GaussianTomography.normSqVec_rotPairV` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.normSqVec_rotPairV` |
| `BornFinite.GaussianTomography.orthoParallelogram_at_e1_iff_zero_of_pythagEqRot_one_invariant` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.orthoParallelogram_at_e1_iff_zero_of_pythagEqRot_one_invariant` |
| `BornFinite.GaussianTomography.pironStep_eq_add_eqTangentStep` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pironStep_eq_add_eqTangentStep` |
| `BornFinite.GaussianTomography.piron_descent_le_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.piron_descent_le_of_pole_one` |
| `BornFinite.GaussianTomography.piron_frame_sum_identity` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.piron_frame_sum_identity` |
| `BornFinite.GaussianTomography.piron_radial_inv_scale_ge_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.piron_radial_inv_scale_ge_of_pole_one` |
| `BornFinite.GaussianTomography.piron_radial_scale_le_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.piron_radial_scale_le_of_pole_one` |
| `BornFinite.GaussianTomography.piron_two_step_eqOrtho_le_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.piron_two_step_eqOrtho_le_of_pole_one` |
| `BornFinite.GaussianTomography.pure_pole_e1_nonneg_eliminates_combResidual3_7_11` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pure_pole_e1_nonneg_eliminates_combResidual3_7_11` |
| `BornFinite.GaussianTomography.pythagEqRot_archimedean_squeeze_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pythagEqRot_archimedean_squeeze_of_pole_one` |
| `BornFinite.GaussianTomography.pythagEqRot_eq_eqTangentStep_of_two_le` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pythagEqRot_eq_eqTangentStep_of_two_le` |
| `BornFinite.GaussianTomography.pythagEqRot_one_eq_eqOrtho` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pythagEqRot_one_eq_eqOrtho` |
| `BornFinite.GaussianTomography.pythagEqRot_one_twice_of_x_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pythagEqRot_one_twice_of_x_zero` |
| `BornFinite.GaussianTomography.pythagEqRot_sandwich_of_pole_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.pythagEqRot_sandwich_of_pole_one` |
| `BornFinite.GaussianTomography.quadRay_add_combResidual37_archimedeanContinuousAt_tomo_e1_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadRay_add_combResidual37_archimedeanContinuousAt_tomo_e1_iff` |
| `BornFinite.GaussianTomography.quadRay_add_finCombResidual_archimedeanContinuousAt_tomo_e1_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadRay_add_finCombResidual_archimedeanContinuousAt_tomo_e1_iff` |
| `BornFinite.GaussianTomography.quadRay_rayProj_e1_pythagEqRot` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadRay_rayProj_e1_pythagEqRot` |
| `BornFinite.GaussianTomography.quadRay_witness_p11_kernel_relation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadRay_witness_p11_kernel_relation` |
| `BornFinite.GaussianTomography.quadRay_witness_p7_kernel_relation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadRay_witness_p7_kernel_relation` |
| `BornFinite.GaussianTomography.quadratic_rigidity_iff_factorsThroughRayProjLinear` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.quadratic_rigidity_iff_factorsThroughRayProjLinear` |
| `BornFinite.GaussianTomography.rayProj_ortho_add_sub` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.rayProj_ortho_add_sub` |
| `BornFinite.GaussianTomography.rayProj_witness_p11_decomp` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.rayProj_witness_p11_decomp` |
| `BornFinite.GaussianTomography.rayProj_witness_p7_decomp` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.rayProj_witness_p7_decomp` |
| `BornFinite.GaussianTomography.s3_isZeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_isZeroWeightFrameFunction` |
| `BornFinite.GaussianTomography.s3_not_satisfiesOrthoParallelogramZero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_not_satisfiesOrthoParallelogramZero` |
| `BornFinite.GaussianTomography.s3_pythagEqRot_invariant_tomo_e23` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_pythagEqRot_invariant_tomo_e23` |
| `BornFinite.GaussianTomography.s3_s7_dual_on_witnesses` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_s7_dual_on_witnesses` |
| `BornFinite.GaussianTomography.s3_s7_linearIndependent` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_s7_linearIndependent` |
| `BornFinite.GaussianTomography.s3_s7_selective_oscillation_near_tomo_e1` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_s7_selective_oscillation_near_tomo_e1` |
| `BornFinite.GaussianTomography.s3_s7_sp11_dual_on_three_witnesses` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_s7_sp11_dual_on_three_witnesses` |
| `BornFinite.GaussianTomography.s3_s7_sp11_linearIndependent` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s3_s7_sp11_linearIndependent` |
| `BornFinite.GaussianTomography.s7_isZeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s7_isZeroWeightFrameFunction` |
| `BornFinite.GaussianTomography.s7_not_satisfiesOrthoParallelogramZero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s7_not_satisfiesOrthoParallelogramZero` |
| `BornFinite.GaussianTomography.s7_pythagEqRot_invariant_v7` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s7_pythagEqRot_invariant_v7` |
| `BornFinite.GaussianTomography.s7_witness_p7_kernel_separation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.s7_witness_p7_kernel_separation` |
| `BornFinite.GaussianTomography.satisfiesOrthoParallelogramZero_of_factorsThroughRayProjLinear` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.satisfiesOrthoParallelogramZero_of_factorsThroughRayProjLinear` |
| `BornFinite.GaussianTomography.signed_rigidity_iff_zero_residual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.signed_rigidity_iff_zero_residual` |
| `BornFinite.GaussianTomography.smul_meridianOrtho_eq_add_kelvinEq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.smul_meridianOrtho_eq_add_kelvinEq` |
| `BornFinite.GaussianTomography.sp11_isZeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp11_isZeroWeightFrameFunction` |
| `BornFinite.GaussianTomography.sp11_not_satisfiesOrthoParallelogramZero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp11_not_satisfiesOrthoParallelogramZero` |
| `BornFinite.GaussianTomography.sp11_pythagEqRot_invariant_v11` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp11_pythagEqRot_invariant_v11` |
| `BornFinite.GaussianTomography.sp11_witness_p11_kernel_separation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp11_witness_p11_kernel_separation` |
| `BornFinite.GaussianTomography.sp_e1_add_eq_of_normSqVec_eq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_e1_add_eq_of_normSqVec_eq` |
| `BornFinite.GaussianTomography.sp_e1_add_pythagEqRot_eq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_e1_add_pythagEqRot_eq` |
| `BornFinite.GaussianTomography.sp_isBoundedOnRays` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_isBoundedOnRays` |
| `BornFinite.GaussianTomography.sp_isCoordSignSymmetric` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_isCoordSignSymmetric` |
| `BornFinite.GaussianTomography.sp_isZeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_isZeroWeightFrameFunction` |
| `BornFinite.GaussianTomography.sp_orthogonal_odd_cancel` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_orthogonal_odd_cancel` |
| `BornFinite.GaussianTomography.sp_seven_eq_s7` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_seven_eq_s7` |
| `BornFinite.GaussianTomography.sp_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_smul` |
| `BornFinite.GaussianTomography.sp_three_eq_s3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_three_eq_s3` |
| `BornFinite.GaussianTomography.sp_vanishes_on_coord_axes` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_vanishes_on_coord_axes` |
| `BornFinite.GaussianTomography.sp_vanishes_on_nine_rays` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.sp_vanishes_on_nine_rays` |
| `BornFinite.GaussianTomography.three_prime_frame_partner_norm_valuations_even` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.three_prime_frame_partner_norm_valuations_even` |
| `BornFinite.GaussianTomography.tomography_matches_nine_rays` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.tomography_matches_nine_rays` |
| `BornFinite.GaussianTomography.tomography_unique` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.tomography_unique` |
| `BornFinite.GaussianTomography.vpRat_normSq_even` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.vpRat_normSq_even` |
| `BornFinite.GaussianTomography.witness_p11_primitive` | yes | yes | yes | none | `#print axioms BornFinite.GaussianTomography.witness_p11_primitive` |
| `BornFinite.GaussianTomography.zeroWeight_rotPair_sum` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.zeroWeight_rotPair_sum` |
| `BornFinite.GaussianTomography.zero_of_coordSignSymmetric_and_orthoParallelogram` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.zero_of_coordSignSymmetric_and_orthoParallelogram` |
| `BornFinite.GaussianTomography.zero_of_nonneg_zeroWeightFrameFunction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.zero_of_nonneg_zeroWeightFrameFunction` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornHermitianCarrier.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornHermitianCarrier.lean](../../../../../../lean4/BornHermitianCarrier.lean)
- sha256 (`bytes`): `7fdb683ab5515376014639d26f6709f2409bec1d13631f8c3f38dadf4e4017d5`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornHermitianCarrier`): recorded sha256 `7fdb683ab5515376014639d26f6709f2409bec1d13631f8c3f38dadf4e4017d5` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornHermitianCarrier`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.HermitianCarrier.normSq_dot_le` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.normSq_dot_le` |
| `BornFinite.HermitianCarrier.trace_rep` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.trace_rep` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/LinearAlgebra/BornHermitianPsdDecomposition.lean`

- file: [fm/lean/Math/LinearAlgebra/BornHermitianPsdDecomposition.lean](../../../../../../lean4/BornHermitianPsdDecomposition.lean)
- sha256 (`bytes`): `21f92d44fe846b08783f3641a47aec5a9b211a453faf4f4cd5c54d1421a06e5f`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornHermitianPsdDecomposition`): recorded sha256 `21f92d44fe846b08783f3641a47aec5a9b211a453faf4f4cd5c54d1421a06e5f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornHermitianPsdDecomposition`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.HermitianPsd.gram_of_psd` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianPsd.gram_of_psd` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornHermitianTraceRepresentation.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornHermitianTraceRepresentation.lean](../../../../../../lean4/BornHermitianTraceRepresentation.lean)
- sha256 (`bytes`): `06463b9a757cf3b567ecdc07cee15df0dde4cad5cf2f214e2b3fcb8b304bad3d`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornHermitianTraceRepresentation`): recorded sha256 `06463b9a757cf3b567ecdc07cee15df0dde4cad5cf2f214e2b3fcb8b304bad3d` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornHermitianTraceRepresentation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.HermitianCarrier.born_representation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.born_representation` |
| `BornFinite.HermitianCarrier.born_rule` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.born_rule` |
| `BornFinite.HermitianCarrier.density_is_state` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.density_is_state` |
| `BornFinite.HermitianCarrier.state_valuation_correspondence` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.HermitianCarrier.state_valuation_correspondence` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/LinearAlgebra/BornLinearExtension.lean`

- file: [fm/lean/Math/LinearAlgebra/BornLinearExtension.lean](../../../../../../lean4/BornLinearExtension.lean)
- sha256 (`bytes`): `9d76112b91323c8481b5a25597337e2922b6987bf34b460f22d5a23019968d17`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornLinearExtension`): recorded sha256 `9d76112b91323c8481b5a25597337e2922b6987bf34b460f22d5a23019968d17` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornLinearExtension`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.OrderedQUnit.linear_extension` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.OrderedQUnit.linear_extension` |

- counts toward the grade: yes

### Lean: `lean4/BornMatrixCarrier.lean`

- file: [lean4/BornMatrixCarrier.lean](../../../../../../lean4/BornMatrixCarrier.lean)
- sha256 (`bytes`): `9637035fc88ea1e974d73efe00457798ad48c28f5d27061fe89c2dbc384ba4df`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornMatrixCarrier`): recorded sha256 `9637035fc88ea1e974d73efe00457798ad48c28f5d27061fe89c2dbc384ba4df` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornMatrixCarrier`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.MatrixCarrier.order_unit` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.MatrixCarrier.order_unit` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/BornNormalization.lean`

- file: [fm/lean/Math/QuantumInfo/BornNormalization.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornNormalization.lean)
- sha256 (`bytes`): `83fdfac8a9b2d61cff987d7a8b8cd7acb809afd851d8d6d0369a3ae2b12004c8`
- cited in: record TFQ-0307 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) (module `BornNormalization`): recorded sha256 `83fdfac8a9b2d61cff987d7a8b8cd7acb809afd851d8d6d0369a3ae2b12004c8` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornNormalization`
- counts toward the grade: no

### Lean: `lean4/BornPsdDecomposition.lean`

- file: [lean4/BornPsdDecomposition.lean](../../../../../../lean4/BornPsdDecomposition.lean)
- sha256 (`bytes`): `6e51927474e64564df8d05ddc75f7c8ac474dc382d0667e3d9a749ac4c5f6aa9`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornPsdDecomposition`): recorded sha256 `6e51927474e64564df8d05ddc75f7c8ac474dc382d0667e3d9a749ac4c5f6aa9` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornPsdDecomposition`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.PsdDecomposition.gram_of_psd` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.PsdDecomposition.gram_of_psd` |

- counts toward the grade: yes

### Lean: `lean4/BornRationalRayObstruction.lean`

- file: [lean4/BornRationalRayObstruction.lean](../../../../../../lean4/BornRationalRayObstruction.lean)
- sha256 (`bytes`): `db82ac8f931e9f0d1c6870a141f3dac4e55f17d4feb437d0109df3ef51649ff0`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json (BornRationalRayObstruction)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json) (module `BornRationalRayObstruction`): recorded sha256 `db82ac8f931e9f0d1c6870a141f3dac4e55f17d4feb437d0109df3ef51649ff0` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornRationalRayObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.RationalRays.exotic_frame_function` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_frame_function` |
| `BornFinite.RationalRays.exotic_neg` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_neg` |
| `BornFinite.RationalRays.exotic_nonneg` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_nonneg` |
| `BornFinite.RationalRays.exotic_not_quadratic` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_not_quadratic` |
| `BornFinite.RationalRays.exotic_odd_smul` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_odd_smul` |
| `BornFinite.RationalRays.exotic_values` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.exotic_values` |
| `BornFinite.RationalRays.pairSign_add_eq_zero` | yes | yes | yes | Quot.sound, propext | `#print axioms BornFinite.RationalRays.pairSign_add_eq_zero` |
| `BornFinite.RationalRays.sgn_frame_sum` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalRays.sgn_frame_sum` |

- counts toward the grade: yes

### Lean: `lean4/BornRationalSphereObstruction.lean`

- file: [lean4/BornRationalSphereObstruction.lean](../../../../../../lean4/BornRationalSphereObstruction.lean)
- sha256 (`bytes`): `50f87e37e9cc467a2b36332fc8e8307bfa71ec9a5b19ac0dc44e36ce3412f6ba`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornRationalSphereObstruction`): recorded sha256 `50f87e37e9cc467a2b36332fc8e8307bfa71ec9a5b19ac0dc44e36ce3412f6ba` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornRationalSphereObstruction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.RationalSphere.parity_frame_function` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalSphere.parity_frame_function` |
| `BornFinite.RationalSphere.parity_not_quadratic` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.RationalSphere.parity_not_quadratic` |

- counts toward the grade: yes

### Lean: `lean4/BornTraceRepresentation.lean`

- file: [lean4/BornTraceRepresentation.lean](../../../../../../lean4/BornTraceRepresentation.lean)
- sha256 (`bytes`): `04fc9c79e4fb5226c4427c81fea96bfaada1fe2ef3bb58863eddc73d48d779c7`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `BornTraceRepresentation`): recorded sha256 `04fc9c79e4fb5226c4427c81fea96bfaada1fe2ef3bb58863eddc73d48d779c7` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornTraceRepresentation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.MatrixCarrier.born_representation` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.MatrixCarrier.born_representation` |
| `BornFinite.MatrixCarrier.born_rule` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.MatrixCarrier.born_rule` |
| `BornFinite.MatrixCarrier.density_is_state` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.MatrixCarrier.density_is_state` |
| `BornFinite.MatrixCarrier.state_valuation_correspondence` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.MatrixCarrier.state_valuation_correspondence` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean`

- file: [fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean)
- sha256 (`bytes`): `f5321cafd6cd91001247dc586aa5752ba5de12286bcf49596919cc2b76a96068`
- cited in: node.lean, node.source
- replay: `none`
- check: `cd lean4 && lake build ContinuumDerivationSpine`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDerivationSpine.continuum_tfq0307_operational_born_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.continuum_tfq0307_operational_born_synthesis` |
| `BornFinite.ContinuumDerivationSpine.five_node_gleason_and_born_spine_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.five_node_gleason_and_born_spine_synthesis` |
| `BornFinite.ContinuumDerivationSpine.no_zero_one_continuum_frameFunctionC` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.no_zero_one_continuum_frameFunctionC` |
| `BornFinite.ContinuumDerivationSpine.no_zero_one_continuum_frameFunctionD` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.no_zero_one_continuum_frameFunctionD` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_qm072_073_090_and_fq_import_boundary_certificates` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_qm072_073_090_and_fq_import_boundary_certificates` |
| `QuantumMechanics.DerivationDagQMClosure.fq_gleason_d3_orthogonal_frame_additivity_eliminates_quartic_rival` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gleason_d3_orthogonal_frame_additivity_eliminates_quartic_rival` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/FiniteQM.lean`

- file: [fm/lean/Sciences/Physics/Quantum/FiniteQM.lean](../../../../../../lean4/FiniteQM.lean)
- sha256 (`bytes`): `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726`
- cited in: record TFQ-0307 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_tfq-0008_lean_replay.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qcd.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qcd.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_dynamics.json) (module `FiniteQM`): recorded sha256 `597ef6e66459a77732751f7e64cbcd0cad8141be1879883e6f50040a8376a726` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build FiniteQM`
- counts toward the grade: no

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean](../../../../../../lean4/GleasonContinuumDevelopment.lean)
- sha256 (`bytes`): `955e014660586c7f2e4e176bf4360ebfc3b7f0f0ce85589a3a46b30f47888225`
- cited in: node.lean, node.source
- replay: `none`
- check: `cd lean4 && lake build GleasonContinuumDevelopment`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDevelopment.basisEscapeState_escapes_to_zero_without_tightness` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.basisEscapeState_escapes_to_zero_without_tightness` |
| `BornFinite.ContinuumDevelopment.dim2AxisCounterexample_isNonnegFrameFunction2` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.dim2AxisCounterexample_isNonnegFrameFunction2` |
| `BornFinite.ContinuumDevelopment.dim2AxisCounterexample_not_quadratic` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.dim2AxisCounterexample_not_quadratic` |
| `BornFinite.ContinuumDevelopment.dim2_projection_measure_obstruction` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.dim2_projection_measure_obstruction` |
| `BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` |
| `BornFinite.ContinuumDevelopment.isFrameFunctionC_restrict3D_of_basis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.isFrameFunctionC_restrict3D_of_basis` |
| `BornFinite.ContinuumDevelopment.pure_state_nonneg_gleason_subspace3D` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.pure_state_nonneg_gleason_subspace3D` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean](../../../../../../lean4/GleasonContinuumShadow.lean)
- sha256 (`bytes`): `2d075ba8c361092e7ca3656198a909d5df47a79f883f084eeec34faca0b0ce24`
- cited in: node.lean, node.source
- replay: `none`
- check: `cd lean4 && lake build GleasonContinuumShadow`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumShadow.isUniformlyRayContinuous_quadRay_constructive` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.isUniformlyRayContinuous_quadRay_constructive` |

- counts toward the grade: yes

### Lean: `lean4/HilbertWalkGleason.lean`

- file: [lean4/HilbertWalkGleason.lean](../../../../../../lean4/HilbertWalkGleason.lean)
- sha256 (`bytes`): `42c9d771c0f1c717bcf7673918fe0ee69046418ca70c1f6fd8ee9972977f9d30`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertWalkGleason`): recorded sha256 `42c9d771c0f1c717bcf7673918fe0ee69046418ca70c1f6fd8ee9972977f9d30` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build HilbertWalkGleason`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `gleason_pack_uniqueness_still_imported` | yes | yes | yes | none | `#print axioms gleason_pack_uniqueness_still_imported` |

- counts toward the grade: yes

### Lean: `lean4/QuarticRivalSeparation.lean`

- file: [lean4/QuarticRivalSeparation.lean](../../../../../../lean4/QuarticRivalSeparation.lean)
- sha256 (`bytes`): `17bb7bdba42a7ea9e389864cd6f5b6ab6537d525b4969b9e441f9db70a7f43e4`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `QuarticRivalSeparation`): recorded sha256 `17bb7bdba42a7ea9e389864cd6f5b6ab6537d525b4969b9e441f9db70a7f43e4` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build QuarticRivalSeparation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `frames_equinorm` | yes | yes | yes | none | `#print axioms frames_equinorm` |

- counts toward the grade: yes

### Python: `dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py`

- file: [dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py](../../../../../../dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py)
- sha256 (`bytes`): `e86d6f3b707ab8290db7f1ccb2bf6954e61550289aa988445b40e00113ff0eb4`
- cited in: node.source
- check: `python -m pytest dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py`
- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/09_finite_hilbert/tfq_0307_gleason_route_for_dimension_at_least_three.md`

- file: [dag/derivations/09_finite_hilbert/tfq_0307_gleason_route_for_dimension_at_least_three.md](../../../../../../09_finite_hilbert/tfq_0307_gleason_route_for_dimension_at_least_three.md)
- sha256 (`lf-normalised`): `cbdaa44b0fba859fe8fe7dd5ada4b13dbeb9c1e39728690a396b044f7798a6ff`
- generated view: listed, not counted
- cited in: record TFQ-0307 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md`

- file: [dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md](../../../../../../dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md)
- sha256 (`lf-normalised`): `2205ed430915b0f634c8931a33cbb51e945183f205db37690a6922e06aa2facc`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json)
- sha256 (`lf-normalised`): `bb7224ff87e7c0de653fb381e4f0a4f8f154ab83d5d30cacfccc89a3f4f12fbd`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/gleason_finite_model_receipt.json`

- file: [dag/derivations/evidence/lean_receipts/gleason_finite_model_receipt.json](../../../../../../evidence/lean_receipts/gleason_finite_model_receipt.json)
- sha256 (`lf-normalised`): `fa587e8d2412019ea267b5b2800899a76e4a07691f2fce864461968e62b3e220`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/lean_receipts/gleason_lean_audit.json`

- file: [dag/derivations/evidence/lean_receipts/gleason_lean_audit.json](../../../../../../evidence/lean_receipts/gleason_lean_audit.json)
- sha256 (`lf-normalised`): `00407d6a0fc0ceb40e57d5917a8f60e2cd79070e1d426c3d5cad10d8e60318a5`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fq-gap-born-uniqueness-gleason-rays.md`

- file: [dag/derivations/independent/fq-gap-born-uniqueness-gleason-rays.md](../../../../../../dag/derivations/independent/fq-gap-born-uniqueness-gleason-rays.md)
- sha256 (`lf-normalised`): `2287aa13e9754b3d90aecfbdb7c94784891443f9004f4a277d29a080f3e32623`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fq-gleason-qi3-frame-functions.md`

- file: [dag/derivations/independent/fq-gleason-qi3-frame-functions.md](../../../../../../dag/derivations/independent/fq-gleason-qi3-frame-functions.md)
- sha256 (`lf-normalised`): `56abd089475a6186dda579ec371f3626785fe54d102d7e87cf7e35d4cfe1e50b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fq-gleason-qi3-rigidity-reduction.md`

- file: [dag/derivations/independent/fq-gleason-qi3-rigidity-reduction.md](../../../../../../dag/derivations/independent/fq-gleason-qi3-rigidity-reduction.md)
- sha256 (`lf-normalised`): `d0c8b2fe839c89c0d659b82bd77cfb968e31acfa5fec883ffd3dd0d2051b2902`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche2_row_sparsity_bell_torsion_and_structure_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche7_wdp_bridge_o03_o05_sector_orbit_and_gleason_rival_witness`

## Routes

Incoming (2):

- `FQ-R-GAP-BORN-UNIQUENESS` `CONDITIONAL_ON_IMPORT`: [FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION](FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION.md) (PROVED_LEAN), [FQ-CABELLO-FRAME-POLYTOPE-146](FQ-CABELLO-FRAME-POLYTOPE-146.md) (COMPUTATIONALLY_CHECKED), [FQ-SORKIN-READOUT-CLASS-QM208](FQ-SORKIN-READOUT-CLASS-QM208.md) (COMPUTATIONALLY_CHECKED), [FQ-POWER-RULE-P2-SELECTION](FQ-POWER-RULE-P2-SELECTION.md) (COMPUTATIONALLY_CHECKED)
- `FRO-R-BACK-CT-PROBABILITY-TO-BORN` `GAP_NO_DERIVATION`: [CT-PROBABILITY-2016-SOURCE](CT-PROBABILITY-2016-SOURCE.md) (SOURCE_RECORD)

Outgoing (1):

- `SCI-R-QI-MODEL-ADMISSION` `CONDITIONAL_ON_IMPORT`: [QI-MODEL-ADMISSION](QI-MODEL-ADMISSION.md) (IMPORTED_ASSUMPTION)
