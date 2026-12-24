# FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Let f : GVec -\> Q be a frame function on Q(i)^3 (IsFrameFunction f). Decide whether Archimedean continuity of f at every nonzero vector (IsArchimedeanContinuousEverywhere f: pointwise epsilon-delta continuity in the Euclidean squared distance distSqVec) implies uniform continuity on rays (IsUniformlyRayContinuous f: one rational delta per rational epsilon in the squared ray distance raySinSq). State separately the signed version (all frame functions) and the nonnegative version (IsNonnegFrameFunction f) needed for probability-valued Born reconstruction; the signed version implies the nonnegative one.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 12
- cited Lean, Rust or Python symbols found in their in-repo files: 35
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The five-way equivalence (tfq1057_signed_residual_five_way_equivalence) reduces pointwise-to-uniform rigidity on Q(i)^3 to discharging HasSublinearChainDriftFrom or HasBoundedUncanceledChainDriftFrom from IsPointwiseRayContinuous + IsFrameFunction, or constructing a global 3-frame-additive pointwise-continuous non-quadratic counterexample. Fixed-anchor delta-collar meridian chains require k(delta) -\> infinity steps (no_uniform_step_bound_for_delta_collar_meridian_chains), moving-pole 3-frame cancellation faces equatorial partner dispersion 1 \<= raySinSq v y1 + raySinSq v y2 + raySinSq v y3 across any moving orthogonal 3-frame of poles (moving_frame_equatorial_dispersion_ge_one), and Q(i)^3 lacks Baire compactness to select a single collar-oscillation piece (InCollarOscillationPiece) with nonempty interior, while linearDriftChain, dedekindRayCut, quarticRayProfile, and signedCubicProfile demonstrate 1/k step-drift accumulation on partial-frame models.

## Source status

Open regularity question on Q(i)^3. Across Sections 1-12 of fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean and Stage 10 of fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean (audited in dag/derivations/evidence/lean_receipts/gleason_lean_audit.json across 1078 declarations in 9 modules), Lean formalizes: the exact rational equivalence IsPointwiseRayContinuous \<-\> IsArchimedeanContinuousEverywhere; the five-way signed residual equivalence (tfq1057_signed_residual_five_way_equivalence) linking f = quadRay (tomographyForm f), IsUniformlyRayContinuous f, HasBoundedAnchorAmplificationOn nineAnchorsList, HasSublinearChainDriftFrom, and HasBoundedUncanceledChainDriftFrom; the k(delta) -\> infinity step-count scaling no-go for delta-collar meridian-Kelvin chains (no_uniform_step_bound_for_delta_collar_meridian_chains, witness111_no_uniform_step_meridian_chain_from_nineAnchors, witness123_no_uniform_step_meridian_chain_from_fifteenAnchorBisector); moving-pole reachability vs. moving-frame equatorial dispersion \>= 1 (moving_pole_meridian_step_reaches_any_ray, moving_frame_equatorial_dispersion_ge_one); Baire collar-oscillation pieces (InCollarOscillationPiece, meridian_step_drift_le_of_inCollarOscillationPiece); continuity-free vanishing of one-sided zero-weight residuals (quadRay_eq_of_one_sided_residual_nonneg); and four constructive partial-frame counterexample families (linearDriftChain, dedekindRayCut, quarticRayProfile, signedCubicProfile) plus s3_leadAll.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`

- file: [fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean)
- sha256 (`bytes`): `da3667699509596e37169bc8c58f57c50e01218db88f2c8e0a748782208f2055`
- cited in: node.lean, node.source, record TFQ-1057
- replay: `none`
- check: `cd lean4 && lake build BornGaussianFiniteModel`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFiniteModel.InCollarOscillationPiece` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.InCollarOscillationPiece` |
| `BornFinite.GaussianFiniteModel.anchor_meridian_kelvin_bridge` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.anchor_meridian_kelvin_bridge` |
| `BornFinite.GaussianFiniteModel.dedekindRayCut_isPointwiseRayContinuous` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.dedekindRayCut_isPointwiseRayContinuous` |
| `BornFinite.GaussianFiniteModel.dedekindRayCut_not_isFrameFunction` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.dedekindRayCut_not_isFrameFunction` |
| `BornFinite.GaussianFiniteModel.fixed_anchor_frame_isolation_obstruction` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.fixed_anchor_frame_isolation_obstruction` |
| `BornFinite.GaussianFiniteModel.frame_raySinSq_sum_eq_two` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.frame_raySinSq_sum_eq_two` |
| `BornFinite.GaussianFiniteModel.hasBoundedAnchorAmplificationOn_iff_zero_of_pointwise` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.hasBoundedAnchorAmplificationOn_iff_zero_of_pointwise` |
| `BornFinite.GaussianFiniteModel.isPointwiseRayContinuous_iff_isArchimedeanContinuousEverywhere` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.isPointwiseRayContinuous_iff_isArchimedeanContinuousEverywhere` |
| `BornFinite.GaussianFiniteModel.meridian_step_drift_le_of_inCollarOscillationPiece` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.meridian_step_drift_le_of_inCollarOscillationPiece` |
| `BornFinite.GaussianFiniteModel.meridian_uniform_equatorial_continuity_of_pole_continuous` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.meridian_uniform_equatorial_continuity_of_pole_continuous` |
| `BornFinite.GaussianFiniteModel.moving_frame_equatorial_dispersion_ge_one` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.moving_frame_equatorial_dispersion_ge_one` |
| `BornFinite.GaussianFiniteModel.moving_pole_meridian_step_reaches_any_ray` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.moving_pole_meridian_step_reaches_any_ray` |
| `BornFinite.GaussianFiniteModel.no_uniform_step_bound_for_delta_collar_meridian_chains` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.no_uniform_step_bound_for_delta_collar_meridian_chains` |
| `BornFinite.GaussianFiniteModel.not_hasBoundedUncanceledChainDriftFrom_s3_leadAll` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.not_hasBoundedUncanceledChainDriftFrom_s3_leadAll` |
| `BornFinite.GaussianFiniteModel.piron_zero_slack_step_partner_bridge` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.piron_zero_slack_step_partner_bridge` |
| `BornFinite.GaussianFiniteModel.quadRay_eq_of_one_sided_residual_nonneg` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.quadRay_eq_of_one_sided_residual_nonneg` |
| `BornFinite.GaussianFiniteModel.quarticRayProfile_isPointwiseRayContinuous` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.quarticRayProfile_isPointwiseRayContinuous` |
| `BornFinite.GaussianFiniteModel.quarticRayProfile_not_quadratic` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.quarticRayProfile_not_quadratic` |
| `BornFinite.GaussianFiniteModel.signedCubicProfile_isPointwiseRayContinuous` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.signedCubicProfile_isPointwiseRayContinuous` |
| `BornFinite.GaussianFiniteModel.signedCubicProfile_off_axis_frame_defect` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.signedCubicProfile_off_axis_frame_defect` |
| `BornFinite.GaussianFiniteModel.sublinear_vs_inv_k_chain_drift_dichotomy` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.sublinear_vs_inv_k_chain_drift_dichotomy` |
| `BornFinite.GaussianFiniteModel.tfq1057_moving_frame_baire_and_signed_counterexample_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.tfq1057_moving_frame_baire_and_signed_counterexample_synthesis` |
| `BornFinite.GaussianFiniteModel.tfq1057_signed_residual_five_way_equivalence` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.tfq1057_signed_residual_five_way_equivalence` |
| `BornFinite.GaussianFiniteModel.tfq1057_sublinear_drift_and_counterexample_dichotomy` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.tfq1057_sublinear_drift_and_counterexample_dichotomy` |
| `BornFinite.GaussianFiniteModel.uniformlyRayContinuous_iff_pointwise_and_bounded_anchor_amplification` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.uniformlyRayContinuous_iff_pointwise_and_bounded_anchor_amplification` |
| `BornFinite.GaussianFiniteModel.uniformlyRayContinuous_iff_pointwise_and_dense_uniform_modulus` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.uniformlyRayContinuous_iff_pointwise_and_dense_uniform_modulus` |
| `BornFinite.GaussianFiniteModel.witness111_no_uniform_step_meridian_chain_from_nineAnchors` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.witness111_no_uniform_step_meridian_chain_from_nineAnchors` |
| `BornFinite.GaussianFiniteModel.witness123_no_uniform_step_meridian_chain_from_fifteenAnchorBisector` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.witness123_no_uniform_step_meridian_chain_from_fifteenAnchorBisector` |
| `BornFinite.GaussianFiniteModel.zero_of_zeroWeight_supported_in_polar_cap` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.zero_of_zeroWeight_supported_in_polar_cap` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean](../../../../../../lean4/BornGaussianTomographyReduction.lean)
- sha256 (`bytes`): `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a`
- cited in: node.lean, node.source, record TFQ-1057
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json) (module `BornGaussianTomographyReduction`): recorded sha256 `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianTomographyReduction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianTomography.IsArchimedeanContinuousAt` | yes | yes | yes | module-level | `#print axioms BornFinite.GaussianTomography.IsArchimedeanContinuousAt` |
| `BornFinite.GaussianTomography.IsArchimedeanContinuousEverywhere` | yes | yes | yes | module-level | `#print axioms BornFinite.GaussianTomography.IsArchimedeanContinuousEverywhere` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean`

- file: [fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean)
- sha256 (`bytes`): `f5321cafd6cd91001247dc586aa5752ba5de12286bcf49596919cc2b76a96068`
- cited in: node.lean, node.source, record TFQ-1057
- replay: `none`
- check: `cd lean4 && lake build ContinuumDerivationSpine`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDerivationSpine.tfq1057_collar_chain_and_drift_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.tfq1057_collar_chain_and_drift_synthesis` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean`

- file: [fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean](../../../../../../../../fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean)
- sha256 (`bytes`): `14f8dcb078c889c6acd220703697eea784d9d65b95c442972b63476f7c17e55f`
- cited in: node.lean, node.source, record TFQ-1057
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json) (module `GleasonGaussianBridge`): recorded sha256 `14f8dcb078c889c6acd220703697eea784d9d65b95c442972b63476f7c17e55f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonGaussianBridge`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GleasonBridge.IsUniformlyRayContinuous` | yes | yes | yes | module-level | `#print axioms BornFinite.GleasonBridge.IsUniformlyRayContinuous` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/frame_function.rs`

- file: [code/rust/src/qm/campaigns/frame_function.rs](../../../../../../code/rust/src/qm/campaigns/frame_function.rs)
- sha256 (`bytes`): `2fc7d9ad8d80a925debf8d6b76876215716e87dba8875f342620abdb60e34a43`
- cited in: node.rust, record TFQ-1057

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/gleason.rs`

- file: [code/rust/src/qm/campaigns/gleason.rs](../../../../../../code/rust/src/qm/campaigns/gleason.rs)
- sha256 (`bytes`): `83de9c4539f75b8769d5dc5f4c40ff7ea7f0c8c8a470544c60d3c5aa994bd779`
- cited in: node.rust, record TFQ-1057

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_cabello_hypergraph` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Python: `dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py`

- file: [dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py](../../../../../../dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py)
- sha256 (`bytes`): `e86d6f3b707ab8290db7f1ccb2bf6954e61550289aa988445b40e00113ff0eb4`
- cited in: record TFQ-1057
- check: `python -m pytest dag/derivations/implementation/checker_tests/test_fq_gleason_qi3_frame_functions.py`
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md`

- file: [dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md](../../../../../../dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md)
- sha256 (`lf-normalised`): `2205ed430915b0f634c8931a33cbb51e945183f205db37690a6922e06aa2facc`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1057_fq_gleason_qi3_pointwise_to_uniform.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1057_fq_gleason_qi3_pointwise_to_uniform.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1057_fq_gleason_qi3_pointwise_to_uniform.md)
- sha256 (`lf-normalised`): `44ce75cbd61b94eafed5451da3507b0eb23eba528a384c40b8f031201e470f6d`
- generated view: listed, not counted
- cited in: record TFQ-1057
- counts toward the grade: no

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

### Documents and data: `dag/derivations/evidence/reviews/pr500/manifest.json`

- file: [dag/derivations/evidence/reviews/pr500/manifest.json](../../../../../../dag/derivations/evidence/reviews/pr500/manifest.json)
- sha256 (`lf-normalised`): `c32d8f516a5d51ea49c8a18535dc4423363527c2a7fcbe27681c2bf269ff2e5f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/reviews/pr500/review.md`

- file: [dag/derivations/evidence/reviews/pr500/review.md](../../../../../../dag/derivations/evidence/reviews/pr500/review.md)
- sha256 (`lf-normalised`): `ba7c9cce9598da12b30e194be375b1c48bfd9df89ee5f3f7f95aed943d689e26`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `FQ-R-GLEASON-QI3-POINTWISE-TO-UNIFORM` `GAP_NO_DERIVATION`: [FQ-GLEASON-FRAME-CARRIERS](FQ-GLEASON-FRAME-CARRIERS.md) (DEFINITION)

Outgoing (0):

