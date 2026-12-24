# FQ-BORN-QI3-CONTINUUM-COMPLETION

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Package a unique continuous extension of a uniformly ray-continuous nonnegative rational frame function on Q(i)^3 to all complex rays, represented by the embedded tomography matrix with Hermitian symmetry, trace one and complex positive semidefiniteness. Also prove the general converse instance IsUniformlyRayContinuous (quadRay rho). This target retains uniform continuity; it is not the pointwise-to-uniform problem.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 14
- cited Lean, Rust or Python symbols found in their in-repo files: 37
- distinct cited Lean declarations covered by a current replay receipt: 17
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- uniform ray continuity
- nonnegativity
- complex completion and rational density

## Bottleneck

The quantitative square-root continuity estimate (abs_quadRay_sub_le_sqrt) and explicit rational modulus rationalRayModulus (isUniformlyRayContinuous_quadRay_constructive) are formalized in GleasonContinuumShadow; factorized Gaussian-rational density-matrix approximation on C^3 (factorizedState3_born_prob_error_le), d \>= 3 three-dimensional subspace restriction and principal submatrix overlap compatibility (isFrameFunctionC_restrict3D_of_basis, compat_submatrix3D_overlap, gleason_subspace3D_of_continuousD), and infinite-dimensional l^2(N) tightness vs. basis escape (tail_weight_le_of_tight, basisEscapeState_escapes_to_zero_without_tightness) are formalized in GleasonContinuumDevelopment. Uniform ray continuity on Q(i)^3, R/C Cauchy completion, and finite-rank tightness in infinite dimensions remain explicit continuum imports; pointwise-to-uniform on Q(i)^3 remains FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM (OPEN).

## Source status

Kernel-checked across fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean, fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean, fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean, and lean4/ContinuumDerivationSpine.lean. born_density_matrix_of_uniformlyRayContinuous packages the extension F f of a nonnegative uniformly ray-continuous frame function as Re \<v, rhoC v\>/\<v, v\> on C^3 \\ {0} for the unique positive semidefinite trace-one matrix rhoC = toMatrix (tomographyForm f) (eq_of_re_dotC_mulVec_self, F_eq_QcRay), and uniformlyRayContinuous_frameFunction_iff characterizes uniformly ray-continuous frame functions on Q(i)^3 as trace-one rational Hermitian Rayleigh quotients. GleasonContinuumShadow adds the quantitative bound abs_quadRay_sub_le_sqrt, sq_quadRay_sub_le, the explicit rational modulus rationalRayModulus (isUniformlyRayContinuous_quadRay_constructive), and 9-ray tomography stability (tomography_quadRay_error_le). GleasonContinuumDevelopment adds factorized Gaussian-rational density-matrix approximation on C^3 (toMatrix_factorizedState3_posSemidef_and_trace_one, factorizedState3_born_prob_error_le, complex_hermitian_unique_of_rayleigh_eq), d \>= 3 principal submatrix overlap compatibility and 3D subspace restriction (compat_submatrix3D_overlap, eq_of_complexQuadFormD_eq, isFrameFunctionC_restrict3D_of_basis, gleason_subspace3D_of_continuousD), and l^2(N) finite-rank tightness vs. rank-one basis escape (tail_weight_le_of_tight, basisEscapeState_escapes_to_zero_without_tightness). All 1078 named declarations across the nine Gleason modules carry #print axioms reports with only propext, Classical.choice and Quot.sound (dag/derivations/evidence/lean_receipts/gleason_lean_audit.json; verified fail-closed on 2026-11-12 by the Python audit, run record dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_12.json, and on 2026-11-17 by gleason-checks lean-audit in code/rust/src/gleason_checks, which replaces it, run record dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17.json). The declared uniform continuity and completion premises are retained, so the node is CONDITIONAL.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`

- file: [fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean)
- sha256 (`bytes`): `da3667699509596e37169bc8c58f57c50e01218db88f2c8e0a748782208f2055`
- cited in: node.source
- replay: `none`
- check: `cd lean4 && lake build BornGaussianFiniteModel`
- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean](../../../../../../lean4/BornGaussianTomographyReduction.lean)
- sha256 (`bytes`): `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a`
- cited in: node.lean, node.source, record TFQ-1060
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-gleason-qi3-frame-functions_lean_replay.json) (module `BornGaussianTomographyReduction`): recorded sha256 `745cd957f5d93e9bcb10f2f28154d779a152f9718caf4fcc788d7a714c3a371a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornGaussianTomographyReduction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianTomography.tomography_trace_one` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.tomography_trace_one` |
| `BornFinite.GaussianTomography.tomography_unique` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GaussianTomography.tomography_unique` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean`

- file: [fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean)
- sha256 (`bytes`): `f5321cafd6cd91001247dc586aa5752ba5de12286bcf49596919cc2b76a96068`
- cited in: node.lean, node.source, record TFQ-1060
- replay: `none`
- check: `cd lean4 && lake build ContinuumDerivationSpine`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDerivationSpine.five_node_gleason_and_born_spine_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.five_node_gleason_and_born_spine_synthesis` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean](../../../../../../lean4/GleasonBornCompletion.lean)
- sha256 (`bytes`): `e5cf793ba4626826123d8d8b0207b01dcca765e316e0c602985769c07b971646`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json (GleasonBornCompletion), record TFQ-1060
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json) (module `GleasonBornCompletion`): recorded sha256 `e5cf793ba4626826123d8d8b0207b01dcca765e316e0c602985769c07b971646` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonBornCompletion`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.BornCompletion.F_eq_QcRay` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.F_eq_QcRay` |
| `BornFinite.BornCompletion.born_density_matrix_of_uniformlyRayContinuous` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.born_density_matrix_of_uniformlyRayContinuous` |
| `BornFinite.BornCompletion.eq_of_re_dotC_mulVec_self` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.eq_of_re_dotC_mulVec_self` |
| `BornFinite.BornCompletion.eq_on_nonzero_of_eq_on_ι` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.eq_on_nonzero_of_eq_on_ι` |
| `BornFinite.BornCompletion.isUniformlyRayContinuous_quadRay` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.isUniformlyRayContinuous_quadRay` |
| `BornFinite.BornCompletion.mulVec_ι` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.mulVec_ι` |
| `BornFinite.BornCompletion.toMatrix` | yes | yes | yes | module-level | `#print axioms BornFinite.BornCompletion.toMatrix` |
| `BornFinite.BornCompletion.toMatrix_isHermitian` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.toMatrix_isHermitian` |
| `BornFinite.BornCompletion.toMatrix_posSemidef` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.toMatrix_posSemidef` |
| `BornFinite.BornCompletion.trace_toMatrix` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.trace_toMatrix` |
| `BornFinite.BornCompletion.uniformlyRayContinuous_frameFunction_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.BornCompletion.uniformlyRayContinuous_frameFunction_iff` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean](../../../../../../lean4/GleasonContinuumDevelopment.lean)
- sha256 (`bytes`): `955e014660586c7f2e4e176bf4360ebfc3b7f0f0ce85589a3a46b30f47888225`
- cited in: node.lean, node.source, record TFQ-1060
- replay: `none`
- check: `cd lean4 && lake build GleasonContinuumDevelopment`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDevelopment.basisEscapeState_escapes_to_zero_without_tightness` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.basisEscapeState_escapes_to_zero_without_tightness` |
| `BornFinite.ContinuumDevelopment.compat_submatrix3D_overlap` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.compat_submatrix3D_overlap` |
| `BornFinite.ContinuumDevelopment.complex_hermitian_unique_of_rayleigh_eq` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.complex_hermitian_unique_of_rayleigh_eq` |
| `BornFinite.ContinuumDevelopment.eq_of_complexQuadFormD_eq` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.eq_of_complexQuadFormD_eq` |
| `BornFinite.ContinuumDevelopment.factorizedState3_born_prob_error_le` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.factorizedState3_born_prob_error_le` |
| `BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` |
| `BornFinite.ContinuumDevelopment.isFrameFunctionC_restrict3D_of_basis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.isFrameFunctionC_restrict3D_of_basis` |
| `BornFinite.ContinuumDevelopment.tail_weight_le_of_tight` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.tail_weight_le_of_tight` |
| `BornFinite.ContinuumDevelopment.toMatrix_factorizedState3_posSemidef_and_trace_one` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.toMatrix_factorizedState3_posSemidef_and_trace_one` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean](../../../../../../lean4/GleasonContinuumShadow.lean)
- sha256 (`bytes`): `2d075ba8c361092e7ca3656198a909d5df47a79f883f084eeec34faca0b0ce24`
- cited in: node.lean, node.source, record TFQ-1060
- replay: `none`
- check: `cd lean4 && lake build GleasonContinuumShadow`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumShadow.abs_quadRay_sub_le_sqrt` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.abs_quadRay_sub_le_sqrt` |
| `BornFinite.ContinuumShadow.exoticQi3_aliases_maximallyMixed_on_witness_111` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.exoticQi3_aliases_maximallyMixed_on_witness_111` |
| `BornFinite.ContinuumShadow.isUniformlyRayContinuous_quadRay_constructive` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.isUniformlyRayContinuous_quadRay_constructive` |
| `BornFinite.ContinuumShadow.rationalRayModulus` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.rationalRayModulus` |
| `BornFinite.ContinuumShadow.sq_quadRay_sub_le` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.sq_quadRay_sub_le` |
| `BornFinite.ContinuumShadow.tomography_quadRay_error_le` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumShadow.tomography_quadRay_error_le` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean`

- file: [fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean](../../../../../../../../fm/lean/Math/QuantumInfo/GleasonGaussianBridge.lean)
- sha256 (`bytes`): `14f8dcb078c889c6acd220703697eea784d9d65b95c442972b63476f7c17e55f`
- cited in: node.lean, node.source, record TFQ-1060
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json) (module `GleasonGaussianBridge`): recorded sha256 `14f8dcb078c889c6acd220703697eea784d9d65b95c442972b63476f7c17e55f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonGaussianBridge`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GleasonBridge.F_ι` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GleasonBridge.F_ι` |
| `BornFinite.GleasonBridge.born_of_uniformlyRayContinuous` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GleasonBridge.born_of_uniformlyRayContinuous` |
| `BornFinite.GleasonBridge.continuousOn_F` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GleasonBridge.continuousOn_F` |
| `BornFinite.GleasonBridge.isFrameFunctionC_F` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms BornFinite.GleasonBridge.isFrameFunctionC_F` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/continuum_lift.rs`

- file: [code/rust/src/qm/campaigns/continuum_lift.rs](../../../../../../code/rust/src/qm/campaigns/continuum_lift.rs)
- sha256 (`bytes`): `22479cf2f7002a2bfc071bbfb6bf7f9f283d267d15115c94166121c56314cfa9`
- cited in: node.rust, record TFQ-1060

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/hilbert_lift_completion.rs`

- file: [code/rust/src/qm/hilbert_lift_completion.rs](../../../../../../code/rust/src/qm/hilbert_lift_completion.rs)
- sha256 (`bytes`): `dd5e7d6aa4a5447328499f964867e2da125b9ed1fd74b6133dc8fcd8a10135e3`
- cited in: node.rust, record TFQ-1060
- check: `cd code/rust && cargo test -p theory_of_finite_qm padding_is_isometric_and_cocone`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `certify` (rust_symbol) | yes | yes | yes | - | - |
| `modulus_holds` (rust_symbol) | yes | yes | yes | - | - |
| `padding_is_isometric_and_cocone` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm padding_is_isometric_and_cocone` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md`

- file: [dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md](../../../../../../dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md)
- sha256 (`lf-normalised`): `2205ed430915b0f634c8931a33cbb51e945183f205db37690a6922e06aa2facc`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1060_fq_born_qi3_continuum_completion.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1060_fq_born_qi3_continuum_completion.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1060_fq_born_qi3_continuum_completion.md)
- sha256 (`lf-normalised`): `0c6c732ab5a738a4e1926b9687f438448c4e1d77d55bde43a3c2aee624ac5db5`
- generated view: listed, not counted
- cited in: record TFQ-1060
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json)
- sha256 (`lf-normalised`): `d0019f55515b978b94d127467e5ece00baa85dc968bbc50f60b11422529c5660`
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

- `FQ-R-BORN-QI3-CONTINUUM-COMPLETION` `CONDITIONAL_ON_IMPORT`: [FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY](FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY.md) (CONDITIONAL), [FQ-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS](FQ-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS.md) (CONDITIONAL)

Outgoing (0):

