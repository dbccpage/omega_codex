# FQ-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For F : C^3 -\> R and W : R, assume GleasonComplex.IsFrameFunctionC F W (complex nonzero-scalar invariance and weight W on each nonzero orthogonal triple) and ContinuousOn F {v | v != 0}. Then there is a complex orthonormal frame p,q,r and real coefficients M,alpha,m with F(v) = (M |\<p,v\>|^2 + alpha |\<q,v\>|^2 + m |\<r,v\>|^2)/||v||^2 for every nonzero v. Signed functions are allowed.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 11
- cited Lean, Rust or Python symbols found in their in-repo files: 22
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- real/complex carriers, completeness and compactness
- frame identity and scalar invariance
- continuity away from zero

## Bottleneck

GleasonContinuumDevelopment formalizes continuity-free sInf/sSup bounds (0 \<= sInf \<= W/3 \<= sSup \<= W) on S^2 and S^5, continuity-free pure-state and axisymmetric mixed-state Gleason representations, continuity-free reduction of general triaxial mixed states from orthogonal extrema (exists_min_perp_of_max_and_min, mixed_state_gleason_real_of_extrema), compactness extremum attainment under ContinuousOn on sphere3 and sphereC (attainsExtrema_of_continuousOn_sphere3, attainsExtremaC_of_continuousOn_sphereC, nonneg_gleason_real_of_continuousOn_sphere3, complex_eigenvalues_nonneg_and_ordered), and 3D-subspace restriction in finite dimensions d \>= 3 (gleason_subspace3D_of_continuousD). Automatic continuity from nonnegativity alone on S^2 without ContinuousOn or AttainsExtrema, and infinite-dimensional trace-class σ-additivity without tightness (IsTightState), remain external to this declaration.

## Source status

gleason_complex and gleason_real in lean4/GleasonComplexSphere.lean and lean4/GleasonRealSphere.lean, together with the S^2 and S^5 unit-sphere compactness, extremum-attainment, isotropic-deflation, spectral-ordering, and d \>= 3 subspace-restriction theorems in fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean and Stage 10 of fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean (tfq1059_real_and_complex_sphere_spectral_synthesis), are kernel-checked across the 1078-declaration nine-module Gleason audit in dag/derivations/evidence/lean_receipts/gleason_lean_audit.json. Contrasted against moving_rational_near_maximizer_no_rational_maximizer in fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean, this isolates the exact continuum compactness price on S^2 and S^5 while remaining CONDITIONAL on the continuum carrier and continuity premise.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`

- file: [fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean)
- sha256 (`bytes`): `da3667699509596e37169bc8c58f57c50e01218db88f2c8e0a748782208f2055`
- cited in: node.lean, node.source, record TFQ-1059
- replay: `none`
- check: `cd lean4 && lake build BornGaussianFiniteModel`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.GaussianFiniteModel.moving_rational_near_maximizer_no_rational_maximizer` | yes | yes | yes | - | `#print axioms BornFinite.GaussianFiniteModel.moving_rational_near_maximizer_no_rational_maximizer` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean`

- file: [fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean)
- sha256 (`bytes`): `f5321cafd6cd91001247dc586aa5752ba5de12286bcf49596919cc2b76a96068`
- cited in: node.lean, node.source, record TFQ-1059
- replay: `none`
- check: `cd lean4 && lake build ContinuumDerivationSpine`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDerivationSpine.tfq1059_real_and_complex_sphere_spectral_synthesis` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDerivationSpine.tfq1059_real_and_complex_sphere_spectral_synthesis` |

- counts toward the grade: yes

### Lean: `lean4/GleasonComplexSphere.lean`

- file: [lean4/GleasonComplexSphere.lean](../../../../../../lean4/GleasonComplexSphere.lean)
- sha256 (`bytes`): `72f3eaf6b95f5efaaca94bf90fb639b6849659b869c74ae6df03b3c912743ccc`
- cited in: node.lean, node.source, record TFQ-1059
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json) (module `GleasonComplexSphere`): recorded sha256 `72f3eaf6b95f5efaaca94bf90fb639b6849659b869c74ae6df03b3c912743ccc` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonComplexSphere`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `GleasonComplex.gleason_complex` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GleasonComplex.gleason_complex` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`

- file: [fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean](../../../../../../lean4/GleasonContinuumDevelopment.lean)
- sha256 (`bytes`): `955e014660586c7f2e4e176bf4360ebfc3b7f0f0ce85589a3a46b30f47888225`
- cited in: node.lean, node.source, record TFQ-1059
- replay: `none`
- check: `cd lean4 && lake build GleasonContinuumDevelopment`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornFinite.ContinuumDevelopment.continuum_piron_subadditivity` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.continuum_piron_subadditivity` |
| `BornFinite.ContinuumDevelopment.gleason_basis3D_of_continuousD` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.gleason_basis3D_of_continuousD` |
| `BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.gleason_subspace3D_of_continuousD` |
| `BornFinite.ContinuumDevelopment.nonneg_continuum_frameFunction_bounds` | yes | yes | yes | - | `#print axioms BornFinite.ContinuumDevelopment.nonneg_continuum_frameFunction_bounds` |
| `GleasonComplex.attainsExtremaC_of_continuousOn_sphereC` | yes | yes | yes | - | `#print axioms GleasonComplex.attainsExtremaC_of_continuousOn_sphereC` |
| `GleasonComplex.axisymmetric_mixed_state_nonneg_gleason_complex` | yes | yes | yes | - | `#print axioms GleasonComplex.axisymmetric_mixed_state_nonneg_gleason_complex` |
| `GleasonComplex.complex_eigenvalues_nonneg_and_ordered` | yes | yes | yes | - | `#print axioms GleasonComplex.complex_eigenvalues_nonneg_and_ordered` |
| `GleasonComplex.pure_state_nonneg_gleason_complex` | yes | yes | yes | - | `#print axioms GleasonComplex.pure_state_nonneg_gleason_complex` |
| `GleasonComplex.sSup_sphereC_bounds_of_nonnegC` | yes | yes | yes | - | `#print axioms GleasonComplex.sSup_sphereC_bounds_of_nonnegC` |
| `GleasonReal.attainsExtrema_of_continuousOn_sphere3` | yes | yes | yes | - | `#print axioms GleasonReal.attainsExtrema_of_continuousOn_sphere3` |
| `GleasonReal.axisymmetric_mixed_state_nonneg_gleason_real` | yes | yes | yes | - | `#print axioms GleasonReal.axisymmetric_mixed_state_nonneg_gleason_real` |
| `GleasonReal.exists_min_perp_of_max_and_min` | yes | yes | yes | - | `#print axioms GleasonReal.exists_min_perp_of_max_and_min` |
| `GleasonReal.mixed_state_gleason_real_of_extrema` | yes | yes | yes | - | `#print axioms GleasonReal.mixed_state_gleason_real_of_extrema` |
| `GleasonReal.nonneg_gleason_real_of_continuousOn_sphere3` | yes | yes | yes | - | `#print axioms GleasonReal.nonneg_gleason_real_of_continuousOn_sphere3` |
| `GleasonReal.pure_state_nonneg_gleason_real` | yes | yes | yes | - | `#print axioms GleasonReal.pure_state_nonneg_gleason_real` |
| `GleasonReal.sSup_sphere3_bounds_of_nonneg` | yes | yes | yes | - | `#print axioms GleasonReal.sSup_sphere3_bounds_of_nonneg` |

- counts toward the grade: yes

### Lean: `lean4/GleasonRealSphere.lean`

- file: [lean4/GleasonRealSphere.lean](../../../../../../lean4/GleasonRealSphere.lean)
- sha256 (`bytes`): `ecd7c942cfa705269182348b834edc16e89165c4c4a05aaba7368ae401f85efb`
- cited in: node.lean, node.source, record TFQ-1059
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-born-qi3-continuum-completion_lean_replay.json) (module `GleasonRealSphere`): recorded sha256 `ecd7c942cfa705269182348b834edc16e89165c4c4a05aaba7368ae401f85efb` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonRealSphere`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `GleasonReal.gleason_real` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GleasonReal.gleason_real` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/born_gleason.rs`

- file: [code/rust/src/qm/campaigns/born_gleason.rs](../../../../../../code/rust/src/qm/campaigns/born_gleason.rs)
- sha256 (`bytes`): `2f11ae8b6612ff9e2efcd9c068d1810c3f0a79bad37e82b6511bc7fb26bd2053`
- cited in: node.rust, record TFQ-1059

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ConditionalUniqueness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/gleason.rs`

- file: [code/rust/src/qm/campaigns/gleason.rs](../../../../../../code/rust/src/qm/campaigns/gleason.rs)
- sha256 (`bytes`): `83de9c4539f75b8769d5dc5f4c40ff7ea7f0c8c8a470544c60d3c5aa994bd779`
- cited in: node.rust, record TFQ-1059

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_cabello_hypergraph` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md`

- file: [dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md](../../../../../../dag/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md)
- sha256 (`lf-normalised`): `2205ed430915b0f634c8931a33cbb51e945183f205db37690a6922e06aa2facc`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1059_fq_gleason_c3_continuous_frame_functions.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1059_fq_gleason_c3_continuous_frame_functions.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1059_fq_gleason_c3_continuous_frame_functions.md)
- sha256 (`lf-normalised`): `bbbda5a9bad136f265d61ead246da3c3535e314c0fb23ecbd6ef4fdbafcd4a12`
- generated view: listed, not counted
- cited in: record TFQ-1059
- counts toward the grade: no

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

- `FQ-R-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS` `CONDITIONAL_ON_IMPORT`: [FQ-GLEASON-FRAME-CARRIERS](FQ-GLEASON-FRAME-CARRIERS.md) (DEFINITION)

Outgoing (2):

- `FQ-R-BORN-QI3-CONTINUUM-COMPLETION` `CONDITIONAL_ON_IMPORT`: [FQ-BORN-QI3-CONTINUUM-COMPLETION](FQ-BORN-QI3-CONTINUUM-COMPLETION.md) (CONDITIONAL)
- `FQ-R-GLEASON-QI3-UNIFORM-RAY-CONTINUITY` `CONDITIONAL_ON_IMPORT`: [FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY](FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY.md) (CONDITIONAL)
