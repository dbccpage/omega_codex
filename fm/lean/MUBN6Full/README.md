# `MUBN6Full`: Isolated Mathlib Lean 4 Reflection Kernel for MUB(6)

`fm/lean/MUBN6Full/` is an isolated Lake package on `leanprover/lean4:v4.34.1` pinning `mathlib4` @ `d13f23b723b8a846827a245b89c10fc7d3f11612` (`autoImplicit = false`), kept disjoint from the repository root `lakefile.toml` (`v4.33.0`, core-only), `fm/lean/MUB/`, and `fm/lean/math/`.

## Building and Checking Axioms

Run `lake build` from inside `fm/lean/MUBN6Full/` so `elan` selects `fm/lean/MUBN6Full/lean-toolchain` (`v4.34.1`) instead of the repository root toolchain (`v4.33.0`):

```bash
cd fm/lean/MUBN6Full && lean --version && lake build
```

On Windows PowerShell:

```powershell
Push-Location fm/lean/MUBN6Full; lean --version; lake build; Pop-Location
```

## Module Inventory and Proved Statements

1. [`MUBN6Full/Model.lean`](MUBN6Full/Model.lean):
   - Defines `IsMUBFamily`, `Attainable`, `MatrixMUBFamily`, and `IsRawHadamard`.
   - `attainable_iff`: links `Attainable n` to `MatrixMUBFamily`.
   - `attainable_three : Attainable 3`: constructs three mutually unbiased bases in $\mathbb{C}^6$ via the tensor product of qubit (`2×2`) and qutrit (`3×3`) MUB triples.
   - `dephased_flat_of_unbiased_std`, `overlap_unnorm_of_dephased`, and `overlap_col_unnorm_of_dephased`: reduce any normalized vector unbiased to the standard basis to a phase vector $\varphi \in [0, 1]^5$ with unnormalized overlap $|\langle h_c, v\rangle|^2 \neq 6$.
2. [`MUBN6Full/IntervalSoundness.lean`](MUBN6Full/IntervalSoundness.lean):
   - Formalizes `RatInterval`, `ComplexRatBox`, integer-scaled `Span`, and `Rect`.
   - `cos_taylor_bound`, `sin_taylor_bound`, and `exp2PiIBox_mem`: certified rational Taylor polynomial enclosures for $\exp(2\pi i \theta)$ via Mathlib's `Complex.exp_bound'`.
   - `strict_overlap_exclusion_unnorm` and `strict_overlap_exclusion_norm`: strict interval exclusion of $|\langle h_c, v\rangle|^2 = 1/6$.
   - `Span.times_has`, `Span.square_has`, `Rect.times_has`, and `Rect.normSq_has`: soundness of fixed-scale integer arithmetic for pure-kernel `decide +kernel` checks.
3. [`MUBN6Full/CoverTreeSoundness.lean`](MUBN6Full/CoverTreeSoundness.lean):
   - `coverTree_sound`: zero-gap topological gluing for inductive binary-split `CoverTree k LeafData` over `RatBox k`.
   - `triangleExterior_sound`: refutes fundamental triangle membership `omegaFT a b` (`a ≤ 0 ∧ 0 ≤ a + b ∧ b - a ≤ 1/6`) on strict exterior boxes.
   - `fourierDita_perturbation_inCollarBox`: encloses any entrywise $L^\infty$ perturbation $|\Delta \operatorname{Re}|, |\Delta \operatorname{Im}| \le \varepsilon$ around $F^T(2\pi a, 2\pi b)$ inside `fourierDitaCollarBox`.
   - `certifiedRay_sound` and `quartetExclusion_sound`: soundness of the 5D `CircleArc` / `RayPlan` ray cover and 12-label bipartite 6-clique exclusion check (`checkBipartite6Clique`) for `¬ HasFourMUBExtension H`.
4. [`MUBN6Full/ReflectedSlices.lean`](MUBN6Full/ReflectedSlices.lean):
   - Reflects rational bounds from `certs/dita_torus_lean_slice.json` using pure kernel reduction (`decide +kernel`, zero `native_decide`, zero `sorryAx`).
   - `sliceTree_ok` and `sliceTree_exterior_discharged`: discharges the right `TriangleExterior` leaf (`margin = 1/384`) of the 2-leaf cover tree over `[-7/128, -5/96] × [11/96, 23/192]`.
   - `sliceHconj_ok` and `sliceHconj_correct`: certifies all 36 integer-scaled (`S = 1048576`) conjugate collar boxes for the active leaf `[-7/128, -5/96] × [11/96, 15/128]` with `eps = 3/2000`.
   - `cornerBoxExcluded_ok` and `slice_collar_excludes_corner_box`: excludes `|⟨col(scale H, 1), w⟩|^2 = 1/6` for every `H` in the reflected `±3/2000` collar and every standard-flat vector with phases $\varphi \in [0, 1/64]^5$.
   - `slice_collar_no_four_mub_of_ray_cover`: general bridge composing `sliceHconj_correct`, `sliceTree_exterior_discharged`, and `quartetExclusion_sound`.
   - Negative kernel `decide +kernel` controls: `neg_ctrl_false_triangle_exterior`, `neg_ctrl_out_of_bounds_split`, and `neg_ctrl_non_missing_overlap`.

## `#print axioms` Census

Every public theorem across `Smoke.lean`, `Model.lean`, `IntervalSoundness.lean`, `CoverTreeSoundness.lean`, and `ReflectedSlices.lean` was checked by `lake build` (`2542 jobs`, exit `0`) and depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or `[propext]` for `neg_ctrl_non_missing_overlap`), with zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms:

- `MUBN6Full.Smoke.complex_unit_normSq`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.attainable_three`, `attainable_iff`, `rawMU_iff_pairMU`, `exists_phase_Icc_of_normSq_eq_one`, `dephased_flat_of_unbiased_std`, `overlap_unnorm_of_dephased`, `overlap_col_unnorm_of_dephased`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.RatInterval.mem_mul`, `RatInterval.mem_sq`, `ComplexRatBox.mem_dot`, `strict_overlap_exclusion_unnorm`, `strict_overlap_exclusion_norm`, `piRat_mem`, `cos_taylor_bound`, `sin_taylor_bound`, `exp2PiIBox_mem`, `Span.times_has`, `Span.square_has`, `Rect.times_has`, `Rect.normSq_has`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.coverTree_sound`, `triangleExterior_sound`, `fourierDita_perturbation_inCollarBox`, `hasFourMUBExtension_of_matrixFamily`, `certifiedRay_sound`, `quartetExclusion_sound`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.sliceTree_ok`, `sliceTree_exterior_discharged`, `sliceHconj_ok`, `sliceHconj_correct`, `cornerBoxExcluded_ok`, `slice_collar_excludes_corner_box`, `slice_collar_no_four_mub_of_ray_cover`, `neg_ctrl_false_triangle_exterior`, `neg_ctrl_out_of_bounds_split`: `[propext, Classical.choice, Quot.sound]`
- `MUBN6Full.neg_ctrl_non_missing_overlap`: `[propext]`

## Scope Boundary and Residual Frontier

- **Lean-kernel checked (`MUBN6Full`)**: `Attainable 3` ($N(6) \ge 3$), exact interval/Taylor/cover-tree/quartet-exclusion soundness theorems, the 2-leaf `sliceTree` discharge, the 36-entry `sliceHconj` collar (`eps = 3/2000`), and corner-box `[0, 1/64]^5` overlap exclusion.
- **Zero-float Rust checked (`code/rust/math/mub_n6_cover`)**: `certs/dita_torus_global_cover.json` (`809` leaves across $\Omega_{\mathrm{FT}} \subset [-1/12, 0] \times [0, 1/6]$, `eps_cert = 3/2000`, `eps_target_box = 1/1000`, `min_margin = 15/549755813888`) and `certs/dita_torus_lean_slice.json` (`2` leaves, `51` ray-cover labels, `6,181,527` 5D ray leaves) are verified by the standalone zero-float 256-bit Rust engine, not yet replayed inside Lean's kernel due to kernel reduction cost across 5D `CircleArc` and 51-label bitmask checks.
- **Not yet discharged**: Global $N(6) = 3$ remains open in this package; full kernel reflection of the `[0, 1]^5` ray tree and 51-label bipartite 6-clique check for `sliceABox × sliceBBox`, symmetry-transport `Terms` (`holds_on`) in Lean from $\Omega_{\mathrm{FT}}$ to $\mathbb{T}^2$, and Slices 2–3 (Tao $T_6$ isolation, $F_6$ phase ball, and 4D strict-seed cover) remain future work.
