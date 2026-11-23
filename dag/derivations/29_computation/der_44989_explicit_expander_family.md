---
id: "DER-44989"
code: "COMP-EXPLICIT-EXPANDER-FAMILY"
title: "explicit_expander_family"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44984"
  - "DER-44988"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.ExplicitExpanderFamily"
lean_theorems:
  - "finSum_bijection"
  - "finSum_const"
  - "finSum_sub"
  - "finSum_nonneg"
  - "finSum_le_finSum"
  - "finSum_eq_zero_of_nonneg"
  - "finSum_prod_pair"
  - "finSum_pair_bijection"
  - "normSq_nonneg"
  - "inner_comm"
  - "inner_add_left"
  - "inner_add_right"
  - "inner_sub_left"
  - "inner_mul_left"
  - "inner_mul_right"
  - "normSq_scale"
  - "normSq_add"
  - "normSq_sub"
  - "cauchy_schwarz"
  - "sq_finSum_le"
  - "weighted_sum_normSq_le"
  - "rot_double_sum_inv"
  - "adjOp_sum"
  - "adjOp_symm"
  - "adjOp_contraction"
  - "spectralBound_mono"
  - "edgesOfRot_length"
  - "edgesOfRot_degree_le"
  - "cheeger_cutSize_ge"
  - "adjOp_rotCube"
  - "spectralBound_cube"
  - "spectralBound_zigzag"
  - "FinField.zero_add"
  - "FinField.neg_add"
  - "FinField.add_cancel_left"
  - "FinField.neg_neg"
  - "FinField.sub_sub_self"
  - "FinField.sub_eq_zero_iff"
  - "FinField.mul_zero"
  - "FinField.mul_neg"
  - "FinField.mul_sub"
  - "FinField.sub_mul"
  - "FinField.sub_add_cancel"
  - "FinField.add_sub_cancel"
  - "FinField.sub_sub_cancel"
  - "affineFieldGraph_spectralBound"
  - "adjOp_rotSq"
  - "spectralBound_sq"
  - "spectralBound_rotCastV"
  - "baseH2_spectral"
  - "baseH1_spectral"
  - "baseB_spectral"
  - "baseH4_spectral"
  - "expanderN_pos"
  - "expanderN_ge_base"
  - "expanderG_spectralBound"
  - "expanderG_bounded_degree"
  - "expanderG_bisection_linear"
  - "expanderG_balanced16_linear"
  - "infinite_bounded_degree_expander_reversal_barrier"
  - "expander_contraction_lower_bound"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44989: Explicit Infinite Constant-Degree Zig-Zag Expander Family Lifting Reversal and `ContractionDeriv` Barriers to `Ω(N_t)` and `2^Ω(N_t)`

- **Statement** Mechanizes an explicit infinite family of constant-degree spectral expanders `expanderG t` 100% over exact `Int` arithmetic (zero floats, zero Mathlib, zero `Classical.choice`) and instantiates both the reversal defect barrier (`DER-44984`) and the read-once `ContractionDeriv` lower bound (`DER-44988`): (1) **Exact integer spectral graph toolkit:** defines symmetric rotation-map graphs `RotGraph N D`, exact integer inner products, Cauchy–Schwarz (`cauchy_schwarz`, `sq_finSum_le`, `weighted_sum_normSq_le`), symmetric adjacency contraction (`adjOp_symm`, `adjOp_contraction`), integer spectral expansion `SpectralBound G p q`, Cheeger edge expansion (`cheeger_cutSize_ge`), graph squaring and cubing (`spectralBound_sq`, `spectralBound_cube`), and the Reingold–Vadhan–Wigderson zig-zag product spectral bound (`spectralBound_zigzag`); (2) **Finite-field affine plane base expanders (`H(𝔽_Q)`):** defines core-only finite fields `FinField Q` and checks `SpectralBound (affineFieldGraph F) p q` whenever `q² ≤ p² · Q` (`affineFieldGraph_spectralBound`), concretely instantiated on `𝔽_37` (`field37`, `baseH2_spectral`: `λ ≤ 1/6`) and `𝔽_37[√2] = 𝔽_1369` (`field1369`, `baseH1_spectral`: `λ ≤ 1/36`); (3) **Fixed-degree infinite family `expanderG t`:** constructs `baseB = baseH1 ⓩ baseH2` (`|V| = 37⁶`, `deg = 37²`, `λ ≤ 6/25`, `baseB_spectral`) and `baseH4 = rotCastV _ (baseB ⓩ baseH2)` (`|V| = 37⁸ = expanderD²`, `deg = 37²`, `λ ≤ 101/300`, `baseH4_spectral`), then iterates `expanderG 0 = rotSq baseB`, `expanderG (t + 1) = rotZigZag (rotSq (expanderG t)) baseH4` with fixed uniform degree `expanderD = 37⁴ = 1,874,161` (every vertex incident to `≤ 3,748,322` edges independent of `t`, `expanderG_bounded_degree`), unbounded vertex count `N_t = 37^{6 + 8t}`, and uniform `SpectralBound (expanderG t) 3 5` for EVERY `t : Nat` (`expanderG_spectralBound`); and (4) **Asymptotic linear and exponential lower-bound instantiations:** derives bisection cut `≥ 370,000 * N_t` (`expanderG_bisection_linear`) and `[N_t/16, 15 N_t/16]` cut `≥ 87,850 * N_t` (`expanderG_balanced16_linear`), lifting `DER-44984`'s Petersen reversal witness (`≥ 5`) to `≥ 370,000 * N_t` simultaneous violated reports on every single-port reversal path (`infinite_bounded_degree_expander_reversal_barrier`) and instantiating `DER-44988`'s read-once `ContractionDeriv` lower bound to `peakArity ≥ N_t / 43` and `totalEntries ≥ 2 ^ (N_t / 43)` (`expander_contraction_lower_bound`), contrasting with `chain_countDeriv_bounded_arity` (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Lifts `graph_expander_reversal_barrier` (`DER-44984`) from the finite 10-vertex Petersen witness to an explicit infinite constant-degree family (`Ω(N_t)`) and instantiates `contraction_lower_bound_of_balanced_boundary` and `graphAssembly_balanced_boundary_from_cut` (`DER-44988`) to `2^Ω(N_t)` read-once contraction entries. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `expanderG t` provides an explicit infinite bounded-degree family where every single-port reversal walk suffers `≥ 370,000 * N_t` simultaneous defects and every complete read-once `ContractionDeriv` requires `≥ 2 ^ (N_t / 43)` table entries, contrasting with `chainAssembly (t + 1)` (`peak defect ≤ 2`, `peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`). obstructs: The constant degree `expanderD = 1,874,161` is chosen for clean integer zig-zag closure rather than degree optimality, and the barriers charge single-occurrence-flip reconfiguration defect and read-once `ContractionDeriv` table entries rather than arbitrary deterministic Turing-machine time; `OWE-51` remains open.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/ExplicitExpanderFamily.lean) · [Lean receipt](evidence/lean_receipts/computation_explicit_expander_family_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/ExplicitExpanderFamily.lean` (61 public theorems, 16 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Exact integer inner products, Cauchy–Schwarz, and Cheeger expansion (`finSum_*`, `normSq_*`, `inner_*`, `cauchy_schwarz`, `sq_finSum_le`, `weighted_sum_normSq_le`, `rot_double_sum_inv`, `adjOp_sum`, `adjOp_symm`, `adjOp_contraction`, `spectralBound_mono`, `edgesOfRot_length`, `edgesOfRot_degree_le`, `cheeger_cutSize_ge`):** Mechanizes discrete spectral graph theory over `Int` with zero floating-point rounding or Mathlib imports, establishing the integer Cheeger inequality `2 * (q - p) * D * k * (N - k) ≤ q * N * cutSize`.
2. **Squaring, cubing, and zig-zag spectral amplification (`adjOp_rotCube`, `spectralBound_cube`, `spectralBound_zigzag`, `adjOp_rotSq`, `spectralBound_sq`, `spectralBound_rotCastV`):** Verifies orthogonal decomposition into cloud-constant (`fPar`) and cloud-zero-sum (`fPerp`) parts over `Int`, establishing the explicit rational zig-zag bound `q'² (p₁² q₂² + 2 q₁² p₂²) ≤ p'² q₁² q₂²`.
3. **Finite-field affine plane base expanders (`FinField.*`, `affineFieldGraph_spectralBound`, `baseH2_spectral`, `baseH1_spectral`, `baseB_spectral`, `baseH4_spectral`):** Constructs `𝔽_37` and its quadratic extension `𝔽_37[√2] = 𝔽_1369` (`2` is a quadratic non-residue mod `37`), establishing `λ(H(𝔽_Q)) ≤ 1/√Q` via exact second-moment cancellation on parallel and intersecting affine lines.
4. **Infinite constant-degree family and barrier lifts (`expanderN_pos`, `expanderN_ge_base`, `expanderG_spectralBound`, `expanderG_bounded_degree`, `expanderG_bisection_linear`, `expanderG_balanced16_linear`, `infinite_bounded_degree_expander_reversal_barrier`, `expander_contraction_lower_bound`):** Iterates `rotSq` and `rotZigZag` with `baseH4` to preserve fixed degree `expanderD = 37⁴ = 1,874,161` and uniform `SpectralBound (expanderG t) 3 5` across all `t : Nat`, yielding linear reversal defect `≥ 370,000 * N_t` and exponential read-once contraction size `≥ 2 ^ (N_t / 43)`.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.ExplicitExpanderFamily` PASS (`12s`); receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_explicit_expander_family_verification.json` (61 theorems, 16 with 0 axioms, `[propext, Quot.sound]`).
- **Open:** Lower-degree Ramanujan / Cayley expander mechanizations (e.g., `d = 3` or `d = 6`) and non-read-once `CountDeriv` scalar refutation lower bounds remain open technical targets; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
