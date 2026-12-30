import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.WeightVectors
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

def cubicWeightPoly (K : Type) [Field K] : K[X] := X * (X - 1) * (X - 2)

def IsDiagonalisableModLengthThree (T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)) : Prop :=
  ∃ (m : ℕ) (e : Fin m → W0 R 3 → K) (k : Fin m → K),
    (∀ l, T (e l) - k l • e l ∈ lengthFiltration K R 3) ∧ ∀ v, ∃ t : Fin m → K, v - ∑ l, t l • e l ∈ lengthFiltration K R 3

theorem aeval_X_mul_X_sub_one_apply (x : W0 R 3 → K) : aeval T (X * (X - 1) : K[X]) x = T (T x) - T x := by
  simp [map_mul, map_sub, aeval_X, Module.End.mul_apply, LinearMap.sub_apply]

theorem cubicWeightPoly_mem_length_one (hT : IsAugmentedDerivation T) (x : W0 R 3 → K) : aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 1 := by
  have e : cubicWeightPoly K = X * ((X - 1) * (X - 2)) := by rw [cubicWeightPoly]; ring
  rw [e, aeval_mul_apply_series, aeval_X]
  exact seriesMatrixToLin_J1 hT _

theorem cubicWeightPoly_mem_length_two (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {x : W0 R 3 → K}
    (hx : x ∈ lengthFiltration K R 1) : aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 2 := by
  have e : cubicWeightPoly K = (X - 2) * (X * (X - 1)) := by rw [cubicWeightPoly]; ring
  rw [e, aeval_mul_apply_series, aeval_X_mul_X_sub_one_apply]
  exact aeval_apply_mem_of_invariant_series _ (fun _ h => seriesMatrixToLin_J hT 2 h) (derivation_sq_sub_mem_lengthFiltration_two hT hPP hx) _

theorem cubicWeightPoly_wt (hT : IsAugmentedDerivation T) {v : W0 R 3 → K} {κ : K} (h : T v - κ • v ∈ lengthFiltration K R 3)
    (hκ : (cubicWeightPoly K).eval κ = 0) : aeval T (cubicWeightPoly K) v ∈ lengthFiltration K R 3 := by
  have := aeval_sub_eval_smul_mem_of_invariant _ (fun _ h => seriesMatrixToLin_J hT 3 h) h (cubicWeightPoly K)
  rwa [hκ, zero_smul, sub_zero] at this

theorem sub_derivation_weight_zero_mod_length_two (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {x : W0 R 3 → K}
    (hx : x ∈ lengthFiltration K R 1) : T (x - T x) - (0 : K) • (x - T x) ∈ lengthFiltration K R 2 := by
  have := Submodule.neg_mem _ (derivation_sq_sub_mem_lengthFiltration_two hT hPP hx)
  rw [zero_smul, sub_zero, map_sub]
  rwa [neg_sub] at this

theorem derivation_weight_one_mod_length_two (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {x : W0 R 3 → K}
    (hx : x ∈ lengthFiltration K R 1) : T (T x) - (1 : K) • T x ∈ lengthFiltration K R 2 := by
  rw [one_smul]; exact derivation_sq_sub_mem_lengthFiltration_two hT hPP hx

theorem aeval_cubicWeightPoly_truncMul_mem (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {y z : W0 R 3 → K}
    (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) :
    aeval T (cubicWeightPoly K) (truncMul y z) ∈ lengthFiltration K R 3 := by
  have e : truncMul y z = truncMul (y - T y) (z - T z) + truncMul (y - T y) (T z) + truncMul (T y) (z - T z) +
      truncMul (T y) (T z) := by
    simp only [sub_truncMul, truncMul_sub]; abel
  have hy0 := Submodule.sub_mem _ hy (seriesMatrixToLin_J1 hT y)
  have hz0 := Submodule.sub_mem _ hz (seriesMatrixToLin_J1 hT z)
  rw [e, map_add, map_add, map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact cubicWeightPoly_wt hT (truncMul_weight_add_mem_lengthFiltration hT hy0 hz0 (sub_derivation_weight_zero_mod_length_two hT hPP hy) (sub_derivation_weight_zero_mod_length_two hT hPP hz))
      (by simp [cubicWeightPoly])
  · exact cubicWeightPoly_wt hT (truncMul_weight_add_mem_lengthFiltration hT hy0 (seriesMatrixToLin_J1 hT z) (sub_derivation_weight_zero_mod_length_two hT hPP hy) (derivation_weight_one_mod_length_two hT hPP hz))
      (by simp [cubicWeightPoly])
  · exact cubicWeightPoly_wt hT (truncMul_weight_add_mem_lengthFiltration hT (seriesMatrixToLin_J1 hT y) hz0 (derivation_weight_one_mod_length_two hT hPP hy) (sub_derivation_weight_zero_mod_length_two hT hPP hz))
      (by simp [cubicWeightPoly])
  · exact cubicWeightPoly_wt hT (truncMul_weight_add_mem_lengthFiltration hT (seriesMatrixToLin_J1 hT y) (seriesMatrixToLin_J1 hT z) (derivation_weight_one_mod_length_two hT hPP hy)
      (derivation_weight_one_mod_length_two hT hPP hz)) (by simp [cubicWeightPoly]; norm_num)

theorem cubicWeightPoly_mem_length_three (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) {x : W0 R 3 → K}
    (hx : x ∈ lengthFiltration K R 2) : aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3 := by
  rw [eq_sum_letterSeries_mul_prefixShift (mem_J2.1 hx).1, map_sum]
  exact Submodule.sum_mem _ fun i _ => aeval_cubicWeightPoly_truncMul_mem hT hPP (letterSeries_mem i) (prefixShift_mem hx i)

theorem aeval_cubicWeightPoly_mem_of_diagonalisable (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) (hSS : IsDiagonalisableModLengthThree T)
    (x : W0 R 3 → K) : aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3 := by
  obtain ⟨m, e, k, he, hsp⟩ := hSS
  have hinv : ∀ x ∈ lengthFiltration K R 3, T x ∈ lengthFiltration K R 3 := fun _ h => seriesMatrixToLin_J hT 3 h
  have h1 : ∀ l, aeval T (cubicWeightPoly K) (e l) ∈ lengthFiltration K R 3 := by
    intro l
    by_cases hc : (cubicWeightPoly K).eval (k l) = 0
    · exact cubicWeightPoly_wt hT (he l) hc
    · have h3 := aeval_sub_eval_smul_mem_of_invariant _ hinv (he l) (cubicWeightPoly K * (cubicWeightPoly K * cubicWeightPoly K))
      have h4 : aeval T (cubicWeightPoly K * (cubicWeightPoly K * cubicWeightPoly K)) (e l) ∈ lengthFiltration K R 3 := by
        rw [aeval_mul_apply_series, aeval_mul_apply_series]
        exact cubicWeightPoly_mem_length_three hT hPP (cubicWeightPoly_mem_length_two hT hPP (cubicWeightPoly_mem_length_one hT _))
      have h5 := Submodule.sub_mem _ h4 h3
      rw [sub_sub_cancel] at h5
      have h6 : (cubicWeightPoly K * (cubicWeightPoly K * cubicWeightPoly K)).eval (k l) ≠ 0 := by
        simp only [eval_mul]; exact mul_ne_zero hc (mul_ne_zero hc hc)
      have h7 := Submodule.smul_mem _ ((cubicWeightPoly K * (cubicWeightPoly K * cubicWeightPoly K)).eval (k l))⁻¹ h5
      rw [smul_smul, inv_mul_cancel₀ h6, one_smul] at h7
      exact aeval_apply_mem_of_invariant_series _ hinv h7 _
  obtain ⟨t, ht⟩ := hsp x
  have h2 := aeval_apply_mem_of_invariant_series _ hinv ht (cubicWeightPoly K)
  rw [map_sub, map_sum] at h2
  have h3 : ∑ l, aeval T (cubicWeightPoly K) (t l • e l) ∈ lengthFiltration K R 3 :=
    Submodule.sum_mem _ fun l _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (h1 l)
  have := Submodule.add_mem _ h2 h3
  rwa [sub_add_cancel] at this

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
