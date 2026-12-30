import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.WeightPolynomial
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

def twiceWeightProjectorPoly (K : Type) [Field K] : Fin 3 → K[X] :=
  ![(X - 1) * (X - 2), -2 * X * (X - 2), X * (X - 1)]

theorem twiceWeightProjectorPoly_sum (x : W0 R 3 → K) : ∑ i, aeval T (twiceWeightProjectorPoly K i) x = (2 : K) • x := by
  rw [Fin.sum_univ_three, ← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add]
  have : twiceWeightProjectorPoly K 0 + twiceWeightProjectorPoly K 1 + twiceWeightProjectorPoly K 2 = C 2 := by
    rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]
    simp [twiceWeightProjectorPoly]; ring
  rw [this, aeval_C, Module.algebraMap_end_apply]

theorem twiceWeightProjectorPoly_wt (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3) (i : Fin 3) (x : W0 R 3 → K) :
    T (aeval T (twiceWeightProjectorPoly K i) x) - ((i : ℕ) : K) • aeval T (twiceWeightProjectorPoly K i) x ∈ lengthFiltration K R 3 := by
  have key : ∃ c : K, (X - C ((i : ℕ) : K)) * twiceWeightProjectorPoly K i = C c * cubicWeightPoly K := by
    fin_cases i
    · exact ⟨1, by simp [twiceWeightProjectorPoly, cubicWeightPoly]; ring⟩
    · exact ⟨-2, by simp [twiceWeightProjectorPoly, cubicWeightPoly, show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring⟩
    · exact ⟨1, by simp [twiceWeightProjectorPoly, cubicWeightPoly, show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; ring⟩
  obtain ⟨c, hc⟩ := key
  rw [← aeval_X_sub_C_mul_apply_series, hc, aeval_mul_apply_series, aeval_C, Module.algebraMap_end_apply]
  exact Submodule.smul_mem _ _ (hC x)

theorem twiceWeightProjectorPoly_J (hT : IsAugmentedDerivation T) (i : Fin 3) {k : ℕ} {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R k) :
    aeval T (twiceWeightProjectorPoly K i) x ∈ lengthFiltration K R k :=
  aeval_apply_mem_of_invariant_series _ (fun _ h => seriesMatrixToLin_J hT k h) hx _

theorem twiceWeightProjectorPoly_eig (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3)
    {y z : W0 R 3 → K} (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) (i j : Fin 3) :
    T (truncMul (aeval T (twiceWeightProjectorPoly K i) y) (aeval T (twiceWeightProjectorPoly K j) z)) =
      (((i : ℕ) : K) + ((j : ℕ) : K)) • truncMul (aeval T (twiceWeightProjectorPoly K i) y) (aeval T (twiceWeightProjectorPoly K j) z) :=
  sub_eq_zero.1 (eq_zero_of_mem_lengthFiltration_four (truncMul_weight_add_mem_lengthFiltration hT (twiceWeightProjectorPoly_J hT i hy) (twiceWeightProjectorPoly_J hT j hz)
    (twiceWeightProjectorPoly_wt hC i y) (twiceWeightProjectorPoly_wt hC j z)))

theorem four_smul_truncMul_eq_sum_weightProjector (y z : W0 R 3 → K) : (4 : K) • truncMul y z =
    ∑ i, ∑ j, truncMul (aeval T (twiceWeightProjectorPoly K i) y) (aeval T (twiceWeightProjectorPoly K j) z) := by
  simp only [← truncMul_sum]
  rw [← sum_truncMul, twiceWeightProjectorPoly_sum, twiceWeightProjectorPoly_sum, smul_truncMul, truncMul_smul, smul_smul]
  norm_num

theorem twiceWeightProjectorPoly_poly (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3)
    {y z : W0 R 3 → K} (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) (g : K[X]) :
    (4 : K) • aeval T g (truncMul y z) = ∑ i : Fin 3, ∑ j : Fin 3, g.eval (((i : ℕ) : K) + ((j : ℕ) : K)) •
      truncMul (aeval T (twiceWeightProjectorPoly K i) y) (aeval T (twiceWeightProjectorPoly K j) z) := by
  rw [← map_smul, four_smul_truncMul_eq_sum_weightProjector (T := T), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => aeval_apply_series_of_eigenvector (twiceWeightProjectorPoly_eig hT hC hy hz i j) g

def quarticWeightPoly (K : Type) [Field K] : K[X] := X * (X - 2) * (X - 3) * (X - 4)

theorem aeval_quarticWeightPoly_truncMul_eq_zero (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3)
    {y z : W0 R 3 → K} (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) :
    aeval T (quarticWeightPoly K * (X - 1)) (truncMul y z) = 0 := by
  have h := twiceWeightProjectorPoly_poly hT hC hy hz (quarticWeightPoly K * (X - 1))
  have h0 : ∀ i j : Fin 3, (quarticWeightPoly K * (X - 1)).eval (((i : ℕ) : K) + ((j : ℕ) : K)) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticWeightPoly] <;> norm_num
  simp only [h0, zero_smul, Finset.sum_const_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (by norm_num)

theorem aeval_quarticWeightPoly_eq_zero_of_mem_two (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3)
    {x : W0 R 3 → K} (hx : x ∈ lengthFiltration K R 2) : aeval T (quarticWeightPoly K * (X - 1)) x = 0 := by
  rw [eq_sum_letterSeries_mul_prefixShift (mem_J2.1 hx).1, map_sum]
  exact Finset.sum_eq_zero fun i _ => aeval_quarticWeightPoly_truncMul_eq_zero hT hC (letterSeries_mem i) (prefixShift_mem hx i)

theorem quarticWeightPoly_mul (hT : IsAugmentedDerivation T) (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3)
    {y z : W0 R 3 → K} (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) :
    (4 : K) • aeval T (quarticWeightPoly K) (truncMul y z) =
      (-6 : K) • (truncMul (aeval T (twiceWeightProjectorPoly K 0) y) (aeval T (twiceWeightProjectorPoly K 1) z) +
        truncMul (aeval T (twiceWeightProjectorPoly K 1) y) (aeval T (twiceWeightProjectorPoly K 0) z)) := by
  have h0 : ∀ i j : Fin 3, (quarticWeightPoly K).eval (((i : ℕ) : K) + ((j : ℕ) : K)) =
      if (i : ℕ) + (j : ℕ) = 1 then -6 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [quarticWeightPoly] <;> norm_num
  rw [twiceWeightProjectorPoly_poly hT hC hy hz]
  simp only [h0, Fin.sum_univ_three]
  simp [smul_add]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
