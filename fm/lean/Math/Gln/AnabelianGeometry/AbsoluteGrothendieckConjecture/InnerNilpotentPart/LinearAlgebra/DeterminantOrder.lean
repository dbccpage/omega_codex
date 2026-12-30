import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AnalyticStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
open Matrix Module PowerSeries
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

def constOrShiftedRows (N : Matrix (Fin n) (Fin n) (PowerSeries K)) (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) (PowerSeries K) :=
  Matrix.of fun i j => if i ∈ s then C (coeff 0 (N i j)) else PowerSeries.mk fun k => coeff (k + 1) (N i j)

theorem det_eq_sum_X_pow_mul_det_constOrShiftedRows (N : Matrix (Fin n) (Fin n) (PowerSeries K)) :
    N.det = ∑ s : Finset (Fin n), X ^ (n - s.card) * (constOrShiftedRows N s).det := by
  classical
  let A : Fin n → Fin n → PowerSeries K := fun i j => C (coeff 0 (N i j))
  let B : Fin n → Fin n → PowerSeries K := fun i j => X * PowerSeries.mk fun k => coeff (k + 1) (N i j)
  have hN : N = Matrix.of (A + B) := by
    ext1 i j
    simp only [Matrix.of_apply, Pi.add_apply, A, B, coeff_zero_eq_constantCoeff]
    rw [add_comm]
    exact eq_X_mul_shift_add_const _
  have h1 : (Matrix.of (A + B)).det = ∑ s : Finset (Fin n), (Matrix.of (s.piecewise A B)).det :=
    (Matrix.detRowAlternating (n := Fin n) (R := PowerSeries K)).toMultilinearMap.map_add_univ A B
  refine (congrArg Matrix.det hN).trans (h1.trans (Finset.sum_congr rfl fun s _ => ?_))
  have h2 : Matrix.of (s.piecewise A B) =
      Matrix.of fun i j => (if i ∈ s then (1 : PowerSeries K) else X) * constOrShiftedRows N s i j := by
    ext1 i j
    by_cases h : i ∈ s <;> simp [Finset.piecewise, constOrShiftedRows, h, A, B]
  rw [h2, Matrix.det_mul_column, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  have h3 : (Finset.univ.filter fun x => x ∉ s) = sᶜ := by ext x; simp
  rw [h3, Finset.card_compl, Fintype.card_fin]

theorem det_constOrShiftedRows_eq_zero (N : Matrix (Fin n) (Fin n) (PowerSeries K)) (s : Finset (Fin n))
    (h : (cf 0 N).rank < s.card) : (constOrShiftedRows N s).det = 0 := by
  classical
  have hd : ¬ LinearIndependent K (fun i : s => (cf 0 N).row i) := by
    intro hi
    have h1 := finrank_span_eq_card hi
    have h2 := Submodule.finrank_mono (Submodule.span_mono (R := K)
      (show Set.range (fun i : s => (cf 0 N).row i) ⊆ Set.range (cf 0 N).row from by
        rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩))
    rw [h1, ← Matrix.rank_eq_finrank_span_row, Fintype.card_coe] at h2
    omega
  obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hd
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun i => if hi : i ∈ s then C (c ⟨i, hi⟩) else 0, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 i0
    simp only [i0.2, dif_pos, Pi.zero_apply] at h1
    exact hi0 (by simpa using congrArg (constantCoeff (R := K)) h1)
  · funext j
    have h1 := congrArg (C (R := K)) (congrFun hc j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply, map_zero] at h1
    refine Eq.trans ?_ h1
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [dif_neg hi, zero_mul]), ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [constOrShiftedRows, cf, i.2]

theorem coeff_det_eq_zero_of_rank_le (N : Matrix (Fin n) (Fin n) (PowerSeries K)) (g m : ℕ) (h : (cf 0 N).rank ≤ g) (hm : m + g < n) :
    coeff m N.det = 0 := by
  rw [det_eq_sum_X_pow_mul_det_constOrShiftedRows, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : g < s.card
  · rw [det_constOrShiftedRows_eq_zero N s (by omega), mul_zero, map_zero]
  · rw [coeff_X_pow_mul', if_neg (by omega)]

theorem coeff_det_eq_of_coeff_zero_one_eq (N N2 : Matrix (Fin n) (Fin n) (PowerSeries K)) (g m : ℕ) (h : (cf 0 N).rank ≤ g) (hm : m + g = n)
    (h0 : ∀ i j, coeff 0 (N i j) = coeff 0 (N2 i j)) (h1 : ∀ i j, coeff 1 (N i j) = coeff 1 (N2 i j)) :
    coeff m N.det = coeff m N2.det := by
  have hc : cf 0 N2 = cf 0 N := by ext i j; simp only [cf, Matrix.of_apply, h0]
  rw [det_eq_sum_X_pow_mul_det_constOrShiftedRows, det_eq_sum_X_pow_mul_det_constOrShiftedRows N2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : g < s.card
  · rw [det_constOrShiftedRows_eq_zero N s (by omega), det_constOrShiftedRows_eq_zero N2 s (by rw [hc]; omega)]
  · rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h2
    · have h3 : m - (n - s.card) = 0 := by omega
      rw [h3, coeff_zero_eq_constantCoeff, RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      have h4 := h0 i j
      rw [coeff_zero_eq_constantCoeff] at h4
      by_cases hi : i ∈ s <;> simp [constOrShiftedRows, hi, h4, h1 i j]
    · rfl
end
end AbsoluteGrothendieck.InnerNilpotentPart.AlternatingLinearAlgebra
