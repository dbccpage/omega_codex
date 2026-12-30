import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem GrdDataExIncA_inv_mem {L : Type} [Field L] (W : ValuationSubring L) (x : L)
    (h : 1 ≤ W.valuation x) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ h

theorem GrdDataExIncA_mono_lt {L : Type} [Field L] (W W' : ValuationSubring L) (hle : W ≤ W')
    (x : L) (h : W'.valuation x < 1) : W.valuation x < 1 := by
  by_contra hc
  push Not at hc
  have hx : x ≠ 0 := by
    rintro rfl; simp at hc
  have h1 : x⁻¹ ∈ W' := hle (GrdDataExIncA_inv_mem W x hc)
  rw [← W'.valuation_le_one_iff, map_inv₀] at h1
  have h0 : 0 < W'.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  have := (inv_le_one₀ h0).1 h1
  exact absurd h (not_lt.2 this)

theorem GrdDataExIncA_const_lt {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hO : W.comap (algebraMap k₁ L) = O)
    (c : k₁) (hc : O.valuation c < 1) : W.valuation (algebraMap k₁ L c) < 1 := by
  by_contra h
  push Not at h
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at h
  have h1 : (algebraMap k₁ L c)⁻¹ ∈ W := GrdDataExIncA_inv_mem W _ h
  rw [← map_inv₀] at h1
  have h2 : c⁻¹ ∈ O := by rw [← hO]; exact h1
  rw [← O.valuation_le_one_iff, map_inv₀] at h2
  have h0 : 0 < O.valuation c := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc0
  exact absurd hc (not_lt.2 ((inv_le_one₀ h0).1 h2))

theorem GrdDataExIncA_const_le {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hO : W.comap (algebraMap k₁ L) = O)
    (c : k₁) (hc : c ∈ O) : W.valuation (algebraMap k₁ L c) ≤ 1 := by
  rw [W.valuation_le_one_iff]
  rw [← hO] at hc
  exact hc

theorem GrdDataExIncA_poly_lt {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hO : W.comap (algebraMap k₁ L) = O)
    (z : L) (hz : W.valuation z ≤ 1) (Q : Polynomial k₁) (hQ : ∀ n, O.valuation (Q.coeff n) < 1) :
    W.valuation (Polynomial.aeval z Q) < 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  calc W.valuation (algebraMap k₁ L (Q.coeff n)) * W.valuation z ^ n
      ≤ W.valuation (algebraMap k₁ L (Q.coeff n)) * 1 := by
        gcongr; exact pow_le_one₀ zero_le hz
    _ < 1 := by rw [mul_one]; exact GrdDataExIncA_const_lt O W hO _ (hQ n)

theorem GrdDataExIncA_poly_le {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hO : W.comap (algebraMap k₁ L) = O)
    (z : L) (hz : W.valuation z ≤ 1) (Q : Polynomial k₁) (hQ : ∀ n, Q.coeff n ∈ O) :
    W.valuation (Polynomial.aeval z Q) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun n _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (GrdDataExIncA_const_le O W hO _ (hQ n)) (pow_le_one₀ zero_le hz)

end G
end PadicSections
