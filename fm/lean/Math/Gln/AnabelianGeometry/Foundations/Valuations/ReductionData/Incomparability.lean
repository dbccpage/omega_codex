import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.PrimitiveRelation
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.PolynomialScaling

noncomputable section

namespace PadicSections
namespace G

open Finset Polynomial

private theorem valuation_eq_one_of_gauss {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (V : ValuationSubring L) (hV : GrdGauss O z V) :
    V.valuation z = 1 := by
  have h := hV.2 X (fun i => by
      rcases eq_or_ne i 1 with rfl | h
      · simp
      · simp [coeff_X_of_ne_one h]) ⟨1, by simp⟩
  simpa using h

theorem GrdDataExInc_holds : GaussExtensionsIncomparable := by
  intro k₁ L _ _ _ p O z hset W W' hW hW' hle
  classical
  refine le_antisymm hle ?_
  intro x hx'
  by_contra hx
  have hxv : 1 < W.valuation x := by
    rw [← W.valuation_le_one_iff] at hx
    exact lt_of_not_ge hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxv
  have hy : W.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hxv
  have hy' : W'.valuation x⁻¹ = 1 := by
    have h1 : W'.valuation x ≤ 1 := (W'.valuation_le_one_iff x).2 hx'
    have h2 : W'.valuation x = 1 := by
      rcases lt_or_eq_of_le h1 with h | h
      · exact absurd (GrdDataExIncA_mono_lt W W' hle x h) (not_lt.2 hxv.le)
      · exact h
    rw [map_inv₀, h2, inv_one]
  obtain ⟨N, P, hsum, hne⟩ := GrdDataExIncC_alg z hset.2.2.2.2.2.2 x⁻¹
  obtain ⟨c, hcO, i1, hi1, n1, hn1⟩ := GrdDataExIncC_scale O N P hne
  let a : ℕ → L := fun i => if i ≤ N then aeval z (C c * P i) else 0
  apply GrdDataExIncB_core W W' hle x⁻¹ hy hy' N a
  · calc ∑ i ∈ range (N + 1), a i * x⁻¹ ^ i
        = ∑ i ∈ range (N + 1), algebraMap k₁ L c * (aeval z (P i) * x⁻¹ ^ i) := by
          refine sum_congr rfl fun i hi => ?_
          have : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
          simp only [a, if_pos this, map_mul, aeval_C]
          ring
      _ = 0 := by rw [← mul_sum, hsum, mul_zero]
  · intro i
    simp only [a]
    split_ifs with h
    · exact GrdDataExIncA_poly_le O W hW.1 z (le_of_eq (valuation_eq_one_of_gauss O z W hW)) _ (hcO i h)
    · simp
  · intro i
    simp only [a]
    split_ifs with h
    · by_cases hu : ∃ n, O.valuation ((C c * P i).coeff n) = 1
      · left; exact hW.2 _ (hcO i h) hu
      · right
        push Not at hu
        refine GrdDataExIncA_poly_lt O W' hW'.1 z (le_of_eq (valuation_eq_one_of_gauss O z W' hW')) _ ?_
        intro n
        exact lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hcO i h n)) (hu n)
    · right; simp
  · exact ⟨i1, hi1, by simp only [a, if_pos hi1]; exact hW.2 _ (hcO i1 hi1) ⟨n1, hn1⟩⟩

end G
end PadicSections
