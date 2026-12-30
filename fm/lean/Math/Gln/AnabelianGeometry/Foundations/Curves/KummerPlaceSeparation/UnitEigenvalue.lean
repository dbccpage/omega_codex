import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.ValuationRingsAbove

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂ {L : Type} [Field L] (Q : ValuationSubring L) (x : L) :
    Q.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ Q := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← Q.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀]
    exact (Valuation.pos_iff _).2 hx

theorem place_valuation_algebraMap_const_eq_one {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L)
    {a : K} (ha : a ≠ 0) : Q.1.valuation (algebraMap K L a) = 1 := by
  apply le_antisymm ((Q.1.valuation_le_one_iff _).2 (Q.2.1 a))
  have h1 : Q.1.valuation (algebraMap K L a⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
  rw [map_inv₀, map_inv₀] at h1
  have hp : 0 < Q.1.valuation (algebraMap K L a) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 ha)
  exact (inv_le_one₀ hp).1 h1

theorem false_of_unit_eigenvector_of_place_stable {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L)
    (hQ : Q.deg = 1) (τ : L →+* L) (hτK : ∀ a : K, τ (algebraMap K L a) = algebraMap K L a)
    (hτQ : ∀ x, τ x ∈ Q.1 ↔ x ∈ Q.1) (z : L) (hz : Q.1.valuation z = 1) (c : K) (hc : c ≠ 1)
    (hτz : τ z = algebraMap K L c * z) : False := by
  have hzQ : z ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 hz.le
  obtain ⟨a, ha⟩ := PadicSections.V.TowAbB_deg1 hQ hzQ
  have hτlt : ∀ x, Q.1.valuation x < 1 → Q.1.valuation (τ x) < 1 := by
    intro x hx
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₂] at hx ⊢
    rcases hx with h | h
    · left; simp [h]
    · by_cases h0 : τ x = 0
      · left; exact h0
      right
      rw [← map_inv₀, hτQ]
      exact h
  have h1 := hτlt _ ha
  rw [map_sub, hτK, hτz] at h1
  have h2 : Q.1.valuation (algebraMap K L c * (z - algebraMap K L a)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 (Q.2.1 c))).trans_lt ha
  have h3 : algebraMap K L (a * (1 - c)) =
      algebraMap K L c * (z - algebraMap K L a) - (algebraMap K L c * z - algebraMap K L a) := by
    rw [map_mul, map_sub, map_one]; ring
  have h4 : Q.1.valuation (algebraMap K L (a * (1 - c))) < 1 := by
    rw [h3]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  by_cases ha0 : a = 0
  · subst ha0
    simp only [map_zero, sub_zero] at ha
    rw [hz] at ha
    exact lt_irrefl _ ha
  · have hne : a * (1 - c) ≠ 0 := mul_ne_zero ha0 (sub_ne_zero.2 (Ne.symm hc))
    rw [place_valuation_algebraMap_const_eq_one Q hne] at h4
    exact lt_irrefl _ h4

end G
end PadicSections
