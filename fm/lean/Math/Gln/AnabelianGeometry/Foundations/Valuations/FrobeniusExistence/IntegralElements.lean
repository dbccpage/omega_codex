import Mathlib

namespace PadicSections
namespace G
open Polynomial

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] (A : ValuationSubring K) [Algebra A E]
  [IsScalarTower A K E]

theorem mem_valuationSubring_of_isIntegral_comap (w : ValuationSubring E) (hw : w.comap (algebraMap K E) = A) {b : E}
    (hb : IsIntegral A b) : b ∈ w := by
  have hmem : ∀ a : A, algebraMap A E a ∈ w := by
    intro a
    rw [IsScalarTower.algebraMap_apply A K E]
    have : (a : K) ∈ w.comap (algebraMap K E) := by rw [hw]; exact a.2
    exact this
  let ψ : A →+* w := (algebraMap A E).codRestrict w hmem
  have hcomp : (algebraMap w E).comp ψ = algebraMap A E := by ext; rfl
  obtain ⟨f, hfm, hf⟩ := hb
  have hI : IsIntegral w b := ⟨f.map ψ, hfm.map ψ, by rw [eval₂_map, hcomp]; exact hf⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := E)).1 hI
  rw [← hy]; exact y.2

omit [Algebra A E] [IsScalarTower A K E] in
theorem valuation_algebraMap_lt_one_iff_of_comap_eq (w : ValuationSubring E) (hw : w.comap (algebraMap K E) = A) (k : K) :
    w.valuation (algebraMap K E k) < 1 ↔ A.valuation k < 1 := by
  constructor
  · intro h
    have hk : k ∈ A := by
      rw [← hw]; exact (w.valuation_le_one_iff _).1 h.le
    by_contra hc
    have h1 : A.valuation k = 1 := le_antisymm ((A.valuation_le_one_iff k).2 hk) (not_lt.1 hc)
    have hk0 : k ≠ 0 := by rintro rfl; simp at h1
    have h2 : k⁻¹ ∈ A := by
      rw [← A.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have h3 : algebraMap K E k⁻¹ ∈ w := by rw [← hw] at h2; exact h2
    rw [← w.valuation_le_one_iff, map_inv₀, map_inv₀] at h3
    have h4 : w.valuation (algebraMap K E k) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (_root_.map_ne_zero _).2 hk0
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h4, h⟩))
  · intro hk
    by_cases hk0 : k = 0
    · simp [hk0]
    have h1 : k⁻¹ ∉ A := by
      rw [← A.valuation_le_one_iff, map_inv₀, not_le]
      exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hk0, hk⟩
    have h2 : algebraMap K E k⁻¹ ∉ w := by
      intro h; apply h1; rw [← hw]; exact h
    rw [← w.valuation_le_one_iff, not_le, map_inv₀, map_inv₀] at h2
    exact (one_lt_inv_iff₀.1 h2).2

end

end G
end PadicSections
