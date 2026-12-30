import Mathlib

noncomputable section

namespace PadicSections
namespace G

private lemma one_le_inv_of_le_one_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ)
    (h : a ≤ 1) (h0 : a ≠ 0) : 1 ≤ a⁻¹ := by
  by_contra hc
  rw [not_le] at hc
  have h1 : a * a⁻¹ < 1 := Right.mul_lt_one_of_le_of_lt h hc
  rw [mul_inv_cancel₀ h0] at h1
  exact lt_irrefl _ h1

theorem exists_lt_one_and_sub_one_lt_one_of_incomparable {K : Type} [Field K] (u u' : ValuationSubring K) (h1 : ¬ u ≤ u')
    (h2 : ¬ u' ≤ u) : ∃ y : K, u.valuation y < 1 ∧ u'.valuation (y - 1) < 1 := by
  obtain ⟨a, hau, hau'⟩ := Set.not_subset.mp h1
  obtain ⟨b, hbu', hbu⟩ := Set.not_subset.mp h2
  have va : u.valuation a ≤ 1 := (ValuationSubring.valuation_le_one_iff u a).2 hau
  have wa : 1 < u'.valuation a := by
    have := mt (ValuationSubring.valuation_le_one_iff u' a).1 hau'
    exact lt_of_not_ge this
  have vb : 1 < u.valuation b := by
    have := mt (ValuationSubring.valuation_le_one_iff u b).1 hbu
    exact lt_of_not_ge this
  have wb : u'.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff u' b).2 hbu'
  have b0 : b ≠ 0 := by
    rintro rfl
    exact hbu (zero_mem u)
  set t := a * b⁻¹ with ht
  have vt : u.valuation t < 1 := by
    rw [ht, map_mul, map_inv₀]
    exact Right.mul_lt_one_of_le_of_lt va (inv_lt_one_of_one_lt₀ vb)
  have wt : 1 < u'.valuation t := by
    rw [ht, map_mul, map_inv₀]
    have wb0 : u'.valuation b ≠ 0 := by simpa using b0
    exact one_lt_mul_of_lt_of_le' wa (one_le_inv_of_le_one_of_ne_zero _ wb wb0)
  have v1 : u.valuation (t + 1) = 1 := by
    have : u.valuation t < u.valuation 1 := by simpa using vt
    rw [Valuation.map_add_eq_of_lt_right _ this, map_one]
  have w1 : u'.valuation (t + 1) = u'.valuation t := by
    have : u'.valuation 1 < u'.valuation t := by simpa using wt
    rw [add_comm, Valuation.map_add_eq_of_lt_right _ this]
  have t1 : t + 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at w1
    rw [← w1] at wt
    exact not_lt_of_ge zero_le wt
  refine ⟨t * (t + 1)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, v1, inv_one, mul_one]
    exact vt
  · have : t * (t + 1)⁻¹ - 1 = -(t + 1)⁻¹ := by
      field_simp
      ring
    rw [this, Valuation.map_neg, map_inv₀, w1]
    exact inv_lt_one_of_one_lt₀ wt

theorem valuation_lt_one_iff_mem_and_zero_or_inv_notMem {K : Type} [Field K] (u : ValuationSubring K) (x : K) :
    u.valuation x < 1 ↔ x ∈ u ∧ (x = 0 ∨ x⁻¹ ∉ u) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff u x, ← ValuationSubring.valuation_le_one_iff u x⁻¹,
      map_inv₀]
    have hv : u.valuation x ≠ 0 := by simpa using hx
    constructor
    · intro h
      refine ⟨h.le, fun h' => ?_⟩
      have := Right.mul_lt_one_of_le_of_lt h' h
      rw [inv_mul_cancel₀ hv] at this
      exact lt_irrefl _ this
    · rintro ⟨h, h'⟩
      rcases lt_or_eq_of_le h with h | h
      · exact h
      · exact absurd (by rw [h, inv_one]) h'

end G
end PadicSections
