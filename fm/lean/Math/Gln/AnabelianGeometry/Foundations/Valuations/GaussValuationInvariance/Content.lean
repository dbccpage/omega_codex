import Mathlib

namespace PadicSections
namespace G

theorem exists_ne_zero_forall_div_mem {A : Type} [Field A] (O : ValuationSubring A) {n : ℕ} (c : Fin n → A)
    (h : ∃ i, c i ≠ 0) : ∃ j, c j ≠ 0 ∧ ∀ i, c i / c j ∈ O := by
  obtain ⟨i0, hi0⟩ := h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (c i))
    ⟨i0, Finset.mem_univ _⟩
  have hj0 : c j ≠ 0 := by
    intro h0
    have := hj i0 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  refine ⟨j, hj0, fun i => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'

theorem mul_unit_div_mul_unit_mem_iff {A F : Type} [Field A] [Field F] [Algebra A F] (O : ValuationSubring A)
    (V : ValuationSubring F) (hint : ∀ a : A, algebraMap A F a ∈ V ↔ a ∈ O)
    (a a' : A) (u u' : F) (hu : u ∈ V) (hu' : u' ∈ V) (hui : u⁻¹ ∈ V) (hui' : u'⁻¹ ∈ V)
    (hu0 : u ≠ 0) (hu0' : u' ≠ 0) (ha' : a' ≠ 0) :
    (algebraMap A F a * u) / (algebraMap A F a' * u') ∈ V ↔ a / a' ∈ O := by
  have ha'' : algebraMap A F a' ≠ 0 := (map_ne_zero _).2 ha'
  have e : (algebraMap A F a * u) / (algebraMap A F a' * u') =
      algebraMap A F (a / a') * (u * u'⁻¹) := by
    rw [map_div₀]; field_simp
  rw [e, ← hint]
  have hw : u * u'⁻¹ ∈ V := mul_mem hu hui'
  have hw' : (u * u'⁻¹)⁻¹ ∈ V := by rw [mul_inv, inv_inv]; exact mul_mem hui hu'
  have hw0 : u * u'⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hu0')
  constructor
  · intro h
    have := mul_mem h hw'
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  · intro h; exact mul_mem h hw

theorem valuation_lt_one_iff_inv_not_mem₆ {M : Type} [Field M] (B : ValuationSubring M) (x : M) (hx : x ≠ 0) :
    B.valuation x < 1 ↔ x⁻¹ ∉ B := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le]
  have hp : 0 < B.valuation x := (Valuation.pos_iff _).2 hx
  exact (one_lt_inv₀ hp).symm

end G
end PadicSections
