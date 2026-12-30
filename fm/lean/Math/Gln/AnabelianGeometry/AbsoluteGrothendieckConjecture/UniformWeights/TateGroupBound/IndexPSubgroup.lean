import Mathlib

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical

variable (p : ℕ) [Fact p.Prime]
variable {G : Type} [Group G]

def isCharacterWithKernel₂ (U : Subgroup G) (x : G) (χ : G → ZMod p) : Prop :=
  (∀ y z, χ (y * z) = χ y + χ z) ∧ (∀ y, y ∈ U ↔ χ y = 0) ∧ χ x ≠ 0

variable {p}
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}

theorem character_map_one₂ (h : isCharacterWithKernel₂ p U x χ) : χ 1 = 0 := by
  have := h.1 1 1; simp at this; exact this

theorem indexCharacter_inv (h : isCharacterWithKernel₂ p U x χ) (y : G) : χ y⁻¹ = -χ y := by
  have := h.1 y y⁻¹; rw [mul_inv_cancel, character_map_one₂ h] at this; linear_combination -this

theorem character_map_pow (h : isCharacterWithKernel₂ p U x χ) (y : G) (n : ℕ) : χ (y ^ n) = n * χ y := by
  induction n with
  | zero => simp [character_map_one₂ h]
  | succ n ih => rw [pow_succ, h.1, ih]; push_cast; ring

theorem conj_mem_of_isCharacterWithKernel (h : isCharacterWithKernel₂ p U x χ) (g : G) {y : G} (hy : y ∈ U) : g * y * g⁻¹ ∈ U := by
  rw [h.2.1] at *; rw [h.1, h.1, indexCharacter_inv h, hy]; ring

theorem pow_prime_mem_of_indexCharacter (h : isCharacterWithKernel₂ p U x χ) : x ^ p ∈ U := by
  rw [h.2.1, character_map_pow h]; simp

theorem not_mem_of_isCharacterWithKernel (h : isCharacterWithKernel₂ p U x χ) : x ∉ U := by
  rw [h.2.1]; exact h.2.2

theorem existsUnique_add_mul_eq_zero_zmod (c a : ZMod p) (ha : a ≠ 0) : ∃ j, j < p ∧ c + j * a = 0 ∧ ∀ j', j' < p → c + j' * a = 0 → j' = j := by
  refine ⟨((-c) * a⁻¹).val, ZMod.val_lt _, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]; field_simp; ring
  · intro j' hj' e
    have e2 : (j' : ZMod p) = (-c) * a⁻¹ := by
      field_simp; linear_combination e
    rw [← e2, ZMod.val_natCast, Nat.mod_eq_of_lt hj']

theorem existsUnique_mul_pow_mem (h : isCharacterWithKernel₂ p U x χ) (y : G) : ∃ j, j < p ∧ y * x ^ j ∈ U ∧ ∀ j', j' < p → y * x ^ j' ∈ U → j' = j := by
  obtain ⟨j, hj, e, u⟩ := existsUnique_add_mul_eq_zero_zmod (χ y) (χ x) h.2.2
  refine ⟨j, hj, ?_, fun j' hj' m => u j' hj' ?_⟩
  · rw [h.2.1, h.1, character_map_pow h]; exact e
  · rw [h.2.1, h.1, character_map_pow h] at m; exact m

theorem sum_ite_mul_pow_mem {M : Type*} [AddCommMonoid M] (h : isCharacterWithKernel₂ p U x χ) (y : G) (v : M) :
    ∑ j ∈ Finset.range p, (if y * x ^ j ∈ U then v else 0) = v := by
  obtain ⟨j, hj, m, u⟩ := existsUnique_mul_pow_mem h y
  rw [Finset.sum_eq_single j]
  · simp [m]
  · intro b hb hne; rw [if_neg]; intro hm; exact hne (u b (Finset.mem_range.1 hb) hm)
  · intro hn; exact absurd (Finset.mem_range.2 hj) hn

theorem existsUnique_inv_pow_mul_mem (h : isCharacterWithKernel₂ p U x χ) (y : G) : ∃ j, j < p ∧ (x ^ j)⁻¹ * y ∈ U ∧ ∀ j', j' < p → (x ^ j')⁻¹ * y ∈ U → j' = j := by
  obtain ⟨j, hj, e, u⟩ := existsUnique_add_mul_eq_zero_zmod (-χ y) (χ x) h.2.2
  have key : ∀ j : ℕ, (x ^ j)⁻¹ * y ∈ U ↔ -χ y + j * χ x = 0 := by
    intro j; rw [h.2.1, h.1, indexCharacter_inv h, character_map_pow h]; constructor <;> intro e <;> linear_combination -e
  refine ⟨j, hj, (key j).2 e, fun j' hj' m => u j' hj' ((key j').1 m)⟩

end AbsoluteGrothendieck.UniformWeights.TateGroupBound
