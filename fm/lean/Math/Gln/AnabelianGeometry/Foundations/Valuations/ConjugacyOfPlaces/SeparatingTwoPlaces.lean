import Mathlib

namespace PadicSections
namespace G

variable {A Γ₀ Γ₁ : Type*} [Field A] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁]

theorem exists_separating_two_valuations (M : Subfield A) (v₀ : Valuation A Γ₀) (v₁ : Valuation A Γ₁)
    (h₀ : ∀ x y : A, v₀ x < 1 → y ≠ 0 → ∃ N : ℕ, v₀ x ^ N < v₀ y)
    (h₁ : ∀ x y : A, v₁ x < 1 → y ≠ 0 → ∃ N : ℕ, v₁ x ^ N < v₁ y)
    (t s : A) (htM : t ∈ M) (hsM : s ∈ M) (ht : v₀ t < 1) (ht0 : t ≠ 0)
    (hs : v₁ s < 1) (hs0 : s ≠ 0) (x : A) (hxM : x ∈ M) (hx : ¬ (v₀ x ≤ 1 ↔ v₁ x ≤ 1)) :
    ∃ b ∈ M, 1 < v₀ b ∧ v₁ b < 1 := by
  by_cases hx0 : v₀ x ≤ 1
  · have hx1 : 1 < v₁ x := by
      by_contra h; exact hx ⟨fun _ => le_of_not_gt h, fun _ => hx0⟩
    have hxne : x ≠ 0 := by rintro rfl; simp at hx1
    have hi : v₁ x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
    obtain ⟨N, hN⟩ := h₁ x⁻¹ t hi ht0
    refine ⟨(t * x ^ N)⁻¹, M.inv_mem (M.mul_mem htM (M.pow_mem hxM N)), ?_, ?_⟩
    · rw [map_inv₀, map_mul, map_pow]
      apply one_lt_inv_iff₀.mpr
      refine ⟨?_, ?_⟩
      · exact mul_pos (by rwa [Valuation.pos_iff]) (pow_pos (by rwa [Valuation.pos_iff]) _)
      · calc v₀ t * v₀ x ^ N ≤ v₀ t * 1 := by gcongr; exact pow_le_one₀ zero_le hx0
          _ < 1 := by rw [mul_one]; exact ht
    · rw [map_inv₀, map_mul, map_pow]
      apply inv_lt_one_of_one_lt₀
      rw [map_inv₀, inv_pow] at hN
      have hpos : 0 < v₁ x ^ N := pow_pos (by rwa [Valuation.pos_iff]) _
      calc (1 : Γ₁) = (v₁ x ^ N)⁻¹ * v₁ x ^ N := (inv_mul_cancel₀ hpos.ne').symm
        _ < v₁ t * v₁ x ^ N := by gcongr
  · have hx1 : 1 < v₀ x := lt_of_not_ge hx0
    have hx0' : v₁ x ≤ 1 := by
      by_contra h; exact hx ⟨fun h' => absurd h' hx0, fun h' => absurd h' h⟩
    have hxne : x ≠ 0 := by rintro rfl; simp at hx1
    have hi : v₀ x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
    obtain ⟨N, hN⟩ := h₀ x⁻¹ s hi hs0
    refine ⟨x ^ N * s, M.mul_mem (M.pow_mem hxM N) hsM, ?_, ?_⟩
    · rw [map_mul, map_pow]
      rw [map_inv₀, inv_pow] at hN
      have hpos : 0 < v₀ x ^ N := pow_pos (by rwa [Valuation.pos_iff]) _
      calc (1 : Γ₀) = v₀ x ^ N * (v₀ x ^ N)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
        _ < v₀ x ^ N * v₀ s := by gcongr
    · rw [map_mul, map_pow]
      calc v₁ x ^ N * v₁ s ≤ 1 * v₁ s := by gcongr; exact pow_le_one₀ zero_le hx0'
        _ < 1 := by rw [one_mul]; exact hs

end G
end PadicSections
