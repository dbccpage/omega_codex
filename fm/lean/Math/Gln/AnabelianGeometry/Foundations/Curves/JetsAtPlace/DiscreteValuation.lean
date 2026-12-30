import Mathlib

namespace PadicSections
namespace G

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {τ : F}

theorem valuation_uniformizer_pos₂ (hτ0 : τ ≠ 0) : 0 < v τ := by
  rw [zero_lt_iff]; exact (map_ne_zero v).2 hτ0

theorem one_le_valuation_mul_uniformizer (hτ : ∀ a : F, v a < 1 → v a ≤ v τ) {a : F} (ha : 1 < v a) :
    1 ≤ v a * v τ := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 : v a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ha
  have h2 := hτ _ h1
  rw [map_inv₀] at h2
  have hv0 : v a ≠ 0 := (map_ne_zero v).2 ha0
  calc (1 : Γ) = v a * (v a)⁻¹ := (mul_inv_cancel₀ hv0).symm
    _ ≤ v a * v τ := by gcongr

theorem valuation_pow_le_uniformizer_pow (hτ : ∀ a : F, v a < 1 → v a ≤ v τ) {a : F} (ha : v a < 1) (n : ℕ) :
    v a ^ n ≤ v τ ^ n :=
  pow_le_pow_left₀ zero_le (hτ a ha) n

theorem valuation_pBasis_term_eq_zero_of_eq (hτ1 : v τ < 1) (hτ0 : τ ≠ 0) (hτ : ∀ a : F, v a < 1 → v a ≤ v τ)
    (p s s' : ℕ) (hs : s < s') (hs' : s' < s + p) (b b' : F)
    (h : v (b ^ p * τ ^ s) = v (b' ^ p * τ ^ s')) : v (b ^ p * τ ^ s) = 0 := by
  by_cases hb' : b' = 0
  · rw [h, hb']; simp [show p ≠ 0 by omega]
  exfalso
  have hvb' : v b' ≠ 0 := (map_ne_zero v).2 hb'
  have hp0 := valuation_uniformizer_pos₂ v hτ0
  set y := v (b * b'⁻¹) with hy
  obtain ⟨j, rfl⟩ : ∃ j, s' = s + j := ⟨s' - s, by omega⟩
  have hj0 : j ≠ 0 := by omega
  have hjp : j < p := by omega
  have key : y ^ p = v τ ^ j := by
    simp only [map_mul, map_pow, pow_add] at h
    have hs0 : v τ ^ s ≠ 0 := pow_ne_zero _ hp0.ne'
    have : v b ^ p = v b' ^ p * v τ ^ j := by
      apply mul_right_cancel₀ hs0
      rw [h]; ac_rfl
    rw [hy, map_mul, map_inv₀, mul_pow, this, inv_pow]
    rw [mul_comm (v b' ^ p), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hvb'), mul_one]
  rcases lt_or_ge y 1 with hy1 | hy1
  · have h1 := valuation_pow_le_uniformizer_pow v hτ hy1 p
    rw [← hy, key] at h1
    have h2 : v τ ^ p < v τ ^ j := pow_lt_pow_right_of_lt_one₀ hp0 hτ1 hjp
    exact absurd h1 (not_le.2 h2)
  · have h1 : 1 ≤ y ^ p := one_le_pow₀ hy1
    rw [key] at h1
    exact absurd h1 (not_le.2 (pow_lt_one₀ zero_le hτ1 hj0))

end

end G
end PadicSections
