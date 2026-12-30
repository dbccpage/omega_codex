import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a4e

theorem params (CG c₀ c₁ Rr : ℝ) (hC : 0 ≤ CG) (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁) :
    ∃ s₀ : ℝ, 6 ≤ s₀ ∧ ∀ s ≥ s₀, ∀ m : ℕ, m < 4 →
      let X := s ^ (10 + 2 * m)
      1 / s ^ 20 + 2 * (1 / (X * s ^ 2)) < (3 / s) * (1 / (X * s)) ∧ 2 * (1 / (X * s ^ 2)) < 1 / X ∧
      3 / s ≤ 1 / 2 ∧ 1 / (X * s) ≤ 1 / 5 ∧ 1 / s ^ 20 < 2 / (Rr ^ 2 + 1) ∧
      ∀ B : ℝ, 0 ≤ B → B ≤ c₀ + c₁ * s ^ 10 →
        12 * (3 / s) + 9 * ((1 / (X * s)) ^ 2 / (1 / X) ^ 2) + 9 * (CG * (1 / (X * s)) * B / (1 / 5)) < 1 := by
  refine ⟨max 6 (max (45 * (1 + CG * (c₀ + c₁)) + 1) (Rr ^ 2 + 1)), le_max_left _ _, ?_⟩
  intro s hs m hm X
  have h6 : 6 ≤ s := le_trans (le_max_left _ _) hs
  have norms_le_uniformBound : 45 * (1 + CG * (c₀ + c₁)) + 1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hRr : Rr ^ 2 + 1 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hX : 0 < X := by positivity
  have hX1 : 1 ≤ X := one_le_pow₀ hs1
  have hX18 : X * s ^ 2 ≤ s ^ 18 := by
    have : X * s ^ 2 = s ^ (12 + 2 * m) := by simp only [X]; rw [← pow_add]; ring_nf
    rw [this]
    exact pow_le_pow_right₀ hs1 (by omega)
  have hs20 : s ^ 18 * s ^ 2 = s ^ 20 := by rw [← pow_add]
  have hsq : 36 ≤ s ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : 1 / s ^ 20 < 1 / (X * s ^ 2) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      calc X * s ^ 2 ≤ s ^ 18 := hX18
        _ < s ^ 18 * s ^ 2 := by
          have : (0 : ℝ) < s ^ 18 := by positivity
          nlinarith
        _ = s ^ 20 := hs20
    have h2 : (3 / s) * (1 / (X * s)) = 3 * (1 / (X * s ^ 2)) := by field_simp
    rw [h2]
    linarith
  · have : 1 / (X * s ^ 2) = (1 / X) * (1 / s ^ 2) := by field_simp
    rw [this]
    have hl : 1 / s ^ 2 ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) hsq
    have : (0 : ℝ) < 1 / X := by positivity
    nlinarith
  · rw [div_le_iff₀ hs0]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : s ≤ s ^ 20 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 20 := pow_le_pow_right₀ hs1 (by norm_num)
    nlinarith [sq_nonneg Rr]
  · intro B hB hBle
    have e1 : (1 / (X * s)) ^ 2 / (1 / X) ^ 2 = 1 / s ^ 2 := by field_simp
    have e2 : CG * (1 / (X * s)) * B / (1 / 5) = 5 * CG * B / (X * s) := by field_simp
    rw [e1, e2]
    have hs10 : s ^ 10 ≤ X := pow_le_pow_right₀ hs1 (by omega)
    have hB' : B ≤ (c₀ + c₁) * X := by
      have : c₀ ≤ c₀ * X := le_mul_of_one_le_right hc0 hX1
      nlinarith
    have t1 : 5 * CG * B / (X * s) ≤ 5 * CG * (c₀ + c₁) / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have : CG * B ≤ CG * ((c₀ + c₁) * X) := mul_le_mul_of_nonneg_left hB' hC
      nlinarith
    have t2 : 1 / s ^ 2 ≤ 1 / s := one_div_le_one_div_of_le hs0 (by nlinarith)
    have t3 : 12 * (3 / s) + 9 * (1 / s) + 9 * (5 * CG * (c₀ + c₁) / s) < 1 := by
      have : 12 * (3 / s) + 9 * (1 / s) + 9 * (5 * CG * (c₀ + c₁) / s) = (45 + 45 * (CG * (c₀ + c₁))) / s := by
        field_simp; ring
      rw [this, div_lt_one hs0]
      linarith
    nlinarith
end ArtinGaloisProofs.a4e
