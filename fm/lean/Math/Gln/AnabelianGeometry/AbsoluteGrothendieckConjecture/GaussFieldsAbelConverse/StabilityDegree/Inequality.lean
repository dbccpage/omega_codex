import Mathlib

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

theorem add_pow_le_pow_add_mul_mul_pow (a b : ℕ) : ∀ g : ℕ, (a + b) ^ g ≤ a ^ g + g * b * (a + b) ^ (g - 1)
  | 0 => by simp
  | g + 1 => by
    have ih := add_pow_le_pow_add_mul_mul_pow a b g
    rcases g with _ | m
    · simp
    · have h1 : (a + b) ^ (m + 1 + 1) = (a + b) ^ (m + 1) * a + (a + b) ^ (m + 1) * b := by ring
      have h2 : (a + b) ^ m * a ≤ (a + b) ^ (m + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [h1]
      calc (a + b) ^ (m + 1) * a + (a + b) ^ (m + 1) * b
          ≤ (a ^ (m + 1) + (m + 1) * b * (a + b) ^ m) * a + (a + b) ^ (m + 1) * b :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
        _ = a ^ (m + 1 + 1) + (m + 1) * b * ((a + b) ^ m * a) + (a + b) ^ (m + 1) * b := by ring
        _ ≤ a ^ (m + 1 + 1) + (m + 1) * b * (a + b) ^ (m + 1) + (a + b) ^ (m + 1) * b := by
            gcongr
        _ = a ^ (m + 1 + 1) + (m + 1 + 1) * b * (a + b) ^ (m + 1) := by ring

theorem exists_mul_add_pow_lt_succ_mul_succ_pow (m g e : ℕ) : ∃ d : ℕ, m * (d + e) ^ g < (m + 1) * (d + 1) ^ g := by
  rcases g with _ | g
  · exact ⟨0, by simp⟩
  obtain ⟨K, hK⟩ : ∃ K, K = m * (g + 1) * e * 2 ^ g := ⟨_, rfl⟩
  refine ⟨K + e, ?_⟩
  have ht0 : 0 < K + e + 1 := by omega
  have h1 := add_pow_le_pow_add_mul_mul_pow (K + e + 1) e (g + 1)
  simp only [Nat.add_sub_cancel] at h1
  have h2 : (K + e + 1 + e) ^ g ≤ 2 ^ g * (K + e + 1) ^ g := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) g
  have h3 : (K + e + e) ^ (g + 1) ≤ (K + e + 1 + e) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
  have htg : 0 < (K + e + 1) ^ g := pow_pos ht0 g
  have h4 : K * (K + e + 1) ^ g < (K + e + 1) * (K + e + 1) ^ g :=
    Nat.mul_lt_mul_of_pos_right (by omega) htg
  have h5 : (K + e + e) ^ (g + 1) ≤
      (K + e + 1) ^ (g + 1) + (g + 1) * e * (2 ^ g * (K + e + 1) ^ g) := by
    calc (K + e + e) ^ (g + 1) ≤ (K + e + 1 + e) ^ (g + 1) := h3
      _ ≤ (K + e + 1) ^ (g + 1) + (g + 1) * e * (K + e + 1 + e) ^ g := h1
      _ ≤ _ := by gcongr
  calc m * (K + e + e) ^ (g + 1)
      ≤ m * ((K + e + 1) ^ (g + 1) + (g + 1) * e * (2 ^ g * (K + e + 1) ^ g)) :=
        Nat.mul_le_mul_left _ h5
    _ = m * (K + e + 1) ^ (g + 1) + K * (K + e + 1) ^ g := by rw [hK]; ring
    _ < m * (K + e + 1) ^ (g + 1) + (K + e + 1) * (K + e + 1) ^ g := by omega
    _ = (m + 1) * (K + e + 1) ^ (g + 1) := by ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree
