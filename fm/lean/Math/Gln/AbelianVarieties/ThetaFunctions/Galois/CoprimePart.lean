import Mathlib

namespace TorusPolarisation.T

open Matrix MvPolynomial
namespace CoprimePart

theorem part {r : ℕ} (A : ℕ) (hA : A ≠ 0) : ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have B0 : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero B0]) B0
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end CoprimePart

end TorusPolarisation.T
