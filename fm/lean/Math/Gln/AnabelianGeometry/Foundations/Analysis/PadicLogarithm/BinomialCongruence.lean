import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem succ_dvd_descFactorial_sub_factorial (M k : ℕ) :
    ((M + 1 : ℕ) : ℤ) ∣ (M.descFactorial k : ℤ) - (-1) ^ k * (k.factorial : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.factorial_succ]
    by_cases hk : k ≤ M
    · obtain ⟨A, hA⟩ := ih
      have hc : ((M - k : ℕ) : ℤ) = (M : ℤ) - k := by push_cast [hk]; ring
      refine ⟨((M : ℤ) - k) * A + (-1) ^ k * (k.factorial : ℤ), ?_⟩
      push_cast [hc]
      have : (M.descFactorial k : ℤ) = (M + 1 : ℤ) * A + (-1) ^ k * (k.factorial : ℤ) := by
        push_cast at hA; linarith
      rw [this]; ring
    · push Not at hk
      have h0 : M - k = 0 := by omega
      rw [h0, zero_mul]
      have hd : (M + 1) ∣ (k + 1) * k.factorial := by
        rw [← Nat.factorial_succ]; exact Nat.dvd_factorial (by omega) (by omega)
      obtain ⟨B, hB⟩ := hd
      refine ⟨-((-1) ^ (k + 1) * (B : ℤ)), ?_⟩
      have : (((k + 1) * k.factorial : ℕ) : ℤ) = ((M + 1 : ℕ) : ℤ) * B := by rw [hB]; push_cast; ring
      push_cast at this ⊢
      rw [this]; ring

theorem succ_dvd_factorial_mul_choose_sub (M k : ℕ) :
    ((M + 1 : ℕ) : ℤ) ∣ (k.factorial : ℤ) * ((M.choose k : ℤ) - (-1) ^ k) := by
  have h := succ_dvd_descFactorial_sub_factorial M k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  have e : (k.factorial : ℤ) * ((M.choose k : ℤ) - (-1) ^ k) = (k.factorial : ℤ) * (M.choose k : ℤ) - (-1) ^ k * (k.factorial : ℤ) := by ring
  rw [e]; exact_mod_cast h
end PadicSections.G.LocalCurveModels
