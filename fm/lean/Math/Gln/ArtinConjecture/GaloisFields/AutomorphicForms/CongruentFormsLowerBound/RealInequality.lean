import Mathlib
set_option autoImplicit false

namespace ArtinGaloisProofs.B3low

theorem count_real (Q : ℝ) (hQ : 0 < Q) (P e : ℕ) (he : 2 ≤ e) (C : ℕ) (C' : ℝ) (hC' : 0 < C') (K S : ℕ)
    (h1 : Q ^ (P ^ 2 * (e - 2)) ≤ C * S) (h2 : (S : ℝ) ≤ K * (C' * Q ^ ((e * P * (P - 1) / 2 : ℝ)))) :
    Q ^ (-(2 * P ^ 2 : ℝ)) / (C * C') * (Q ^ e * Q ^ e) ^ (((P * (P + 1) : ℕ) : ℝ) / 4) ≤ K := by
  have hQe : ∀ x : ℝ, 0 < Q ^ x := fun x => Real.rpow_pos_of_pos hQ x
  have hCpos : (0 : ℝ) < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · exfalso; rw [h] at h1; simp at h1; linarith [pow_pos hQ (P ^ 2 * (e - 2))]
    · exact_mod_cast h
  have hA : (Q ^ e * Q ^ e) ^ (((P * (P + 1) : ℕ) : ℝ) / 4) = Q ^ ((e : ℝ) * P * (P + 1) / 2) := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    congr 1; push_cast; ring
  have hB : Q ^ (P ^ 2 * (e - 2)) = Q ^ (((P : ℝ) ^ 2 * e - 2 * P ^ 2)) := by
    rw [← Real.rpow_natCast]; congr 1
    rw [Nat.cast_mul, Nat.cast_sub he]; push_cast; ring
  rw [hA]
  have key : Q ^ (-(2 * P ^ 2 : ℝ)) * Q ^ ((e : ℝ) * P * (P + 1) / 2) =
      Q ^ (((P : ℝ) ^ 2 * e - 2 * P ^ 2)) / Q ^ ((e * P * (P - 1) / 2 : ℝ)) := by
    rw [← Real.rpow_add hQ, ← Real.rpow_sub hQ]; congr 1; ring
  have hden : 0 < C' * Q ^ ((e * P * (P - 1) / 2 : ℝ)) := mul_pos hC' (hQe _)
  calc Q ^ (-(2 * P ^ 2 : ℝ)) / (C * C') * Q ^ ((e : ℝ) * P * (P + 1) / 2)
      = Q ^ (((P : ℝ) ^ 2 * e - 2 * P ^ 2)) / (C * (C' * Q ^ ((e * P * (P - 1) / 2 : ℝ)))) := by
        rw [div_mul_eq_mul_div, key]; field_simp
    _ ≤ (C * S) / (C * (C' * Q ^ ((e * P * (P - 1) / 2 : ℝ)))) := by
        rw [← hB]; gcongr
    _ = S / (C' * Q ^ ((e * P * (P - 1) / 2 : ℝ))) := by field_simp
    _ ≤ K := by rw [div_le_iff₀ hden]; exact h2

end ArtinGaloisProofs.B3low
