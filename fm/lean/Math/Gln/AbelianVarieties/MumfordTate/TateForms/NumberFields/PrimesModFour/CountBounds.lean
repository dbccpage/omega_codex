import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.LowerBound

open Filter

namespace MumfordTateTateForms.VJ

theorem primes4 : ∃ C : ℕ, ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ C * Real.log X * (((Finset.Icc X (2 * X)).filter (· % 4 = 1)).filter Nat.Prime).card := by
  refine ⟨60, ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 14)] with X hX
  have := MumfordTateTateForms.CharacterModFourSums.le_log_mul_card_primesModFourUpTo X hX
  push_cast
  exact this

theorem primes4' (X : ℕ) : Real.log X * (((Finset.Icc X (2 * X)).filter (· % 4 = 1)).filter Nat.Prime).card ≤ 4 * X := by
  set P := ((Finset.Icc X (2 * X)).filter (· % 4 = 1)).filter Nat.Prime with hP
  have h1 : ∑ p ∈ P, Real.log X ≤ ∑ p ∈ P, Real.log p := by
    apply Finset.sum_le_sum
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg p
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hp.1.1.1)
  have h2 : ∑ p ∈ P, Real.log p ≤ Chebyshev.theta ((2 * X : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [hP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.2.pos, hp.1.1.2⟩, hp.2⟩
    · intro p _ _; exact Real.log_natCast_nonneg p
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 * X : ℕ) : ℝ)) (by positivity)
  have h4 := MumfordTateTateForms.CharacterModFourSums.log_four_eq_two_mul_log_two
  have h5 := Real.log_two_lt_d9
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h6 : Real.log 2 * X ≤ 0.6931471808 * X := mul_le_mul_of_nonneg_right h5.le hX0
  push_cast at h2 h3
  rw [h4] at h3
  linarith

end MumfordTateTateForms.VJ
