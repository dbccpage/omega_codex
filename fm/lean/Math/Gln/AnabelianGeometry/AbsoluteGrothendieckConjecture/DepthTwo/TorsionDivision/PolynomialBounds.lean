import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.PolynomialDivision

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_polynomial_eval_le_of_coeff_bound {P : ℂ_[p][X]} {t : ℂ_[p]} {ρ B : ℝ} (ht : ‖t‖ ≤ ρ) (hB : 0 ≤ B)
    (hP : ∀ l, ‖P.coeff l‖ * ρ ^ l ≤ B) : ‖P.eval t‖ ≤ B := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun l _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht l)
    (norm_nonneg _)).trans (hP l)

theorem onePlusXPowSubOne_bound (k l : ℕ) :
    ‖(onePlusXPowSubOne p (p ^ k)).coeff l‖ * torsionPointRadius p k ^ l ≤ torsionPointRadius p k ^ (p ^ k) := by
  have hρ := rho_radius_pos p k
  have hρ1 := rho_radius_le_one p k
  rw [onePlusXPowSubOne_coeff]
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0; simp; positivity
  rw [if_neg h0.ne']
  rcases lt_trichotomy l (p ^ k) with h | h | h
  · simp only [sub_zero]
    calc ‖(((p ^ k).choose l : ℕ) : ℂ_[p])‖ * torsionPointRadius p k ^ l ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul (norm_choose_prime_pow_le_inv p h0 h) (pow_le_one₀ hρ.le hρ1) (by positivity)
            (by positivity)
      _ ≤ _ := by rw [mul_one]; exact inv_le_torsionPointRadius_pow_key p k
  · subst h; simp
  · rw [Nat.choose_eq_zero_of_lt h]; simp; positivity

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
