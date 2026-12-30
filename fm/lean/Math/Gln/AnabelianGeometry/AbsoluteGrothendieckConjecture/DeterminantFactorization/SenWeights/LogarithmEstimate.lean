import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Convergence

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem add_two_mul_quarter_pow_le_two (k : ℕ) : ((k : ℝ) + 2) * (1 / 4) ^ k ≤ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hq : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
    rw [pow_succ]
    nlinarith

set_option maxHeartbeats 1000000 in
theorem norm_padicLogSeries_one_add_sub_le (x : ℂ_[p]) (hx4 : ‖x‖ ≤ 1 / 4) :
    ‖padicLogSeries p (1 + x) - x‖ ≤ 2 * ‖x‖ ^ 2 := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hu : ‖(1 + x) - 1‖ < 1 := by simpa using hx1
  rw [padicLogSeries_eq hu, add_sub_cancel_left]
  have hs := summable_logOneAddCoeff_mul_pow (p := p) hx1
  have hs1 : Summable (fun k : ℕ => logOneAddCoeff p (k + 1) * x ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have hc0 : logOneAddCoeff p 0 = 0 := by unfold logOneAddCoeff; exact if_pos rfl
  have hc1 : logOneAddCoeff p 1 = 1 := by
    unfold logOneAddCoeff
    rw [if_neg one_ne_zero, Nat.cast_one, div_one, pow_succ, pow_one, neg_mul_neg, mul_one]
  rw [hc0, hc1, zero_mul, zero_add, zero_add, one_mul, pow_one, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro k
  rw [norm_mul, norm_pow]
  have h1 : ‖logOneAddCoeff p (k + 1 + 1)‖ ≤ (k : ℝ) + 2 := by
    have := norm_logOneAddCoeff_le (p := p) (k + 1 + 1)
    push_cast at this
    linarith
  have h2 : ‖x‖ ^ k ≤ (1 / 4) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx4 _
  have h3 := add_two_mul_quarter_pow_le_two k
  have hxn : 0 ≤ ‖x‖ := norm_nonneg x
  have hp1 : 0 ≤ ‖x‖ ^ k := by positivity
  have hk2 : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  calc ‖logOneAddCoeff p (k + 1 + 1)‖ * ‖x‖ ^ (k + 1 + 1)
      = ‖logOneAddCoeff p (k + 1 + 1)‖ * (‖x‖ ^ k * ‖x‖ ^ 2) := by ring
    _ ≤ ((k : ℝ) + 2) * (‖x‖ ^ k * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ((k : ℝ) + 2) * ((1 / 4) ^ k * ‖x‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hk2
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (((k : ℝ) + 2) * (1 / 4) ^ k) * ‖x‖ ^ 2 := by ring
    _ ≤ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
