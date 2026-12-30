import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.QuotientContinuity

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem hasOperatorNormLe_cocycleDiffQuotOperator (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : hasOperatorNormLe p r ‖b - 1‖⁻¹ (cocycleDiffQuotOperator p U b) := by
  have h := hasOperatorNormLe_smul ((rankOneBaseCp p).ι (b - 1))⁻¹ (hasOperatorNormLe_op_sub_one U b r hr0 hr1)
  rwa [norm_inv, iota_norm, mul_one] at h

theorem hasOperatorNormLe_cocycleDiffQuotOperator_sub (hcont : cocycleOperatorTendstoOne) (hp3 : 3 ≤ p) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) (a : ℤ_[p])
    (ha : isOneModPow p m0 a) (ha1 : a ≠ 1) (hα : ‖a - 1‖ ≤ (p : ℝ)⁻¹) (M r : ℝ) (hM : 1 ≤ M)
    (htM : ‖a - 1‖ * M ≤ (p : ℝ)⁻¹) (hr0 : (p : ℝ)⁻¹ ≤ r) (hr1 : r < 1)
    (hD : hasOperatorNormLe p r M (cocycleDiffQuotOperator p U a)) (b : ℤ_[p]) (hb1 : b ≠ 1) (hb : ‖b - 1‖ ≤ ‖a - 1‖) :
    hasOperatorNormLe p r (2 * ‖a - 1‖ * M ^ 2) (cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U a) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr : 0 ≤ r := le_trans (by positivity) hr0
  have hbG : isOneModPow p m0 b := gam_of_norm (hb.trans (norm_of_gam ha))
  have hub : 0 < ‖b - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb1)
  have hua : 0 < ‖a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha1)
  set B := 2 * ‖a - 1‖ * M ^ 2 with hBdef
  have hB : 0 ≤ B := by positivity
  intro v hv
  have hmem := (hasOperatorNormLe_sub hr (hasOperatorNormLe_cocycleDiffQuotOperator U b r hr hr1) hD v hv).1
  refine ⟨hmem, ?_⟩
  set V := vectorGaussNorm r v with hV
  have hV0 : 0 ≤ V := vectorGaussNorm_nonneg r v
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε1 : 0 < ε / (V + 1) := by positivity
  obtain ⟨η, hη, hηc⟩ := cocycleDiffQuotOperator_cont hcont hG r hr0 hr1 b hbG hb1 (ε / (V + 1)) hε1
  set t := min η (‖b - 1‖ / 2) with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos ht0 hua) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨x, hx⟩ := AbsoluteGrothendieck.SenOperatorRankOne.A.natPowersApproximate_holds p hp3 a b hα hb L
  have hxt : ‖b - a ^ x‖ ≤ t := by
    refine hx.trans ?_
    rw [← inv_pow]
    have := mul_lt_mul_of_pos_left hL hua
    rw [mul_div_cancel₀ _ hua.ne'] at this
    exact this.le
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      rw [pow_zero] at hxt
      have := hxt.trans (min_le_right _ _)
      linarith
    · exact h
  have h1 := hηc (a ^ x) (by rw [norm_sub_rev]; exact hxt.trans (min_le_left _ _))
  have h2 := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.diffQuot_pow_norm_le p hp3 R m0 U hG a ha ha1 hα M r hM htM hr hr1 hD x hx1
  have h3 := hasOperatorNormLe_add hr h1 h2
  rw [show cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U (a ^ x) + (cocycleDiffQuotOperator p U (a ^ x) - cocycleDiffQuotOperator p U a) =
    cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U a by abel] at h3
  refine (h3 v hv).2.trans ?_
  rw [max_mul_of_nonneg _ _ hV0]
  refine max_le ?_ (le_add_of_nonneg_right hε.le)
  have : ε / (V + 1) * V ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith [mul_nonneg hB hV0]

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
