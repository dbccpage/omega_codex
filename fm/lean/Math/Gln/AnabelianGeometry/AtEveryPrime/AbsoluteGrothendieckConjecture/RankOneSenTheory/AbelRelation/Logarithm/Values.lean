import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Values

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
  MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem eval_frobeniusLog_eq_tsum_atEveryPrime (hp : 2 ≤ p) {c ν : padicIntMvPowerSeries p h} (h1 : isFrobeniusLog p c ν) (z : Fin h → ℂ_[p])
    (hz : ∀ i, ‖z i‖ < 1) (hz' : ∀ i, ‖(1 + z i) ^ p - 1‖ < 1) (t : ℂ_[p])
    (ht : padicSeriesTaylorCoeff p z c 0 ^ p = padicSeriesTaylorCoeff p (fun i => (1 + z i) ^ p - 1) c 0 * (1 + (p : ℂ_[p]) * t))
    (hne : padicSeriesTaylorCoeff p (fun i => (1 + z i) ^ p - 1) c 0 ≠ 0) :
    padicSeriesTaylorCoeff p z ν 0 = ∑' k : ℕ, (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) := by
  obtain ⟨y, hy, hr⟩ := h1
  set E := polydiscEvalRingHom z hz with hE
  have hEa : ∀ f, padicSeriesTaylorCoeff p z f 0 = E f := fun f => (polydiscEvalRingHom_apply z hz f).symm
  have hιp : (rankOneBaseCp p).ι (p : ℤ_[p]) = (p : ℂ_[p]) := map_natCast _ p
  have hpne : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hyt : E y = t := by
    have e1 := congrArg E hy
    rw [map_pow, map_mul, map_add, map_one, map_mul, ← hEa, ← hEa (seriesFrobenius p c), ← hEa (C _),
      eval_C_eq_rankOneBaseCp_iota, hιp, eval_seriesFrobenius z hz hz', ← hEa, ht] at e1
    have e2 := mul_left_cancel₀ hne e1
    have e3 := add_left_cancel e2
    exact (mul_left_cancel₀ hpne e3).symm
  have hty : ‖t‖ ≤ 1 := by rw [← hyt, ← hEa]; exact norm_eval_integral_series_le_one z hz y
  have hsum : Summable fun k : ℕ => (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun k => ?_) (scaledLogCoeff_tendsto (p := p))
    rw [norm_mul, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, PadicInt.norm_def, scaledLogCoeffInt_coe, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hty)
  rw [hEa, ← sub_eq_zero, ← norm_le_zero_iff]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have htend : Tendsto (fun M : ℕ => (p : ℝ) ^ (-(M : ℤ))) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1)
    refine this.congr fun M => ?_
    rw [zpow_neg, zpow_natCast, inv_pow]
  refine ge_of_tendsto' htend fun M => ?_
  obtain ⟨K0, hK0⟩ := exists_scaledLogCoeff_tail_le (p := p) M
  obtain ⟨w, hw⟩ := sub_scaledLogPartialSum_dvd_pow hr M K0 hK0 K0 le_rfl
  have e4 : E ν = E (scaledLogPartialSum p K0 y) + E (C ((p : ℤ_[p]) ^ M) * w) := by
    rw [← map_add, ← hw]; ring_nf
  have e5 : E (scaledLogPartialSum p K0 y) = ∑ k ∈ Finset.range K0, (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) := by
    rw [scaledLogPartialSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, ← hEa (C _), eval_C_eq_rankOneBaseCp_iota, hyt]
  rw [e4, e5, ← hsum.sum_add_tsum_nat_add K0, map_mul, ← hEa (C _), eval_C_eq_rankOneBaseCp_iota]
  have e6 : ∑ k ∈ Finset.range K0, (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) +
      (rankOneBaseCp p).ι ((p : ℤ_[p]) ^ M) * E w -
      (∑ k ∈ Finset.range K0, (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) +
        ∑' k : ℕ, (rankOneBaseCp p).ι (scaledLogCoeffInt p (k + K0)) * t ^ (k + K0 + 1)) =
      (rankOneBaseCp p).ι ((p : ℤ_[p]) ^ M) * E w -
        ∑' k : ℕ, (rankOneBaseCp p).ι (scaledLogCoeffInt p (k + K0)) * t ^ (k + K0 + 1) := by ring
  rw [e6]
  have hpM : ‖(rankOneBaseCp p).ι ((p : ℤ_[p]) ^ M)‖ = (p : ℝ) ^ (-(M : ℤ)) := by
    rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_pow, PadicInt.norm_p, inv_pow, zpow_neg, zpow_natCast]
  have hna : ∀ A B : ℂ_[p], ‖A - B‖ ≤ max ‖A‖ ‖B‖ := fun A B => by
    rw [sub_eq_add_neg, ← norm_neg B]
    exact IsUltrametricDist.isNonarchimedean_norm A (-B)
  refine (hna _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, hpM]
    have := norm_eval_integral_series_le_one z hz w
    rw [hEa] at this
    exact mul_le_of_le_one_right (by positivity) this
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    rw [norm_mul, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, PadicInt.norm_def, scaledLogCoeffInt_coe, norm_pow]
    have h1 := mul_le_mul (hK0 (k + K0) (by omega)) (pow_le_one₀ (n := k + K0 + 1) (norm_nonneg _) hty)
      (by positivity) (by positivity)
    rwa [mul_one] at h1

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
