import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Logarithm.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.TorsionSubstitution

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem multiIndexTotalDegree_zero : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by
  rw [multiIndexTotalDegree_eq_sum]; simp

theorem norm_eval_integral_series_le_one (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (f : padicIntMvPowerSeries p h) :
    ‖padicSeriesTaylorCoeff p z f 0‖ ≤ 1 := by
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz
  have hF := mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int f)
  rw [taylorSeries_apply_eq_taylorCoeffAt]
  have h1 := norm_taylorCoeffAt_le hr0 hzr hF 0
  rw [multiIndexTotalDegree_zero, pow_zero, div_one] at h1
  refine h1.trans (polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le zero_le_one fun t => ?_)
  calc ‖coeff t (MvPowerSeries.map (rankOneBaseCp p).ι f)‖ * r ^ multiIndexTotalDegree t ≤ 1 * 1 :=
      mul_le_mul (polydisc_tay_int f t) (pow_le_one₀ hr0.le hr1.le) (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem taylor_zero_binomialPower_sub_one (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (i : Fin h) :
    padicSeriesTaylorCoeff p z (onePlusXPadicPow p i (p : ℤ_[p]) - 1) 0 = (1 + z i) ^ p - 1 := by
  rw [← polydiscEvalRingHom_apply z hz, map_sub, map_one, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_natCast,
    ← AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_one_eq_one_add_X, map_pow, polydiscEvalRingHom_apply, eval_binomialSeries_one]

theorem eval_seriesFrobenius (z : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1)
    (hz' : ∀ i, ‖(1 + z i) ^ p - 1‖ < 1) (c : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (seriesFrobenius p c) 0 = padicSeriesTaylorCoeff p (fun i => (1 + z i) ^ p - 1) c 0 := by
  classical
  set z' : Fin h → ℂ_[p] := fun i => (1 + z i) ^ p - 1 with hz'def
  obtain ⟨r1, hr10, hr11, hzr1⟩ := tay_rad z hz
  obtain ⟨r2, hr20, hr21, hzr2⟩ := tay_rad z' hz'
  set r := max r1 r2 with hrdef
  have hr0 : 0 < r := lt_max_of_lt_left hr10
  have hr1 : r < 1 := max_lt hr11 hr21
  have hzr : ∀ i, ‖z i‖ ≤ r := fun i => (hzr1 i).trans (le_max_left _ _)
  have hzr' : ∀ i, ‖z' i‖ ≤ r := fun i => (hzr2 i).trans (le_max_right _ _)
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] := fun i =>
    MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p i (p : ℤ_[p]) - 1 : padicIntMvPowerSeries p h) with hSdef
  have hmap : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (seriesFrobenius p f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) := fun f => by
    rw [seriesFrobenius, map_subst hasSubst_one_add_X_pow_sub_one₃]
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => by
    simp only [hSdef]
    rw [scaledLogCoeff_def]
    simp
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSint : ∀ i t, ‖coeff t (S i)‖ ≤ 1 := fun i t => polydisc_tay_int _ t
  have hSR : ∀ i, IsRestricted (fun _ : Fin h => r) (S i) := fun i =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (hSint i)
  have hSG : ∀ i, polyradiusGaussNorm (fun _ : Fin h => r) (S i) ≤ r := fun i => by
    refine polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le hr0.le fun t => ?_
    by_cases ht : multiIndexTotalDegree t = 0
    · have ht0 : t = 0 := eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
      subst ht0
      rw [coeff_zero_eq_constantCoeff_apply, hS0, norm_zero, zero_mul]
      exact hr0.le
    · calc ‖coeff t (S i)‖ * r ^ multiIndexTotalDegree t ≤ 1 * r :=
            mul_le_mul (hSint i t) (pow_le_of_le_one hr0.le hr1.le ht) (by positivity)
              zero_le_one
        _ = r := one_mul r
  have hsub : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, subst S F ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      polyradiusGaussNorm (fun _ : Fin h => r) (subst S F) ≤ polyradiusGaussNorm (fun _ : Fin h => r) F :=
    fun F hF => AbsoluteGrothendieck.MultivariableSenOperator.Leaf.subst_gauss (fun _ => r) (fun _ => hr0) (fun _ => r)
      (fun _ => hr0) hS0 hSR hSG hF
  let φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin h) ℂ_[p] :=
    fun F K => taylorCoeffAt z (subst S F) K
  have hφc : ∀ F K, coeff K (φ F) = taylorCoeffAt z (subst S F) K := fun F K => rfl
  have hcz : ∀ i, constantCoeff (φ (X i)) = z' i := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, hφc, subst_X hS]
    simp only [hSdef]
    rw [← taylorSeries_apply_eq_taylorCoeffAt, taylor_zero_binomialPower_sub_one z hz i]
  have hφ : PowerSeriesMapHypotheses r φ :=
    { r_pos := hr0
      r_lt := hr1
      add := fun F hF F' hF' => by
        ext K
        rw [map_add, hφc, hφc, hφc, subst_add hS,
          taylorCoeffAt_add hr0 hzr (hsub F hF).1 (hsub F' hF').1 K]
      mul := fun F hF F' hF' => by
        ext K
        rw [coeff_mul, hφc, subst_mul hS, taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hzr (hsub F hF).1 (hsub F' hF').1 K]
        rfl
      map_C := fun c => by
        ext K
        rw [hφc, subst_C, sub_tzC]
      const_le := fun F hF => by
        rw [← coeff_zero_eq_constantCoeff_apply, hφc]
        have h1 := norm_taylorCoeffAt_le hr0 hzr (hsub F hF).1 0
        rw [multiIndexTotalDegree_zero, pow_zero, div_one] at h1
        exact h1.trans (hsub F hF).2
      z_le := fun i => by
        rw [hcz i]
        exact hzr' i }
  have hF : MvPowerSeries.map (rankOneBaseCp p).ι c ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int c)
  have hid := tateAlg_tay_id hφ hF 0
  have hz'' : (fun i => constantCoeff (φ (X i))) = z' := funext hcz
  rw [hz'', Finset.sum_eq_single (0 : Fin h →₀ ℕ)] at hid
  · rw [hφc, ← hmap, ← taylorSeries_apply_eq_taylorCoeffAt] at hid
    rw [hid, ← taylorSeries_apply_eq_taylorCoeffAt]
    simp
  · intro I hI hI0
    rw [mem_multiIndicesDegreeLe_iff, multiIndexTotalDegree_zero] at hI
    exact absurd (eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)) hI0
  · intro h0
    exact absurd (mem_multiIndicesDegreeLe_iff.2 (le_refl _)) h0

theorem eval_C_eq_rankOneBaseCp_iota (z : Fin h → ℂ_[p]) (a : ℤ_[p]) : padicSeriesTaylorCoeff p z (C a) 0 = (rankOneBaseCp p).ι a := by
  classical
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single 0]
  · simp
  · intro J hJ
    rw [coeff_C, if_neg hJ, map_zero, zero_mul]

theorem eval_frobeniusLog_eq_tsum (hp : p ≠ 2) {c ν : padicIntMvPowerSeries p h} (h1 : isFrobeniusLog p c ν) (z : Fin h → ℂ_[p])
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
