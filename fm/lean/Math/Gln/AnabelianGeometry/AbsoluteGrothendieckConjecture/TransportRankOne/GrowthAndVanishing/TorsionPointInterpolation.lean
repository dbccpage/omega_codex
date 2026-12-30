import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.Uniqueness

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem isLevelTorsionPoint_mono {n k : ℕ} (hnk : n ≤ k) {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p n z) :
    isLevelTorsionPoint p k z := fun m => by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [pow_add, pow_mul, hz m, one_pow]

theorem evalCpPowerSeries_sub_of_converges {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) {f g : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f)
    (hg : ConvergesOnOpenPolydisc₂ p g) : evalCpPowerSeries p z (f - g) = evalCpPowerSeries p z f - evalCpPowerSeries p z g := by
  have hn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k
  rw [eq_sub_iff_add_eq, ← evalCpPowerSeries_add p hn (sub_mem (hf _ hr) (hg _ hr)) (hg _ hr), sub_add_cancel]

theorem exists_bounded_interpolating_torsion_values {n1 : ℕ} {c : ℝ} (P : ℕ → padicComplexPowerSeries p h) (g : (Fin h → ℂ_[p]) → ℂ_[p])
    (hP : ∀ k, n1 ≤ k → hasWeightedCoeffBound₂ 1 c (P k))
    (hg : ∀ k, n1 ≤ k → ∀ z, isLevelTorsionPoint p k z → evalCpPowerSeries p z (P k) = g z) :
    ∃ b : padicComplexPowerSeries p h, Bd p b ∧ ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z b = g z := by
  have h2 := two_le_prime_real p
  have hQ : ∀ n k k', n ≤ k → n1 ≤ k → k ≤ k' →
      hasWeightedCoeffBound₂ (torsionPointRadius p n) ((p : ℝ) ^ (n + 1) * (p * c) * (p : ℝ)⁻¹ ^ k) (P k' - P k) := by
    intro n k k' hn hk hk'
    have hW := hasWeightedCoeffBound_sub one_pos (hP k' (hk.trans hk')) (hP k hk)
    refine hasWeightedCoeffBound_of_le (hasWeightedCoeffBound_of_vanishesToOrderAtTorsion (j := 1) hn (Hd_of_weightedBound_one hW) (vanishesToOrderAtTorsion_one fun z hz => ?_) (W_rho k hW))
      (le_of_eq (by ring))
    rw [evalCpPowerSeries_sub_of_converges hz (Hd_of_weightedBound_one (hP k' (hk.trans hk'))) (Hd_of_weightedBound_one (hP k hk)),
      hg k' (hk.trans hk') z (isLevelTorsionPoint_mono hk' hz), hg k hk z hz, sub_self]
  have hC : ∀ I : Fin h →₀ ℕ, ∃ a, Tendsto (fun k => coeff I (P k)) atTop (𝓝 a) := by
    intro I
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))).const_mul ((p : ℝ) ^ (0 + 1) * (p * c))).div_const
      (∏ m, torsionPointRadius p 0 ^ I m)
    rw [mul_zero, zero_div] at ht
    obtain ⟨N, hN1, hN⟩ := ((eventually_ge_atTop n1).and (ht.eventually (gt_mem_nhds hε))).exists
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact ((hasWeightedCoeffBound_iff (rho_radius_pos p 0)).1 (hQ 0 N k (Nat.zero_le _) hN1 hk) I).trans_lt hN
  choose a ha using hC
  let b : padicComplexPowerSeries p h := a
  have hb : ∀ I, Tendsto (fun k => coeff I (P k)) atTop (𝓝 (coeff I b)) := ha
  have hb1 : hasWeightedCoeffBound₂ 1 c b := hasWeightedCoeffBound_radius_one_iff.2 fun I =>
    le_of_tendsto (hb I).norm (eventually_atTop.2 ⟨n1, fun k hk => hasWeightedCoeffBound_radius_one_iff.1 (hP k hk) I⟩)
  refine ⟨b, bounded_iff_exists_hasWeightedCoeffBound.2 ⟨c, hb1⟩, fun n z hz => ?_⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine nonpos_of_le_mul_inv_prime_pow₂ (p := p) (n1 := max n n1) (K := (p : ℝ) ^ (n + 1) * (p * c)) fun k hk => ?_
  have hn := le_of_max_le_left hk
  have hk1 := le_of_max_le_right hk
  rw [← hg k hk1 z (isLevelTorsionPoint_mono hn hz), ← evalCpPowerSeries_sub_of_converges hz (Hd_of_weightedBound_one hb1) (Hd_of_weightedBound_one (hP k hk1))]
  refine norm_eval_le_of_hasWeightedCoeffBound (rho_radius_pos p n) (fun I => ?_) fun m => norm_torsion_point_le_rho p (hz m)
  rw [map_sub]
  refine le_of_tendsto (((hb I).sub_const (coeff I (P k))).norm.mul_const _)
    (eventually_atTop.2 ⟨k, fun k' hk' => ?_⟩)
  rw [← map_sub]
  exact hQ n k k' hn hk1 hk' I

theorem exists_bounded_eval_eq_invariantDerivation {f : padicComplexPowerSeries p h} (hf : HasGrowthOrderLeOne p f) (hv : ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0)
    (i : Fin h) : ∃ b : padicComplexPowerSeries p h, Bd p b ∧
      ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z b = evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) := by
  obtain ⟨hH, n1, c, hc⟩ := hf
  choose a ha1 ha2 using fun k => division_at_torsion_points p h k f (hH _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ k)) (hv k) i
  have h1X : ∀ m : Fin h, hasWeightedCoeffBound₂ 1 1 (1 + X m : padicComplexPowerSeries p h) := fun m => hasWeightedCoeffBound_add one_pos (hasWeightedCoeffBound_one 1) (hasWeightedCoeffBound_X m)
  refine exists_bounded_interpolating_torsion_values (n1 := n1) (c := (p : ℝ) ^ ((h : ℝ) + 2 + c))
    (fun k => ∑ x, C (a k x) * ∏ m, (1 + X m) ^ (x m).val) _ (fun k hk => ?_) fun k _ z hz => ?_
  · refine hasWeightedCoeffBound_sum one_pos (Real.rpow_nonneg prime_real_cast_pos.le _) _ fun x => hasWeightedCoeffBound_of_le (hasWeightedCoeffBound_mul one_pos (W_C 1 _)
      (hasWeightedCoeffBound_prod one_pos Finset.univ fun m => hasWeightedCoeffBound_pow one_pos (h1X m) (x m).val)) ?_
    simp only [one_pow, Finset.prod_const_one, mul_one]
    refine (ha1 k x).trans ((mul_le_mul_of_nonneg_left (hc k hk) (Real.rpow_nonneg prime_real_cast_pos.le _)).trans ?_)
    rw [← Real.rpow_add prime_real_cast_pos]
    exact le_of_eq (congrArg _ (by ring))
  · have hn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
    have hX : ∀ m : Fin h, (1 + X m : padicComplexPowerSeries p h) ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := fun m =>
      add_mem (one_mem _) (tate_X p _ m)
    rw [ha2 k z hz, evalCpPowerSeries_finset_sum p hn _ _ fun x _ =>
      mul_mem (C_mem_tateAlgebraEqualRadius₆ p _ _) (prod_mem fun m _ => pow_mem (hX m) _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalCpPowerSeries_mul p hn (C_mem_tateAlgebraEqualRadius₆ p _ _) (prod_mem fun m _ => pow_mem (hX m) _), evalCpPowerSeries_C₃,
      evalCpPowerSeries_prod p hn _ _ fun m _ => pow_mem (hX m) _]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [evalCpPowerSeries_pow p hn (hX m), evalCpPowerSeries_add p hn (one_mem _) (tate_X p _ m), evalCpPowerSeries_one, evalCpPowerSeries_X]

end
end AbsoluteGrothendieck.TransportRankOne.Div
