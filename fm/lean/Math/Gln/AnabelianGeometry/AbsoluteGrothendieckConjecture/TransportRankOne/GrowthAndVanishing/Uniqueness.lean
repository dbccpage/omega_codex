import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.LogarithmEstimates

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem bounded_iff_exists_hasWeightedCoeffBound {f : padicComplexPowerSeries p h} : Bd p f ↔ ∃ c, hasWeightedCoeffBound₂ 1 c f := exists_congr fun _ => hasWeightedCoeffBound_radius_one_iff.symm

theorem W_rho (n : ℕ) {c : ℝ} {f : padicComplexPowerSeries p h} (hf : hasWeightedCoeffBound₂ 1 c f) : hasWeightedCoeffBound₂ (torsionPointRadius p n) c f :=
  W_rad (rho_radius_pos p n) (rho_radius_le_one p n) hf

theorem hasGrowthOrderLeOne_iff {f : padicComplexPowerSeries p h} : HasGrowthOrderLeOne p f ↔
    ConvergesOnOpenPolydisc₂ p f ∧ ∃ (n1 : ℕ) (c : ℝ), ∀ n, n1 ≤ n → hasWeightedCoeffBound₂ (torsionPointRadius p n) ((p : ℝ) ^ n * c) f := by
  have h2 := two_le_prime_real p
  refine and_congr_right fun hf => exists_congr fun n1 => ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨(p : ℝ) ^ c, fun n hn I => (norm_coeff_mul_prod_le_gaussNorm p (hf _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ n)) I).trans ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_add prime_real_cast_pos]
    exact hc n hn
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < p by linarith)
    refine ⟨N, fun n hn => polyradiusGaussNorm_le_of_coeff_le p (by positivity) (hasWeightedCoeffBound_of_le (hc n hn) ?_)⟩
    rw [Real.rpow_add prime_real_cast_pos, Real.rpow_natCast, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hN.le (by positivity)

theorem hasGrowthOrderLeOne_add {f g : padicComplexPowerSeries p h} (hf : HasGrowthOrderLeOne p f) (hg : HasGrowthOrderLeOne p g) : HasGrowthOrderLeOne p (f + g) := by
  obtain ⟨h1, n1, c, hc⟩ := hasGrowthOrderLeOne_iff.1 hf
  obtain ⟨h2, n2, c', hc'⟩ := hasGrowthOrderLeOne_iff.1 hg
  refine hasGrowthOrderLeOne_iff.2 ⟨Hd_add₂ h1 h2, max n1 n2, max c c', fun n hn => hasWeightedCoeffBound_add (rho_radius_pos p n)
    (hasWeightedCoeffBound_of_le (hc n (le_of_max_le_left hn)) ?_) (hasWeightedCoeffBound_of_le (hc' n (le_of_max_le_right hn)) ?_)⟩
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem hasGrowthOrderLeOne_bounded_mul {f g : padicComplexPowerSeries p h} (hf : Bd p f) (hg : HasGrowthOrderLeOne p g) : HasGrowthOrderLeOne p (f * g) := by
  obtain ⟨c, hc⟩ := bounded_iff_exists_hasWeightedCoeffBound.1 hf
  obtain ⟨h2, n2, c', hc'⟩ := hasGrowthOrderLeOne_iff.1 hg
  refine hasGrowthOrderLeOne_iff.2 ⟨Hd_mul₂ (Hd_of_weightedBound_one hc) h2, n2, c * c', fun n hn => ?_⟩
  rw [mul_left_comm]
  exact hasWeightedCoeffBound_mul (rho_radius_pos p n) (W_rho n hc) (hc' n hn)

theorem Ord_log (i : Fin h) : HasGrowthOrderLeOne p (logOneAddX₂ p i) :=
  hasGrowthOrderLeOne_iff.2 ⟨Hd_log₂ i, 0, p, fun n _ => by rw [← pow_succ]; exact W_log n i⟩

theorem hasGrowthOrderLeOne_zero : HasGrowthOrderLeOne p (0 : padicComplexPowerSeries p h) :=
  hasGrowthOrderLeOne_iff.2 ⟨fun _ _ => zero_mem _, 0, 0, fun n _ I => by simp⟩

theorem Hd_of_Bd {f : padicComplexPowerSeries p h} (hf : Bd p f) : ConvergesOnOpenPolydisc₂ p f := Hd_of_weightedBound_one (bounded_iff_exists_hasWeightedCoeffBound.1 hf).choose_spec

theorem Bd_invariantDerivation {f : padicComplexPowerSeries p h} (hf : Bd p f) (i : Fin h) : Bd p (invariantDerivationPadicComplex p i f) := by
  obtain ⟨c, hc⟩ := hf
  have key : ∀ (J : Fin h →₀ ℕ) (n : ℕ), ‖coeff J f * (n : ℂ_[p])‖ ≤ c := fun J n => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hc J)
  refine ⟨c, fun I => ?_⟩
  rw [coeff_invariantDerivation]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact_mod_cast key _ (I i + 1)
  · rw [mul_comm]; exact key _ _

theorem nonpos_of_le_mul_inv_prime_pow₂ {x K : ℝ} {n1 : ℕ} (hx : ∀ k, n1 ≤ k → x ≤ K * (p : ℝ)⁻¹ ^ k) : x ≤ 0 := by
  have h2 := two_le_prime_real p
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).const_mul K
  rw [mul_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨n1, hx⟩)

theorem eq_zero_of_vanishing_of_growth {j n1 : ℕ} {c : ℝ} {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) (hv : ∀ k, vanishesToOrderAtTorsion p k (j + 1) f)
    (hc : ∀ k, n1 ≤ k → hasWeightedCoeffBound₂ (torsionPointRadius p k) (((p : ℝ) ^ k) ^ j * c) f) : f = 0 := by
  ext I
  have hw := prod_radius_pow_pos (rho_radius_pos p 0) I
  have h0 : ‖coeff I f‖ * ∏ m, torsionPointRadius p 0 ^ I m ≤ 0 := by
    refine nonpos_of_le_mul_inv_prime_pow₂ (p := p) (n1 := n1) (K := (p : ℝ) ^ (j + 1) * (p : ℝ) ^ (j + 1) * c) fun k hk => ?_
    refine (hasWeightedCoeffBound_of_vanishesToOrderAtTorsion (Nat.zero_le k) hf (hv k) (hc k hk) I).trans (le_of_eq ?_)
    have := prime_real_cast_pos (p := p)
    rw [inv_pow, mul_pow, inv_pow, zero_add, pow_one, pow_succ ((p : ℝ) ^ k)]
    field_simp
  rw [map_zero, ← norm_le_zero_iff]
  exact nonpos_of_mul_nonpos_left h0 hw

theorem torsionPoint_one_add_of_isLevelTorsionPoint {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) : IsPrimePowerTorsionPoint p (fun i => 1 + z i) := ⟨k, hz⟩

theorem evZ_one_add_eq_evalCpPowerSeries (z : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : evZ p (fun i => 1 + z i) f = evalCpPowerSeries p z f := by
  simp only [evZ, add_sub_cancel_left]

theorem vanishesToOrderAtTorsion_one {k : ℕ} {f : padicComplexPowerSeries p h} (hv : ∀ z, isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) :
    vanishesToOrderAtTorsion p k 1 f := by
  intro w hw z hz
  obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
  exact hv z hz

theorem eq_zero_of_bounded_of_vanishes_at_torsion {f : padicComplexPowerSeries p h} (hf : Bd p f)
    (hv : ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) : f = 0 := by
  obtain ⟨c, hc⟩ := bounded_iff_exists_hasWeightedCoeffBound.1 hf
  exact eq_zero_of_vanishing_of_growth (j := 0) (n1 := 0) (c := c) (Hd_of_weightedBound_one hc) (fun k => vanishesToOrderAtTorsion_one (hv k)) fun k _ => by
    rw [pow_zero, one_mul]; exact W_rho k hc

theorem growthVanishing_ev_log {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) (i : Fin h) :
    evalCpPowerSeries p z (logOneAddX₂ p i) = 0 := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := (torsionTranslationRingHom_holds p h).2.2.2.2.2 _ (torsionPoint_one_add_of_isLevelTorsionPoint hz)
  rw [← evZ_one_add_eq_evalCpPowerSeries, ← (h1 _ (Hd_log₂ i)).2, h6]
  show logOneAddX₂ p i 0 = 0
  simp [logOneAddX₂]

theorem eval_sum_log_mul_eq_zero {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) {b : Fin h → padicComplexPowerSeries p h}
    (hb : ∀ i, ConvergesOnOpenPolydisc₂ p (b i)) : evalCpPowerSeries p z (∑ i, logOneAddX₂ p i * b i) = 0 := by
  have hn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k
  rw [evalCpPowerSeries_finset_sum p hn _ _ fun i _ => mul_mem (Hd_log₂ i _ hr) (hb i _ hr)]
  exact Finset.sum_eq_zero fun i _ => by
    rw [evalCpPowerSeries_mul p hn (Hd_log₂ i _ hr) (hb i _ hr), growthVanishing_ev_log hz, zero_mul]

theorem invariantDerivation_sum_log_mul (b : Fin h → padicComplexPowerSeries p h) (m : Fin h) :
    invariantDerivationPadicComplex p m (∑ i, logOneAddX₂ p i * b i) = ∑ i, logOneAddX₂ p i * invariantDerivationPadicComplex p m (b i) + b m := by
  rw [invariantDerivation_sum, Finset.sum_congr rfl fun i _ => invariantDerivation_mul p m _ _, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single m (fun i _ hi => ?_) fun hm => absurd (Finset.mem_univ m) hm]
  · exact (congrArg _ (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_self p m)).trans (mul_one _)
  · exact (congrArg _ (AbsoluteGrothendieck.SenOperatorDepthTwo.Core.invariantDerivation_logOneAddX_of_ne p hi.symm)).trans (mul_zero _)

theorem eval_invariantDerivation_sum_log_mul {k : ℕ} {z : Fin h → ℂ_[p]} (hz : isLevelTorsionPoint p k z) {b : Fin h → padicComplexPowerSeries p h}
    (hb : ∀ i, ConvergesOnOpenPolydisc₂ p (b i)) (m : Fin h) :
    evalCpPowerSeries p z (invariantDerivationPadicComplex p m (∑ i, logOneAddX₂ p i * b i)) = evalCpPowerSeries p z (b m) := by
  have hn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  have hr := AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ (p := p) k
  rw [invariantDerivation_sum_log_mul, evalCpPowerSeries_add p hn (sum_mem fun i _ => mul_mem (Hd_log₂ i _ hr) (Hd_invariantDerivation (hb i) m _ hr))
    (hb m _ hr), eval_sum_log_mul_eq_zero hz fun i => Hd_invariantDerivation (hb i) m, zero_add]

theorem eq_zero_of_sum_log_mul_eq_zero (b : Fin h → padicComplexPowerSeries p h) (hb : ∀ i, Bd p (b i)) (h0 : ∑ i, logOneAddX₂ p i * b i = 0) :
    b = 0 := by
  funext m
  refine eq_zero_of_bounded_of_vanishes_at_torsion (hb m) fun k z hz => ?_
  rw [← eval_invariantDerivation_sum_log_mul hz (fun i => Hd_of_Bd (hb i)) m, h0, invariantDerivationPadicComplex, map_zero, mul_zero, evalCpPowerSeries_zero]

end
end AbsoluteGrothendieck.TransportRankOne.Div
