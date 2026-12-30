import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.TorsionPointInterpolation

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem exists_eq_sum_log_mul_bounded {f : padicComplexPowerSeries p h} (hf : HasGrowthOrderLeOne p f) (hv : ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) :
    ∃ b : Fin h → padicComplexPowerSeries p h, (∀ i, Bd p (b i)) ∧ f = ∑ i, logOneAddX₂ p i * b i := by
  choose b hb1 hb2 using exists_bounded_eval_eq_invariantDerivation hf hv
  refine ⟨b, hb1, sub_eq_zero.1 ?_⟩
  have hS : HasGrowthOrderLeOne p (-∑ i, logOneAddX₂ p i * b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_induction _ (HasGrowthOrderLeOne p) (fun _ _ => hasGrowthOrderLeOne_add) hasGrowthOrderLeOne_zero fun i _ => ?_
    rw [mul_comm, ← neg_mul]
    obtain ⟨c, hc⟩ := bounded_iff_exists_hasWeightedCoeffBound.1 (hb1 i)
    exact hasGrowthOrderLeOne_bounded_mul (bounded_iff_exists_hasWeightedCoeffBound.2 ⟨c, hasWeightedCoeffBound_neg hc⟩) (Ord_log i)
  have hS1 : ConvergesOnOpenPolydisc₂ p (∑ i, logOneAddX₂ p i * b i) := by simpa using Hd_neg₂ hS.1
  have hO := hasGrowthOrderLeOne_add hf hS
  rw [← sub_eq_add_neg] at hO
  obtain ⟨hH, n1, c, hc⟩ := hasGrowthOrderLeOne_iff.1 hO
  refine eq_zero_of_vanishing_of_growth (j := 1) (n1 := n1) (c := c) hH (fun k w hw z hz => ?_) fun k hk => by
    rw [pow_one]; exact hc k hk
  match w, hw with
  | [], _ =>
    show evalCpPowerSeries p z (f - _) = 0
    rw [evalCpPowerSeries_sub_of_converges hz hf.1 hS1, hv k z hz, eval_sum_log_mul_eq_zero hz fun i => Hd_of_Bd (hb1 i), sub_zero]
  | [m], _ =>
    show evalCpPowerSeries p z (invariantDerivationPadicComplex p m (f - _)) = 0
    rw [invariantDerivation_sub, evalCpPowerSeries_sub_of_converges hz (Hd_invariantDerivation hf.1 m) (Hd_invariantDerivation hS1 m),
      eval_invariantDerivation_sum_log_mul hz fun i => Hd_of_Bd (hb1 i), hb2 m k z hz, sub_self]
  | _ :: _ :: _, hw => exact absurd hw (by simp)

theorem division_by_logarithms (p : ℕ) [Fact p.Prime] : TransportAuxiliaryImplication p := by
  intro _ _ h
  have tr : ∀ f : padicComplexPowerSeries p h, (∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) →
      ∀ k z, isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0 := fun f hv k z hz => by
    rw [← evZ_one_add_eq_evalCpPowerSeries]; exact hv _ (torsionPoint_one_add_of_isLevelTorsionPoint hz)
  refine ⟨fun f hf => ⟨Hd_of_Bd hf, Bd_invariantDerivation hf, fun g hg => ?_, fun g hg => hasGrowthOrderLeOne_bounded_mul hf hg,
    fun hv => eq_zero_of_bounded_of_vanishes_at_torsion hf (tr f hv)⟩, fun f g => hasGrowthOrderLeOne_add, Ord_log,
    fun f hf hv => exists_eq_sum_log_mul_bounded hf (tr f hv), eq_zero_of_sum_log_mul_eq_zero⟩
  obtain ⟨c, hc⟩ := bounded_iff_exists_hasWeightedCoeffBound.1 hf
  obtain ⟨c', hc'⟩ := bounded_iff_exists_hasWeightedCoeffBound.1 hg
  exact ⟨bounded_iff_exists_hasWeightedCoeffBound.2 ⟨max c c', hasWeightedCoeffBound_add one_pos (hasWeightedCoeffBound_of_le hc (le_max_left _ _)) (hasWeightedCoeffBound_of_le hc' (le_max_right _ _))⟩,
    bounded_iff_exists_hasWeightedCoeffBound.2 ⟨_, hasWeightedCoeffBound_mul one_pos hc hc'⟩⟩

end
end AbsoluteGrothendieck.TransportRankOne.Div
