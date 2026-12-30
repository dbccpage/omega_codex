import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.GrowthAndVanishing.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.Div
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision AbsoluteGrothendieck.TransportRankOne.Res Filter Topology MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem division_by_logarithms_atEveryPrime (p : ℕ) [Fact p.Prime] : TransportAuxiliaryImplicationAtEveryPrime p := by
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
