import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Filter Topology
  Finset
variable (p : ℕ) [Fact p.Prime]

theorem senOperator_leibniz_atEveryPrime : senOperatorLeibnizAtEveryPrime p := by
  intro hp2 h R H a U _hMod k Θ hΘ dΘ Th hTh dTh f u w hf hu _hw hdw
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    funext i
    exact i.elim0
  have hp3 : 2 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hn : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ = torsionPointRadius p k := sharpRootEpsilonSubOne_norm_atEveryPrime p hp3 k
  have hc0 : 0 < ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ := by
    rw [hn]
    unfold torsionPointRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hc1 : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ < 1 := by
    rw [hn]; exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.rho_lt_one (p := p) k
  have hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 k ≠ 0 := norm_pos_iff.1 hc0
  have dTh' : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a U (sharpRootEpsilonSubOneAtEveryPrime p hp2 k)) Th := dTh
  have dΘ' : isSenDerivMatrix p H (twistedSubstMatrix (rankOneBaseCp p).ι a
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) (sharpRootEpsilonSubOneAtEveryPrime p hp2 k)) Θ := dΘ
  have key := seriesOperatorOfMatrix_leibniz a H hR hc0 hc1 hTh hΘ dTh' dΘ' (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0)
    (sequenceToTateSeries_mem _ hc hf 0) (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u) (sequenceToTateSeries_mem _ hc hu)
  have e1 : seriesOperatorOfMatrix (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) w) =
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th w) := by
    unfold seriesOperatorOfMatrix; rw [scaledCoeffFamily_sequenceToTateSeries _ hc]
  have e2 : seriesOperatorOfMatrix (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) u) =
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Th u) := by
    unfold seriesOperatorOfMatrix; rw [scaledCoeffFamily_sequenceToTateSeries _ hc]
  have e3 : operatorOnSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Θ (sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0) =
      sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Θ f) 0 := by
    show sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) (infiniteMatrixMulVec p Θ (scaledCoeffFamily (sharpRootEpsilonSubOneAtEveryPrime p hp2 k)
      (fun _ => sequenceToTateSeries (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) f 0))) 0 = _
    rw [sequenceToTateSeries_fin_one, scaledCoeffFamily_sequenceToTateSeries _ hc]
  rw [← hdw, e1, e2, e3] at key
  exact key

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
