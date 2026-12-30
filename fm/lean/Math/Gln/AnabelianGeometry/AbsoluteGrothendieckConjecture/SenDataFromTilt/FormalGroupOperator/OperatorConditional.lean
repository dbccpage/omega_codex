import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.GaussNormMonotone
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.OperatorUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Action.OperatorCommutes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.Coordinate

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem senOperatorIngredients_of_cocyclesContinuous (hCoc : tiltUntiltCocyclesContinuous) (hDD : seqToPowerSeriesDeriv) : senOperatorIngredients :=
  ⟨tiltRadiiCofinal_holds, hCoc, senOperatorSeriesForm_of_leibniz seqToPowerSeriesIsometry_holds hDD logEulerDeriv_bounded leibnizRuleCoord_holds, pinnedOperatorUnique_holds,
    pinnedOperatorCommutes_holds, gaussNormMono_holds, jet_map_gauss_norm_le⟩

theorem O1_of_cond (hCoc : tiltUntiltCocyclesContinuous) (hDD : seqToPowerSeriesDeriv)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (hCl : TiltCongruentCocyclesDerivatives p TD)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (hG : isSenGaloisData p R H0 U) : senOperatorConclusion p hp3 R H0 U :=
  senOperatorOfTiltDerivative_holds (senOperatorIngredients_of_cocyclesContinuous hCoc hDD) p hp3 Cb TD hCl R H0 U hG

theorem archO1_cond (hCoc : tiltUntiltCocyclesContinuous) (hDD : seqToPowerSeriesDeriv) : senOperatorOfBound := by
  intro hCl p _ hp3 Cb _ _ _ _ _ _ TD R H0 U hG
  exact O1_of_cond hCoc hDD p hp3 Cb TD (hCl p hp3 Cb TD) R H0 U hG

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
