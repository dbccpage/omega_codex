import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.OperatorConditional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.SeriesIsometry.Derivative

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem senOperatorConclusion_of_cocycles (hCoc : tiltUntiltCocyclesContinuous)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (TD : CyclotomicTiltData p Cb) (hCl : TiltCongruentCocyclesDerivatives p TD)
    (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (hG : isSenGaloisData p R H0 U) : senOperatorConclusion p hp3 R H0 U :=
  O1_of_cond hCoc derivative_eq_under_coeff_isometry p hp3 Cb TD hCl R H0 U hG

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
