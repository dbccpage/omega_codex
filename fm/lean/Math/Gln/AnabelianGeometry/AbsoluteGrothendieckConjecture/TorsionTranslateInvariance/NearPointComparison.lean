import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.RankInequality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.InductionStep

namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem splitting_comparison_near_points (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) : Cmp_Cut p :=
  SplittingComparison.cmp_main p hF (Mult.gen_main p hF hI) (Mult.mult_main p hF (Mult.gen_main p hF hI)) Core.core_main
    Core.rank_main

theorem stepProperties_of_inputs (hE : GenusZeroDataExist p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SplittingProperty p)
    (hB : BaseChangeStatement p) (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hD : EtaBoundByIndex p) : StepProperties p :=
  Step.step_main p hE hF hS hB hC (splitting_comparison_near_points p hF hI) (eigensection_iso_of_directSum p hF hI)
    (foxCalculusReduction_holds p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p)) (Eta.eta_main p hH hN hD hC)

end AbsoluteGrothendieck.W72
