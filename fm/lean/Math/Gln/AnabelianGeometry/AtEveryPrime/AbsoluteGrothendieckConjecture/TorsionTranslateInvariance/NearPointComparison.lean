import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.InductionStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice


namespace AbsoluteGrothendieck.W72
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepProperties_of_inputs_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SplittingProperty p)
    (hB : BaseChangeStatement p) (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hD : EtaBoundByIndex p) : StepPropertiesAtEveryPrime p :=
  Step.step_main_atEveryPrime p hE hF hS hB hC (splitting_comparison_near_points p hF hI) (eigensection_iso_of_directSum p hF hI)
    (foxCalculusReduction_holds_atEveryPrime p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p)) (Eta.eta_main_atEveryPrime p hH hN hD hC)

end AbsoluteGrothendieck.W72
