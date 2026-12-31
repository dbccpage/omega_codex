import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem foxMatrixProperty_holds_atEveryPrime : FoxMatrixPropertyAtEveryPrime p := Fox.foxMatrixProperty_of_sublattice_atEveryPrime p (Th.theta_main_atEveryPrime p) (Th.split_main_atEveryPrime p)

theorem kernelClassesInvariant_of_classes_atEveryPrime (hE : MarkedGroupDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPointAtEveryPrime p) :
    KernelClassesInvariantAtEveryPrime p :=
  Iso.kernelClassesInvariant_of_iso_of_fox_atEveryPrime p hF hC (eigensection_iso_of_directSum p hF hI) (foxMatrixProperty_holds_atEveryPrime p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p))

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepProperties_of_eta_atEveryPrime (hE : MarkedGroupDataExistAtEveryPrime p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SplittingProperty p)
    (hB : BaseChangeStatement p) (hC : ClassesOfPointAtEveryPrime p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hD : EtaBoundByIndex p) : StepPropertiesAtEveryPrime p :=
  Step.step_main_atEveryPrime p hE hF hS hB hC (splitting_comparison_near_points p hF hI) (eigensection_iso_of_directSum p hF hI)
    (foxMatrixProperty_holds_atEveryPrime p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds_atEveryPrime p)) (Eta.eta_main_atEveryPrime p hH hN hD hC)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72

end
