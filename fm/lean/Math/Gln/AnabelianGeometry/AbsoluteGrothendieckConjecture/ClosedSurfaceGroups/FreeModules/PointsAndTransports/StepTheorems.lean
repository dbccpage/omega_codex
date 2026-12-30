import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixIntertwining
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.TorsionTranslateClasses

section
namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem foxMatrixProperty_holds : FoxMatrixProperty p := Fox.foxMatrixProperty_of_sublattice p (Th.theta_main p) (Th.split_main p)

theorem kernelClassesInvariant_of_classes (hE : MarkedGroupDataExist p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPoint p) :
    KernelClassesInvariant p :=
  Iso.kernelClassesInvariant_of_iso_of_fox p hF hC (eigensection_iso_of_directSum p hF hI) (foxMatrixProperty_holds p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p))

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem stepProperties_of_eta (hE : MarkedGroupDataExist p) (hF : FunAuxiliaryStatement p) (hI : IndependenceStatement p) (hO : RestrictionToSigmaRingHom p) (hS : SplittingProperty p)
    (hB : BaseChangeStatement p) (hC : ClassesOfPoint p) (hH : EtaExistsUnique p) (hN : EtaEmbeddingNaturality p) (hD : EtaBoundByIndex p) : StepProperties p :=
  Step.step_main p hE hF hS hB hC (splitting_comparison_near_points p hF hI) (eigensection_iso_of_directSum p hF hI)
    (foxMatrixProperty_holds p hE hF hO hC (AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p)) (Eta.eta_main p hH hN hD hC)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem classes_indep_of_torsion_translate : U_Top p := fun hE hM hO hS h0 hg hB hF hI =>
  U.u_main p hE hM hO hS h0 hg hB hF (splitting_comparison_near_points p hF hI) (Tau.tau_main p hF)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72
end
