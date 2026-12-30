import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.SurfaceGroupDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Duality.PlaneForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
variable (p : ℕ) [Fact p.Prime]

theorem classDuality_of_cuspStatement (hCu : L0.CuspStatement p) : L0.ClassDuality p :=
  classDuality_closed_surface (Up.dualityThetaCompatibility_holds p) (ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p) ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ProPSurfaceGroupDuality.leafBaseOverGaussField_holds ProPSurfaceGroupDuality.compactSupportCohomologyCone_holds (ProPSurfaceGroupDuality.coefficientProperties_holds p) (Up.up_Ex p)
    (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p) (AbsoluteGrothendieck.W71.restrictionToSigmaRingHom_holds p) (Up.markedGroups_classesOfPoint p) hCu

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
