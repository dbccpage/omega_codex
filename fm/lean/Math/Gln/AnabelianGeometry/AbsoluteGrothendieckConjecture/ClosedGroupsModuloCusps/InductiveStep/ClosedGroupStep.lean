import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassCuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.KernelComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.TranslateClasses

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

theorem closed_group_step (hEx : Up.L0.MarkedGroupDataExist₂ p) (hGr : Up.L0.GradedOrGrowthStatement p) (hU : Up.L0.ClassesOfPoint p) (hMk : Mark_Cut p)
    (hD : Dat_Cut p) (hCmp : Cmp_Cut p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwist p) (hC : ClassesOfPoint p) (hCu : CuspStatement p) (hDi : EigensectionDictionary p) :
    StepProperties p :=
  stepProperties_of_cuspClassesNear hEx hGr hU hMk hD hCmp hEg hC hCu (kernelAtBasePointBound_of_eigensectionDictionary hEx hGr hU hMk hEg hCu hDi)
    (cuspClassesNear_of_kernelClassesInvariant hEx hGr hEg hCu (kernelClassesInvariant_of_eig0 p hEx hGr hU hMk hEg) hC)

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
