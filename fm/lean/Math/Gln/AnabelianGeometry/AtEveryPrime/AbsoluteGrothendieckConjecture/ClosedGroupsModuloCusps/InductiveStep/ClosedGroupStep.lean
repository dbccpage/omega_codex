import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClosedGroupStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassCuspSections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.KernelComparison

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
variable (p : ℕ) [Fact p.Prime]

theorem closed_group_step_atEveryPrime (hEx : Up.L0.MarkedGroupDataExist₂AtEveryPrime p) (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hU : Up.L0.ClassesOfPointAtEveryPrime p) (hMk : Mark_Cut_atEveryPrime p)
    (hD : Dat_Cut_atEveryPrime p) (hCmp : Cmp_Cut_atEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDi : EigensectionDictionaryAtEveryPrime p) :
    StepPropertiesAtEveryPrime p :=
  stepProperties_of_cuspClassesNear_atEveryPrime hEx hGr hU hMk hD hCmp hEg hC hCu (kernelAtBasePointBound_of_eigensectionDictionary_atEveryPrime hEx hGr hU hMk hEg hCu hDi)
    (cuspClassesNear_of_kernelClassesInvariant_atEveryPrime hEx hGr hEg hCu (kernelClassesInvariant_of_eig0_atEveryPrime p hEx hGr hU hMk hEg) hC)

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
