import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.AbelRelationTheorems

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem up_Ex_atEveryPrime : L0.MarkedGroupDataExistAtEveryPrime p := W71.freeModule_existence_atEveryPrime p

theorem markedGroups_classesOfPoint_atEveryPrime : L0.ClassesOfPointAtEveryPrime p := W71.freeModule_classesOfPoint_atEveryPrime p

theorem dualityThetaCompatibility_holds_atEveryPrime : L0.DualityThetaCompatibilityAtEveryPrime p := W71.freeModule_dualityThetaCompatibility_atEveryPrime p

theorem up_Iso_atEveryPrime : L0.KernelClassesInvariantAtEveryPrime p :=
  W72.kernelClassesInvariant_of_classes_atEveryPrime p (up_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (markedGroups_classesOfPoint_atEveryPrime p)

theorem up_Step_atEveryPrime : L0.StepPropertiesAtEveryPrime p := W72.stepProperties_of_eta_atEveryPrime p (up_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (markedGroups_classesOfPoint_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)

theorem up_HI_atEveryPrime : L0.OldEtaComponentsGrowthBoundAtEveryPrime p := PointsSpecialisationsForms.etaComponentsGrowthBound_of_step_atEveryPrime p (PointsSpecialisationsForms.w75_InC_atEveryPrime p) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds_atEveryPrime p) (up_Step_atEveryPrime p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up
