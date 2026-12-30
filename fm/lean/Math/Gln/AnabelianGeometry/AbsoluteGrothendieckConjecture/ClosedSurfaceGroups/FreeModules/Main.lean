import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.GaussFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.StepTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.TransportTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.AbelRelationTheorems

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem up_Ex : L0.MarkedGroupDataExist p := W71.freeModule_existence p
theorem markedGroups_classesOfPoint : L0.ClassesOfPoint p := W71.freeModule_classesOfPoint p
theorem dualityThetaCompatibility_holds : L0.DualityThetaCompatibility p := W71.freeModule_dualityThetaCompatibility p
theorem up_Pt : L0.MarkedSectionGivesBlock p := W71.section_gives_block p
theorem up_Iso : L0.KernelClassesInvariant p :=
  W72.kernelClassesInvariant_of_classes p (up_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (markedGroups_classesOfPoint p)
theorem up_Step : L0.StepProperties p := W72.stepProperties_of_eta p (up_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (markedGroups_classesOfPoint p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)
theorem transportedAction_holds : TransportRankOne.TransportedAction p := TransportRankOne.transportedAction_holds₂ p
theorem transportPreservesMultiplicity_holds₂ : L0.TransportPreservesMultiplicity p :=
  TransportRankOne.transportPreservesMultiplicity_of_eta p (up_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds p) (markedGroups_classesOfPoint p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem up_HI : L0.OldEtaComponentsGrowthBound p := PointsSpecialisationsForms.etaComponentsGrowthBound_of_step p (PointsSpecialisationsForms.w75_InC p) (AbsoluteGrothendieck.PointsSpecialisationsForms.gaussFieldCocycleHypotheses_holds p) (up_Step p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up
