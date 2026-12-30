import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.NonsplitExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.ExistenceTheorems

namespace AbsoluteGrothendieck.LocalTheoremFromWeights₂
open AbsoluteGrothendieck.ClosedSurfaceClasses AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
variable (p : ℕ) [Fact p.Prime]

theorem wf_In : In p :=
  ⟨closedModCusps_Ex p, classesOfPoint_holds p, cuspStatement_holds₃ p, kernelClassesInvariant_holds₂ p, stepProperties_holds₃ p, closedModCusps_one p, eigensectionDictionary_holds p, up_existence_statement_holds p, up_classesOfPoint_holds p,
    up_kernelClassesInvariant_holds p, up_gradedSenMatrixExists_holds p, translate_classes_holds p, moduloCusps_planeSplitting_holds p⟩
theorem familyContainsLevel_holds₃ : ClosedSurfaceClasses.L0.FamilyContainsLevel p := completeCurveLocalTheorem₂_NC (wf_In p)
theorem towerExists_weights_zero_one : CompleteCurveTowerExists p := towerExists_holds (wf_In p)
theorem classPointsExist_weights_zero_one : CompleteCurveClassPointsExist p := classPointsExist_holds₃ (wf_In p)
theorem localTheoremCompleteCurves_weights_zero_one : LocalTheoremCompleteCurvesFromWeights p := localTheoremCompleteCurves_holds (wf_In p)
theorem localTheoremEquivalence_weights_zero_one : ClosedTheoremAsEquivalence p := localTheoremEquivalence_holds₂ (wf_In p)
theorem localTheoremNonsplitExtension_holds₂ : LocalTheoremForExtension p := localTheoremNonsplitExtension_holds (wf_In p)
theorem localTheoremClosedSurfaceGroup_holds₃ : LocalTheoremClosedSurfaceGroup p := localTheoremClosedSurfaceGroup_holds (wf_In p)

end AbsoluteGrothendieck.LocalTheoremFromWeights₂
