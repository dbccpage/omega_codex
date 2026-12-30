import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UnconditionalResults
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNodeTheorems

namespace AbsoluteGrothendieck.LocalTheoremCompleteCurves₂
variable (p : ℕ) [Fact p.Prime]

theorem completeCurve_InN : ClosedSurfaceTowers.N.In p := ⟨ClosedSurfaceGroupGalois.closedSurface_existence p, ClosedSurfaceGroupGalois.closedSurface_classesOfPoint p, CompleteCurveLocalTheorem.closed_surface_point_statement_holds p⟩
theorem closedSurface_towerProperty_holds : ClosedSurfaceTowers.TowerProperty p := CompleteCurveLocalTheorem.towerProperty_holds p
theorem completeCurve_In : ClosedSurfaceTowers.In p := ClosedSurfaceTowers.N.closedSurfaceTowers_inputs_of_towerProperty p (completeCurve_InN p) (closedSurface_towerProperty_holds p)
theorem closedSurface_classPointsExist_holds : ClosedSurfaceTowers.ClassPointsExist p := ClosedSurfaceTowers.classPointsExist_of_inputs p (completeCurve_In p)
theorem localTheoremCompleteCurves_holds₂ : ClosedSurfaceTowers.LocalTheoremCompleteCurves p := ClosedSurfaceTowers.localTheoremCompleteCurves_of_inputs p (completeCurve_In p)
theorem localTheoremAnySection_holds : ClosedSurfaceTowers.LocalTheoremAnySection p := ClosedSurfaceTowers.localTheoremAnySection_of_inputs p (completeCurve_In p)
theorem localTheoremEquivalence_holds₄ : ClosedSurfaceTowers.LocalTheoremEquivalence p := ClosedSurfaceTowers.localTheoremEquivalence_of_inputs p (completeCurve_In p)
theorem localTheoremWithoutWeights_holds : ClosedSurfaceTowers.LocalTheoremWithoutWeights p := ClosedSurfaceTowers.localTheoremWithoutWeights_of_inputs p (completeCurve_In p)
theorem equivalenceWithoutWeights_holds₂ : ClosedSurfaceTowers.EquivalenceWithoutWeights p := ClosedSurfaceTowers.equivalenceWithoutWeights_of_inputs p (completeCurve_In p)
theorem smoothCurveGroupNoNode_of_nodeGivesBranchPoint (h : ClosedSurfaceTowers.N.NodalStatement p) : ClosedSurfaceTowers.N.SmoothCurveGroupNoNode p := ClosedSurfaceTowers.N.complete_curve_noNode p (completeCurve_InN p) h
theorem completeCurveCharacterisation_of_nodeGivesBranchPoint₂ (h : ClosedSurfaceTowers.N.NodalStatement p) : ClosedSurfaceTowers.N.CompleteCurveCharacterisation p := ClosedSurfaceTowers.N.completeCurveCharacterisation_of_nodeGivesBranchPoint p (completeCurve_InN p) (closedSurface_towerProperty_holds p) h
theorem existsCompleteCurveInstance_of_nodeGivesBranchPoint₂ (h : ClosedSurfaceTowers.N.NodalStatement p) : ClosedSurfaceTowers.N.ExistsCompleteCurveInstance p := ClosedSurfaceTowers.N.existsCompleteCurveInstance_of_nodeGivesBranchPoint p (completeCurve_InN p) h

end AbsoluteGrothendieck.LocalTheoremCompleteCurves₂
