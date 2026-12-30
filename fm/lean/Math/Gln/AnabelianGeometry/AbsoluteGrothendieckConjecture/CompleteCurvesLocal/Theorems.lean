import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TheoremsFromClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.TowerOfCompleteCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.WeightsFromJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.ActionOnForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.Dimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.FixedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.RiemannHurwitz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Clifford
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Level
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.CurveComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerPoints.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.Main

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
variable (p : ℕ) [Fact p.Prime]

theorem cliffordRegularForms_holds₂ : CliffordGenusBound := TowerLevelForms.cliffordRegularForms_holds
theorem unramifiedQuotientGenusBound_holds₂ : QuotientBoundByGenus p := Cv.unramifiedQuotientGenusBound_holds p
theorem closedSurfaceTowers_Dim : DimensionStatement p := WeightOneDimension.formSpaceDimEqGenus_holds p
theorem noNodeRestrictsToInertia_holds : NoNodeRestrictsToInertia p := WeightOneDimension.noNode_restricts_to_inertia p
theorem closedSurfaceTowers_Plus : PuncturedCurveFullTower p := PuncturedCurveTower.puncturedCurveFullTower_of_galoisTheory (closedSurfaceTowers_Gal p)
theorem closedSurfaceTowers_Inj : DifferentialInjective p := WeightOneInjectivity.differentialInjective_of_fullTower (p := p) (closedSurfaceTowers_Plus p)
theorem closedSurfaceTowers_Fix : FixedElementsStatement p := RatioFieldCharacters.fixedFieldIsRatioField_of_dim (p := p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p)
theorem closedSurfaceTowers_Lev : LevelStatement p := TowerLevelForms.levelGenusAndPoints_of_dim (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Inj p) (closedSurfaceTowers_Dim p)
theorem closedSurfaceTowers_Same : CurveUniqueness p := TowerLevelForms.curveUniqueness_of_ratioField (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Om p) (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p)
theorem closedSurfaceTowers_RH : RiemannHurwitzFormula p := RatioFieldCharacters.riemannHurwitzFormula_of_galoisTheory (p := p) (closedSurfaceTowers_Gal p)
theorem closedSurfaceTowers_Last : FullTowerIsCurveTower p := CompleteCurveRecognition.as_last (closedSurfaceTowers_Gal p) (unramifiedQuotientGenusBound_holds₂ p)
theorem changeOfSection_holds : ChangeOfSection p := Tr.tr_main
theorem closedSurfaceTowers_Tw : Tw_Cut p := RatioFieldCharacters.homology_hypotheses_section_independent
theorem closedSurfaceTowers_H2 : H2_Cut p := Cv.unramifiedSurfaceGroup_h2 p
theorem closedSurfaceTowers_End : CurveOfOpenAndPoints p := CompleteCurveRecognition.as_end (closedSurfaceTowers_Same p) (closedSurfaceTowers_Fix p) (closedSurfaceTowers_Lev p) (closedSurfaceTowers_RH p) (closedSurfaceTowers_Last p)
theorem localTheoremConverse_holds : LocalTheoremConverse p := Cv.localTheoremConverse_holds₅ p
theorem existsCompleteCurveInstance_holds₂ : ExistsCompleteCurveInstance p := Cv.existsCompleteCurveInstance_holds p
theorem towerPointsAtClasses_classPointsOfHypotheses : Pt.ClassPointsOfHypotheses p := Pt.pt_main
theorem localTheoremOfTower_holds : LocalTheoremOfTower p := fun hT hO hP =>
  have h := CompleteCurveRecognition.as_lcs (noNodeRestrictsToInertia_holds p) (closedSurfaceTowers_End p) (closedSurfaceTowers_Tw p) (changeOfSection_holds p) hT hO hP
  ⟨CompleteCurveRecognition.as_lc (noNodeRestrictsToInertia_holds p) (closedSurfaceTowers_End p) hT hO hP, h, CompleteCurveRecognition.as_iff h (localTheoremConverse_holds p)⟩
theorem LcW_of (hW : UniformWeights.WcP p (UniformWeights.cM p)) (hL : LocalTheoremCompleteCurves p) : LocalTheoremWithoutWeights p := CompleteCurveRecognition.localTheoremWithoutWeights_of_completeCurves hW hL
theorem IffW_of (hW : UniformWeights.WcP p (UniformWeights.cM p)) (hI : LocalTheoremEquivalence p) : EquivalenceWithoutWeights p := CompleteCurveRecognition.equivalenceWithoutWeights_of_local hW hI

end AbsoluteGrothendieck.ClosedSurfaceTowers
