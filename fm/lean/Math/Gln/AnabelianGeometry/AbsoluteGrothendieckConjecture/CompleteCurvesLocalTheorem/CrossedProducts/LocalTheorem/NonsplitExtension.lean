import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.CrossedProductTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
variable {p : ℕ} [Fact p.Prime] (h : Q.ClassHypotheses₂ p)
include h

theorem x_Out : Out p :=
  ⟨Q.completeCurveLocalTheorem₂_Cof h, Q.completeCurveLocalTheorem₂_R1 h, Q.completeCurveLocalTheorem₂_ABg h, Q.completeCurveLocalTheorem₂_ChowG h, Q.completeCurveLocalTheorem₂_Vis h, Q.surface_smallSubgroupCleanQuotientRankThree p, Q.surface_rankFormula p, Q.completeCurveLocalTheorem₂_Pt h,
    Q.surfaceWeightOneVector_holds p⟩
theorem localTheoremForExtension_holds : LocalTheoremForExtension p := localTheoremForExtension_of_towers h (x_Out h)
theorem localTheoremClosedSurfaceGroup_holds₂ : LocalTheoremClosedSurfaceGroup p := localTheoremClosedSurfaceGroup_of_tower h (x_Out h)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X
