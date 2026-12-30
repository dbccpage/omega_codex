import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.LocalTheorem.NonsplitExtension

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
variable {p : ℕ} [Fact p.Prime] (h : In p)
include h

theorem localTheoremNonsplitExtension_holds : LocalTheoremForExtension p := X.localTheoremForExtension_holds (completeCurveLocalTheorem₂_Inp h)
theorem localTheoremClosedSurfaceGroup_holds : LocalTheoremClosedSurfaceGroup p := X.localTheoremClosedSurfaceGroup_holds₂ (completeCurveLocalTheorem₂_Inp h)

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂
