import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.LineHodgeTate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights
variable (p : ℕ) [Fact p.Prime]

theorem coreImpliesCurveStatement_holds : CoreImpliesCurveStatement p := FixedFieldTower.fixedFieldTower_holds (p := p)
theorem curve_eigensection_count_holds : CurveSurfaceGroup.CoreStatement₂ p := coreImpliesCurveStatement_holds p (eigensection_count_holds p)

end AbsoluteGrothendieck.CurveHodgeTateWeights
