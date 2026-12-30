import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.LogConvergence

namespace AbsoluteGrothendieck.TiltCurvesLeaf

theorem curveDerivationProperty_holds (p : ℕ) [Fact p.Prime] : CurveDerivationProperty p := fun _ _ D _ => formalLogarithmData_derivation_property D

end AbsoluteGrothendieck.TiltCurvesLeaf
