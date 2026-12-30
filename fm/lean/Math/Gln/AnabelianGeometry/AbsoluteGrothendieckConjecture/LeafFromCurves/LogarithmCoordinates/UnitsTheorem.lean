import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.MultiplicationByPAndUnits

namespace AbsoluteGrothendieck.TiltCurvesLeaf

theorem curveUnitsProperty_holds (p : ℕ) [Fact p.Prime] : CurveUnitsProperty p := fun _ _ D => formalLogarithmData_units_property D

end AbsoluteGrothendieck.TiltCurvesLeaf
