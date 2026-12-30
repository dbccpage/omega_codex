import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LogarithmCoordinates.RestrictionInjectivity

namespace AbsoluteGrothendieck.TiltCurvesLeaf

theorem restrictionMapIdentitiesTheorem_holds (p : ℕ) [Fact p.Prime] : RestrictionMapIdentitiesTheorem p := fun _ _ D _ _ => curveRestrictionProperties_holds D

end AbsoluteGrothendieck.TiltCurvesLeaf
