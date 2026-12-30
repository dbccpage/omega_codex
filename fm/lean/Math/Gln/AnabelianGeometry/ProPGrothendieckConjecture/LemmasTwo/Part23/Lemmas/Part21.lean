import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part22

namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
theorem irreducibleMotives_curvesAreMembers_of_atEachPlace (z : CurveAtEachPlace.Z.FirstCurveCriterionStatement) (u : NcU) : IrreducibleMotivesCurve.CurvesAreMembers := fun p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X a b c => u p g n K Ω P E X a b c (z p g n K Ω P E X a b c)
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
