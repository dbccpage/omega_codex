import Gln.AnabelianGeometry.SectionConjecture.RiemannRoch.FromHypotheses
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.AlgebraicallyClosed

set_option autoImplicit false

namespace SectionsAndComplements.FunctionField₂.RiemannRochCurve

theorem lib : RiemannRochHypotheses :=
  ⟨@AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental,
    @AlgebraicCurve.functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver⟩

theorem riemannRoch_holds : RiemannRochStatement := rr lib

theorem canon_holds : Canon := canon lib

end SectionsAndComplements.FunctionField₂.RiemannRochCurve
