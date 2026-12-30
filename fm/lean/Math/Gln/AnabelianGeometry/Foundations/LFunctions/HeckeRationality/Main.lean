import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.FromZetaFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.CurveZetaFunction.Main

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeLFunctionRoots_of_deg1 (hHK : HeckeFunctionalEquationCoeff) (hGG : GaussSumInverseCharacterProduct) (hEul : EulerProductCoefficientIdentity) (hFin : FunctionFieldDivisorFiniteness) (hBase : Base)
    (hD1 : ExistsDivisorDegreeOne) : HeckeLFunctionRoots :=
  heckeLFunctionRoots_of hHK hGG hEul hFin hBase (zetaRationalityFunctionalEquation_of hD1 hBase hFin) hD1

end FunctionFieldLFunctionRoots
end G
end PadicSections
