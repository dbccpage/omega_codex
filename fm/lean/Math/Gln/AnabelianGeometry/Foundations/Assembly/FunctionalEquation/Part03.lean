import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Tau
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem functionalEquationOfRepresentation_of_artin_of_gaussSum (h1 : TwistedLFunctionPolynomial) (hArt : ArtinInducedLFunctionRoots) (h3 : RootProductEqEpsilonSq) (hGG : GaussSumInverseCharacterProduct) : FunctionalEquationOfRepresentation :=
  functionalEquationOfRepresentation_of_detSqrt_of_traceSq determinantSqrtExists_holds bTau_holds h1 hArt h3 hGG

end FunctionFieldLFunctionRoots
end G
end PadicSections
