import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem functionalEquationOfRepresentation_of_detSqrt_of_traceSq (hSq : DeterminantSqrtExists) (hTau : FrobeniusNormalisedTraceSq) (h1 : TwistedLFunctionPolynomial) (hArt : ArtinInducedLFunctionRoots) (h3 : RootProductEqEpsilonSq)
    (hGG : GaussSumInverseCharacterProduct) : FunctionalEquationOfRepresentation :=
  bOut_of_open hSq hTau h1 (rootDuality_of_artinInducedLFunctionRoots hArt) h3 hGG eul_holds functionFieldDivisorFiniteness_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
