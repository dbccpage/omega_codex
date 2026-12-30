import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeRelations
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Conductor
import Gln.AnabelianGeometry.Foundations.LFunctions.RankTwoCoefficients.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.ProductOverPlaces
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem bOut_of_open (hSq : DeterminantSqrtExists) (hTau : FrobeniusNormalisedTraceSq) (h1 : TwistedLFunctionPolynomial) (h2 : InverseCharacterReciprocalRoots) (h3 : RootProductEqEpsilonSq) (hGG : GaussSumInverseCharacterProduct)
    (hE : Eul) (hFL : FunctionFieldDivisorFiniteness) : FunctionalEquationOfRepresentation :=
  bOut_of_leaves hSq bLa_holds hTau (bFinOf_of (eulerProduct_over_places_of_logDeriv hE)) h1 h2 h3 hGG bCond_holds hE hFL
    base_holds TrPow_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
