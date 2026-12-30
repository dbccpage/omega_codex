import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part03
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.Count
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.ConstantField
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.OfResidueNorm
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.LimitExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Reduction
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.PowerTraceBound
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.Main
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.PoleChebotarev.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeLFunctionRoots_of_BGG (hGG : GaussSumInverseCharacterProduct) : HeckeLFunctionRoots :=
  heckeLFunctionRoots_of_deg1 (heckeFunctionalEquationCoeff_of_base_of_finiteness base_holds functionFieldDivisorFiniteness_holds) hGG (eulerProduct_over_places_of_logDeriv eul_holds) functionFieldDivisorFiniteness_holds base_holds
    (existsDivisorDegreeOne_of base_holds)

theorem functionalEquationOfRepresentation_of_mackey_of_normResidue (hX : LratX) (hCF : HeckeCharacterHasGaloisCharacter) (hGG : GaussSumInverseCharacterProduct) (hRD : GaloisCharacterReciprocity) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback)
    (hNm : NormResidueCongruence) (hMack : MackeyFormulaAtFrobeniusPowers) (hRes : UniformRootExponentNearOne) (hLC : ClassFunctionTraceLimitOfRoots) : FunctionalEquationOfRepresentation :=
  functionalEquationOfRepresentation_of_artin_of_gaussSum (twistedLFunctionPolynomial_of_rationality_of_chebotarev hX poleCheb_holds hCF (heckeLFunctionRoots_of_BGG hGG) (eulerProduct_over_places_of_logDeriv eul_holds))
    (artinInducedLFunctionRoots_of_leaves (heckeLFunctionRoots_of_BGG hGG) (bId_of base_holds) hRD functionFieldDivisorFiniteness_holds hSourceGaloisDataForLargePrimes (conductorOfNormPullback_of hNm)
      sumResidueDegreesEqIndex_holds PadicSections.G.constantFieldCardOfExtension_holds hMack (localSumRatio_rootOfUnity_of_normResidue hNm))
    (rootProductEqEpsilonSq_of_traceLimits hRes hLC (traceDifferenceLimitZero_holds functionFieldDivisorFiniteness_holds tracePrimePowerNearTwo_holds)) hGG

end FunctionFieldLFunctionRoots
end G
end PadicSections
