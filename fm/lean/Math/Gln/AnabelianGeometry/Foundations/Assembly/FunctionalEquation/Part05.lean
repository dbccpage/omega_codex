import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionalEquation.Part04
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.InverseProduct
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.WithArtinSchreierCount
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FromTowerAndCount
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.FromPlacesAndOrder
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAbove.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.SquareRoots.Main
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.Part06

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem functionalEquationOfRepresentation_of_counts_of_mackey (hXc : FixedPlaceTraceCount) (hRD : GaloisCharacterReciprocity) (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) (hMack : MackeyFormulaAtFrobeniusPowers)
    (hB : TameCharacterCount) (h1 : ArtinSchreierClassesFiniteTorsion) (h2 : OrderPHeckeCountBoundSep) (hR : UnramifiedClassesInSepConstExt) : FunctionalEquationOfRepresentation := by
  have hHKr : HeckeLFunctionRoots := heckeLFunctionRoots_of_BGG gaussSumInverseCharacterProduct_holds
  have hCF : HeckeCharacterHasGaloisCharacter := heckeCharacterHasGaloisCharacter_of_artinSchreier (bId_of base_holds) hRD hHKr (weilDifferentialExists_holds base_holds) functionFieldDivisorFiniteness_holds hB
    cFDBigSL_holds hSourceGaloisDataForLargePrimes h1 h2 hR
  have hArt : ArtinInducedLFunctionRoots := artinInducedLFunctionRoots_of_leaves hHKr (bId_of base_holds) hRD functionFieldDivisorFiniteness_holds hSourceGaloisDataForLargePrimes
    (conductorOfNormPullback_of normResidueCongruence_holds) sumResidueDegreesEqIndex_holds PadicSections.G.constantFieldCardOfExtension_holds hMack (localSumRatio_rootOfUnity_of_normResidue normResidueCongruence_holds)
  exact functionalEquationOfRepresentation_of_artin_of_gaussSum
    (twistedLFunctionPolynomial_of_rationality_of_chebotarev (twistedLRational_of_setup_count (existsTowerSetup_of2 PadicSections.G.placesOverFiniteNonempty_holds PadicSections.G.existsIntegralOrder_holds) hXc)
      poleCheb_holds hCF hHKr (eulerProduct_over_places_of_logDeriv eul_holds))
    hArt (rootProductEqEpsilonSq_of_uniformRootExponentNearOne functionFieldDivisorFiniteness_holds (uniformRootExponentNearOne_of functionFieldDivisorFiniteness_holds hArt hHKr)) gaussSumInverseCharacterProduct_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
