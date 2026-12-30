import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.AllLevels
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.GaloisModelExistenceVariant
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Main
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Reduction
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.TraceOverPoints
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.Powers
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRoots.Main
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FrobeniusPermutation
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ClosedUnitBall
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModel.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Correspondences.Part01
import Gln.AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.Extensionality
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.ReductionCompatibility
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisAction
import Gln.AnabelianGeometry.Foundations.Valuations.Extensions.UnitsInExtension
import Gln.AnabelianGeometry.Foundations.FormalGeometry.FilteredWittModules.Main
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteGeneration.FiniteGeneratingSet

noncomputable section

namespace PadicSections
namespace G
namespace ModelFactsAllLevels

theorem modelsAfterBaseChange'_from (hL : GeoOfTrU.TruncatedWittIsLocalRing) (hB : GeoOfTrT.WordBlockMatrixExpansion) (hBa : GeoOfTrT.Base)
    (hFib : GeoOfTrT.FibPts) (hRd : WittFunctionFieldModel.RdK) (hWE : GeoOfGalS.TruncatedWittRingHomExt) (hSC : GeoOfGalS.FrobeniusLiftCongruence)
    (hAE : GeoOfGalS.ActEx) (hIo : WittFunctionFieldModel.FunctionFieldModelInclusion) (hK : Hzk.DigitWordLemmaGaloisCover) : KummerReductionSourceData.ModelsWithoutBaseChange := by
  have gax := PadicSections.G.GeoOfAxPf.geoofax_holds
  have gtr := PadicSections.G.GeoOfTrG.geooftr_of gax
    (PadicSections.G.GeoOfTrH.trpts_of PadicSections.G.TeichmullerMapPowers.mu0_holds PadicSections.G.TeichmullerRootsOfUnity.mu_holds hB hBa hFib)
    PadicSections.G.FrobeniusPermutationProof.frobPerm_holds PadicSections.G.ClosedUnitBall.wittElementsIntegral_holds hL
  have hino := PadicSections.G.IntegralModelMain.polynomialInGeneratorsOffSupport_holds
  have fh := model_facts_hold
  have gal := PadicSections.G.GeoOfGalG.glue hRd PadicSections.G.CorrespondencesPart01.correspondence_holds hino PadicSections.G.LiftedRingHomExtProof.akext_holds hWE hSC
    PadicSections.G.LiftedPolynomialReduction.reductionOfLiftedPolynomial_holds hAE
  exact ModelConstruction.modelsAfterBaseChange'_of (WittFunctionFieldModel.geometric_model_of_parts fh gax gtr hino)
    (WittFunctionFieldModel.galois_model_of_parts_inclusion fh gax gtr hino PadicSections.G.UnitValuationExtension.unit_valuation_extension gal hIo)
    PadicSections.G.GeoAxPf.geoax_holds PadicSections.G.TeichmullerFiniteGenerators.wkart_holds hK

end ModelFactsAllLevels
end G
end PadicSections
