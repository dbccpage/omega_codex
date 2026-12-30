import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.CosetRepresentatives
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.Sx
open ArtinGalois.BaseChangeLemmaOfInputs
def SystemExistenceOfNormalisation : Prop := LocalOutsideSplitNormalised → LocalOutsideInertNormalised → CharacterNormalisationSplit → CharacterNormalisationInert → ComplexPlaceCharacterProperties → PsiUnrP → ConjugationOnAdelicComponents → AdelicBoundsOfSplitLocalBounds → AdelicOfLocalInertOutsideS →
  ArtinGalois.AutomorphicHeckeAnalysis.ComparisonMaximalCompact.ComparisonOutsideSplitCompact → LocTestSdP2 → DeepS4 → LocalTestFunctionFinitePlaces → MemberLocalComponents → GFactP → ConjStd → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc → SpanLoc →
  ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → WeylSU → WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → EllPar → SphericalCuspFormTranslate → SupercuspidalFinitenessUniform → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS → In →
  ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → ArtinGalois.AsaiFamilyMasses.AsaiContinuation → ArtinGalois.AutomorphicHeckeAnalysis.L12.SysEx5
end ArtinGalois.AutomorphicHeckeAnalysis.Sx
