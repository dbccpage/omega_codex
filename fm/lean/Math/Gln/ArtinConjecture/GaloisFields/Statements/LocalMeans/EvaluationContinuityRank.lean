import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.EvaluationContinuity
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWithRank
def EvCont9c : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Lf.LocalMeanWithTestPolynomial → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.AsaiFamilyMasses.SatakeBoundAndDual → ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootBd →
  ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.EvContB T gc g R n O κ Tw S M r
end ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWithRank
