import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.ContinuationRootBounds
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWeylFormula
def EvCont9b : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Lf.LocalMeanWithTestPolynomial → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootBd →
  ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.EvContB T gc g R n O κ Tw S M r
end ArtinGalois.AutomorphicHeckeAnalysis.LocalContinuationWeylFormula
