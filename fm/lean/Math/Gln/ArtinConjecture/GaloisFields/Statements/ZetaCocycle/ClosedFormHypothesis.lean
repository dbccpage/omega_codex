import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.CocycleHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaDerivativeDecay
set_option autoImplicit false
namespace ArtinGalois.ZA
def OmC : Prop := ArtinGalois.Z.OmN ∧ ArtinGalois.QuotientStokesForms.QuotientStokesVanishing ∧ ArtinGalois.QuotientStokesForms.OmegaIntegrandAlternating ∧ ArtinGalois.QuotientStokesForms.OmegaIntegrableSmooth ∧ ArtinGalois.OmegaClosedThetaDecay.ThD
end ArtinGalois.ZA
