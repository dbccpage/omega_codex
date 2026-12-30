import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.QuotientStokes
set_option autoImplicit false
open scoped ContDiff
namespace ArtinGalois.QuotientStokesForms
def HolomorphicImpliesSmooth : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (s : Set E) (f : E → ℂ),
  IsOpen s → DifferentiableOn ℂ f s → ContDiffOn ℂ ∞ f s
def BeH : Prop := HolomorphicImpliesSmooth → BeM
def LinearConeReplacementOfHolomorphic : Prop := HolomorphicImpliesSmooth → ArtinGalois.Z.LinearConeReplacementOfFormLemmas
def OmegaIntegrableOfHolomorphic : Prop := HolomorphicImpliesSmooth → OmegaIntegrableSmooth
def OmegaClosedOfHolomorphic : Prop := HolomorphicImpliesSmooth → OmegaClosed
end ArtinGalois.QuotientStokesForms
