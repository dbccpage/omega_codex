import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.ScalarInclusion
set_option autoImplicit false
open ArtinGalois.JG

theorem ArtinGalois.FrobeniusProjector.frobeniusPolynomialProjector_holds : ArtinGalois.FrobeniusProjector.ProjectorPolynomialInFrobenius := by
  unfold ArtinGalois.FrobeniusProjector.ProjectorPolynomialInFrobenius
  intro U V _
  unfold ArtinGalois.JG.Jets
  intro A _ _ _ _ π _ ρ hρ _ hRed i
  exact ArtinGaloisProofs.ProjectorPolynomial.projB_at U V π ρ hρ hRed i
