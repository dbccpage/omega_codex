import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
set_option autoImplicit false
noncomputable section
theorem ArtinGalois.PrincipalSeriesJacquet.pSCompOf_holds : ArtinGalois.PrincipalSeriesJacquet.CompositionCountOfFiniteLength := by
  unfold ArtinGalois.PrincipalSeriesJacquet.CompositionCountOfFiniteLength
  intro hS hL hC hA hF x n C
  obtain ⟨m, τ, hc⟩ := hL x n C
  refine ⟨m, τ, hc, fun i c ϖ χ hi hc1 hχ A B hp => ?_⟩
  have h := hS x n C
  rw [hA x n C m τ hc h i c ϖ χ hi hc1 hχ A B hp (hF x n C h i c ϖ χ hi hc1 hχ A B)]
  exact hC x n C h i c ϖ χ hi hc1 hχ A B hp
