import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedRepresentations.InvariantLinearForm
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.uDualSt_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UDualSt := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.UDualSt
  intro k _ _ w N _ e he σ₁ σ₂ v₁ v₂ h₁ h₂
  exact ArtinGaloisProofs.UnramifiedDualInvolution.dual_of w e he σ₁ σ₂ v₁ v₂ h₁ h₂
