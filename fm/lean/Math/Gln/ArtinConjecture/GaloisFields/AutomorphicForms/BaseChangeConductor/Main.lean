import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeConductor.ConductorBound
set_option autoImplicit false

theorem ArtinGalois.FamilyConductorBounds.bCCondBdF_holds : ArtinGalois.FamilyConductorBounds.BCCondBdF := by
  unfold ArtinGalois.FamilyConductorBounds.BCCondBdF
  exact ArtinGaloisProofs.BaseChangeConductorBound.main
