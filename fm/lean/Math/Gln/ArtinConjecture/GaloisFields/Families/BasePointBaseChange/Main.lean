import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.SatakePowers
set_option autoImplicit false

theorem ArtinGaloisProofs.FamilyBaseChangeExistence.pSeedBC_holds : ArtinGaloisProofs.FamilyBaseChangeExistence.PSeedBC := by
  unfold ArtinGaloisProofs.FamilyBaseChangeExistence.PSeedBC
  intro _ B Δ D D' A A' L c φ φ' _ _ _ _ hF hg hg' hs hs'
  exact ArtinGaloisProofs.SeedInducedCharpoly.bc hF Δ L hg hg' hs hs'
