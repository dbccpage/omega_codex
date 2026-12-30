import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key10
set_option autoImplicit false
theorem ArtinGalois.AutomorphicHeckeAnalysis.Kd.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Kd.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Kd.J
  intro hD hU
  exact ArtinGaloisProofs.BoundedMeasurableKey.j_of_genEig (ArtinGaloisProofs.BoundedMeasurableKey.genEig_of (ArtinGaloisProofs.BoundedMeasurableKey.kyReg hU) hD)
