import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.DistinctCharacters
set_option autoImplicit false

theorem ArtinGalois.AbelianExtensionCharacters.nStepChars_holds : ArtinGalois.AbelianExtensionCharacters.NStepChars := by
  unfold ArtinGalois.AbelianExtensionCharacters.NStepChars
  intro hM hB hO hAI hR _
  exact ArtinGaloisProofs.CyclicStepCharacters.step hM hB hO hAI hR
