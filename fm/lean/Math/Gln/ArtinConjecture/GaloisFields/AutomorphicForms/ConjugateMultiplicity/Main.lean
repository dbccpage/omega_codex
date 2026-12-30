import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConjugateMultiplicity.ConjugateSum
set_option autoImplicit false

theorem ArtinGalois.CharacterRestrictionTraces.conjMultN_holds : ArtinGalois.CharacterRestrictionTraces.ConjMultN := by
  unfold ArtinGalois.CharacterRestrictionTraces.ConjMultN
  exact fun _ hM hO => ArtinGaloisProofs.conjMult.main hM hO
