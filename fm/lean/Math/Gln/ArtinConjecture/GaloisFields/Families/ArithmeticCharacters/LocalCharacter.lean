import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.UnitEmbedding
set_option autoImplicit false

theorem ArtinGalois.Fam.ArithmeticCharacterExtension.pLoc_holds : ArtinGalois.Fam.ArithmeticCharacterExtension.CharacterWithExponentExists := by
  unfold ArtinGalois.Fam.ArithmeticCharacterExtension.CharacterWithExponentExists
  intro B D τ0 v0 hv0 hI
  exact ArtinGaloisProofs.LocalArithmeticCharacter.exists_mu ⟨v0, hv0⟩ hI
