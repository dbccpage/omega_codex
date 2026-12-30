import Gln.ArtinConjecture.GaloisFields.FieldTheory.Embeddings.GaloisTransitivity
set_option autoImplicit false

theorem ArtinGalois.CharacterRestrictionTraces.embConj_holds : ArtinGalois.CharacterRestrictionTraces.EmbConj := by
  unfold ArtinGalois.CharacterRestrictionTraces.EmbConj
  intro F _ u i i' h h'
  exact ArtinGaloisProofs.embConj.conj F i i' fun a => (h' a).trans (h a).symm
