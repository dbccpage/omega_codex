import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.UniquenessStatements

set_option autoImplicit false

theorem ArtinAllFieldsProofs.SatoTateObjects.artinReciprocityReduction_holds : ArtinAllFieldsProofs.SatoTateObjects.ArtinReciprocityReduction := by
  unfold ArtinAllFieldsProofs.SatoTateObjects.ArtinReciprocityReduction
  intro hU hL hR K _ art hart P hP v i hov hover hind w g hg himg
  obtain ⟨b, hb, hbw⟩ := hR K P hP v i hov hover hind
  obtain ⟨hg', e⟩ := hbw w g hg himg
  refine ⟨hg', ?_⟩
  rw [hU (LocalCorrespondence.lf v) (art (LocalCorrespondence.lf v)) b (hL K v) (hart (LocalCorrespondence.lf v)) hb]
  exact e
