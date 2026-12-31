import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.CyclotomicCharacter

set_option autoImplicit false

theorem ArtinGalois.BNodes21.cycPlus_holds : ArtinGalois.BNodes21.CycPlus := by
  unfold ArtinGalois.BNodes21.CycPlus
  intro p _ a _ _
  obtain ⟨κ, h1, h2, h3, h4⟩ := ArtinGaloisProofs.CyclotomicCharacterInvariantHom.main p a
  exact ⟨κ, fun x _ y _ => h1 x y, h2.continuousOn, h3, fun c _ h _ => h4 c h⟩
