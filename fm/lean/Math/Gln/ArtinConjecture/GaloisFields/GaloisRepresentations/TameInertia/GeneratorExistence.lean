import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.TameInertia.CyclicImage
set_option autoImplicit false

theorem ArtinGalois.BNodes34.tameEx_holds : ArtinGalois.BNodes34.TameEx := by
  unfold ArtinGalois.BNodes34.TameEx ArtinGaloisProofs.TameLinkPieces.TameEx
  intro p hp F _ P hP hpP
  obtain ⟨τ, hτ, H⟩ := ArtinGaloisProofs.TameCharacterExistence₂.tame_main p hp.out F P hP hpP
  exact ⟨τ, hτ, fun Δ _ f hf hs ht g hg => H Δ f hf hs ht g hg⟩
