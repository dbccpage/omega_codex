import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness

set_option autoImplicit false

theorem ArtinGalois.Data.slopesRes_holds : ArtinGalois.Data.SlopesRes := by
  unfold ArtinGalois.Data.SlopesRes
  rintro p hp n H H' U s hle ho ⟨r, N, h, hs⟩
  have h' := ((PadicHodge.local_admissibility_laws p).res n H H' U U 1 1 ho (fun g hg => by simpa using hle hg)
    (fun g hg => by simp)).2.2.2.2 r N h
  exact ⟨r, N, by simpa using h', fun γ hγ f hf hd => hs γ (hle hγ) f hf hd⟩
