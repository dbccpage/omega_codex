import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ZetaAndSlices
set_option autoImplicit false
open ArtinGalois.Fam (CanP)

theorem ArtinGalois.SlicedFamiliesZeta.slicedFamiliesZeta_holds : ArtinGalois.SlicedFamiliesZeta.CentralCharacterCongruenceOfFamily := by
  unfold ArtinGalois.SlicedFamiliesZeta.CentralCharacterCongruenceOfFamily
  intro _ h
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hs _ _ _ _ ζ hζ s g hg
  exact ((h J D A c φ0 hs).2 𝔊 𝓕.can).2 𝓕 |>.2.2 ζ hζ s g hg
