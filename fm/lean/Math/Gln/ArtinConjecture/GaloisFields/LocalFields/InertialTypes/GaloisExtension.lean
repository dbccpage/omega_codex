import Gln.ArtinConjecture.GaloisFields.LocalFields.InertialTypes.NormalExtension
set_option autoImplicit false

theorem ArtinGalois.InertialFinitenessGaloisExt.galExt_holds : ArtinGalois.InertialFinitenessGaloisExt.GalExt := by
  unfold ArtinGalois.InertialFinitenessGaloisExt.GalExt
  intro x y₀ j₀ L hL
  exact ArtinGaloisProofs.galExt.main x y₀ j₀ L hL
