import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.SeparatingCombination
set_option autoImplicit false

theorem ArtinGalois.Fam.F12_three.separationAboveOriginTheorem_holds : ArtinGalois.Fam.F12_three.SeparationAboveOriginTheorem := by
  unfold ArtinGalois.Fam.F12_three.SeparationAboveOriginTheorem
  intro _ hUp _ hO hS _ _ hR _ _ _ h10 B D c A 𝔊 φ0 𝓕 _ hseed u
  exact ArtinGaloisProofs.JointCharacterSeparation.sep_core hUp hO hS hR 𝓕 (((h10 B D A c φ0 hseed).2 𝔊 𝓕.can).2 𝓕).1 u
