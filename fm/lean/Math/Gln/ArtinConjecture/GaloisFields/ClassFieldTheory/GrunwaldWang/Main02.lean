import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.TotallyRamifiedCyclic
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.grunwaldWang_holds : ArtinGalois.ReciprocityTheoremAssembly.GrunwaldWangSplitAboveP := by
  intro hin p _ _ F hFfix u hu n hdiv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ArtinGaloisProofs.GrunwaldWangCharacter.grunwaldWang_exists_totallyRamified_split_zero u
  · exact ArtinGaloisProofs.GrunwaldWangCharacter.grunwaldWang_exists_totallyRamified_split_pos hin hFfix hu hn hdiv
