import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.FormOfCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.CharacterOfForm
set_option autoImplicit false

theorem ArtinGalois.ComparisonReductions.classFieldTheoryOfLocalGlobal_holds : ArtinGalois.ComparisonReductions.ClassFieldTheoryOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.ClassFieldTheoryOfLocalGlobal ArtinGalois.LocalConstantInductionReductions.ClassFieldTheoryOfLocalConstants
  intro hL2 _ hLent _ F _
  exact ⟨fun ρ hρ => ArtinGaloisProofs.ClassFieldTheoryCharacters.part1 hL2 hLent ρ hρ, fun f m hn hm hp => ArtinGaloisProofs.ClassFieldTheoryCharacters.part2 hL2 hLent f m hn hm hp⟩
