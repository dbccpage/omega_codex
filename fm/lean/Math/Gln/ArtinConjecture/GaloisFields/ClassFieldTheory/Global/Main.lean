import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinCharacters.CharacterOfForm
import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
set_option autoImplicit false

theorem ArtinGalois.LocalGlobalCompatibilityInputs.globalClassFieldTheory_holds : ArtinGalois.LocalGlobalCompatibilityInputs.GlobalClassFieldTheory₂ := by
  unfold ArtinGalois.LocalGlobalCompatibilityInputs.GlobalClassFieldTheory₂
  intro F _
  obtain ⟨hLent, hL2, -⟩ := ArtinGalois.EJ.jLent_holds
  exact ⟨fun ρ hρ => ArtinGaloisProofs.ClassFieldTheoryCharacters.part1 hL2 hLent ρ hρ, fun f m hn hm hp => ArtinGaloisProofs.ClassFieldTheoryCharacters.part2 hL2 hLent f m hn hm hp⟩
