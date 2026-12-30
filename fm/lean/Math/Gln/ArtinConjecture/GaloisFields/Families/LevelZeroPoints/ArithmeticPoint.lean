import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.ArithmeticEmbedding
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem h9LvlN_holds : ArtinGalois.Fam.H9LvlN := by
  intro _ h52 B D c W0 C hok hC χ y hδ _ hy
  obtain ⟨fS, hS, -⟩ := id hy
  obtain ⟨f0, hf⟩ := ArtinGaloisProofs.ArithmeticCharacterValues.exists_f0 χ hδ hS
  obtain ⟨ι, hι⟩ := ArtinGaloisProofs.ArithmeticCharacterValues.main h52 W0 hok C hC χ f0 y hδ hf hy D.β
  exact ⟨f0, ι, hf, hι⟩

end ArtinGalois.Fam
