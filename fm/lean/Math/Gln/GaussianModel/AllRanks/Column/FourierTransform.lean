import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals

noncomputable section
namespace Grand.Test
open 𝔸 Matrix

variable {n : ℕ} [HasField n] {κ E : Type} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
def fieldFourierTransform : Test (Fin n × κ) E →ₗ[ℂ] Test (Fin n × κ) E :=
  ⟨⟨fun Ψ => slide (twist n) 1 (transform Ψ), by simp⟩, fun c Ψ => by simp only [map_smul]; rfl⟩

theorem fieldFourierTransform_eq [DecidableEq κ] (Ψ : Test (Fin n × κ) E) : fieldFourierTransform Ψ = slide (twist n) 1 (transform Ψ) := by
  obtain rfl : ‹DecidableEq κ› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  rfl

attribute [irreducible] fieldFourierTransform

theorem mat_fieldFourierTransform (Ψ : Test (Fin n × κ) E) (X) : (fieldFourierTransform Ψ).mat X = (transform Ψ).mat ((twist n).1 * X) := by
  classical
  rw [fieldFourierTransform_eq, mat_slide, Units.val_one, Matrix.mul_one]

theorem mat_transform (Ψ : Test (Fin n × κ) E) (X) : (transform Ψ).mat X = (fieldFourierTransform Ψ).mat ((twist n).1 * X) := by
  rw [mat_fieldFourierTransform, ← Matrix.mul_assoc, val_twistIn_mul_self, Matrix.one_mul]

end Grand.Test
