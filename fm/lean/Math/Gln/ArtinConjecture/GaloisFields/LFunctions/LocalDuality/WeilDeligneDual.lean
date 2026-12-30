import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LocalDuality
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Complements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
set_option autoImplicit false
open NumberField Filter

namespace ArtinGaloisProofs.LocalDualCompatibility

theorem wd_dual_iso {x : LocalCorrespondence.LF} {n : ℕ} {V U U' : LocalCorrespondence.WD x n} (h : V.IsDual U) (hi : U.Iso U') : V.IsDual U' := by
  obtain ⟨B, hB1, hB2⟩ := h
  obtain ⟨X, hX1, hX2⟩ := hi
  have key : ∀ A A' : LocalCorrespondence.Mat n, A' * X.val = X.val * A → (X⁻¹).val * A' = A * (X⁻¹).val := by
    intro A A' hA
    calc (X⁻¹).val * A' = (X⁻¹).val * A' * (X.val * (X⁻¹).val) := by rw [Units.mul_inv, mul_one]
      _ = (X⁻¹).val * (A' * X.val) * (X⁻¹).val := by simp only [mul_assoc]
      _ = (X⁻¹).val * (X.val * A) * (X⁻¹).val := by rw [hA]
      _ = ((X⁻¹).val * X.val) * A * (X⁻¹).val := by simp only [mul_assoc]
      _ = A * (X⁻¹).val := by rw [Units.inv_mul, one_mul]
  refine ⟨B * X⁻¹, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hB1, neg_mul, mul_assoc, mul_assoc, key _ _ hX1]
  · rw [Units.val_mul, mul_assoc, mul_assoc, key _ _ (hX2 w), ← mul_assoc, ← mul_assoc, hB2]

end ArtinGaloisProofs.LocalDualCompatibility
