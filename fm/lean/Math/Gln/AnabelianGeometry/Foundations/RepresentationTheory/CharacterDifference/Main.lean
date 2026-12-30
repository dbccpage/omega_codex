import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.Statement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.MatrixRepresentation

namespace PadicSections
namespace G

theorem unimodularCharacterDifference_holds : UnimodularCharacterDifference := by
  intro Γ _ _ n₁ n₂ r₁ r₂ Th hTh hnorm h1
  have := Fintype.ofFinite Γ
  have hc : ∀ g, Th g = (ColumnVectorRep r₁).character g - (ColumnVectorRep r₂).character g := fun g => by
    rw [hTh, columnVectorRep_char, columnVectorRep_char]
  have hinv : ∀ g, Th g⁻¹ = star (Th g) := fun g => by
    rw [hTh, hTh, trace_map_inv_eq_star_trace, trace_map_inv_eq_star_trace, star_sub]
  have hone : ∀ g, Th g * star (Th g) = 1 := fun g => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hn : ∑ g, ((ColumnVectorRep r₁).character g - (ColumnVectorRep r₂).character g) *
      ((ColumnVectorRep r₁).character g⁻¹ - (ColumnVectorRep r₂).character g⁻¹) = (Nat.card Γ : ℂ) := by
    simp_rw [← hc, hinv, hone]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := character_sub_eq_linear_character _ _ _ (ColumnVectorRep r₁) (ColumnVectorRep r₂) rfl hn
    (by rw [← hc]; exact h1)
  exact ⟨χ, fun g => by rw [hc]; exact hχ g⟩

end G
end PadicSections
