import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.LinearCharacter
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.BaseCase

namespace PadicSections
namespace G

open Module

theorem character_sub_eq_linear_character {Γ : Type} [Group Γ] [Fintype Γ] (N : ℕ) :
    ∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (ρ₁ : Representation ℂ Γ V₁) (ρ₂ : Representation ℂ Γ V₂),
      finrank ℂ V₁ + finrank ℂ V₂ = N →
      ∑ g, (ρ₁.character g - ρ₂.character g) * (ρ₁.character g⁻¹ - ρ₂.character g⁻¹) =
        (Nat.card Γ : ℂ) →
      ρ₁.character 1 - ρ₂.character 1 = 1 →
      ∃ χ : Γ →* ℂˣ, ∀ g, ρ₁.character g - ρ₂.character g = (χ g : ℂ) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V₁ V₂ _ _ _ _ _ _ ρ₁ ρ₂ hN hn h1
  by_cases h0 : ∀ f : Representation.IntertwiningMap ρ₁ ρ₂, f = 0
  · obtain ⟨d2, d1⟩ := finrank_eq_of_character_sub_norm_one ρ₁ ρ₂ h0 hn h1
    obtain ⟨χ, hχ⟩ := char_linear ρ₁ d1
    have hV2 : Subsingleton V₂ := Module.finrank_zero_iff.mp d2
    refine ⟨χ, fun g => ?_⟩
    have : ρ₂.character g = 0 := by
      unfold Representation.character
      rw [Subsingleton.elim (ρ₂ g) 0, map_zero]
    rw [this, sub_zero, hχ]
  · push Not at h0
    obtain ⟨f, hf⟩ := h0
    have hK : ∀ g, LinearMap.ker f.toLinearMap ≤ (LinearMap.ker f.toLinearMap).comap (ρ₁ g) := by
      intro g v hv
      simp only [Submodule.mem_comap, LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply] at hv ⊢
      rw [Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ f g v, hv, map_zero]
    have hR : ∀ g, LinearMap.range f.toLinearMap ≤
        (LinearMap.range f.toLinearMap).comap (ρ₂ g) := by
      intro g w hw
      obtain ⟨v, rfl⟩ := hw
      exact ⟨ρ₁ g v, by simp only [Representation.IntertwiningMap.toLinearMap_apply]; exact Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ f g v⟩
    set ρ₁' := ρ₁.subrepresentation _ hK
    set ρ₂' := ρ₂.quotient _ hR
    have hch : ∀ g, ρ₁'.character g - ρ₂'.character g = ρ₁.character g - ρ₂.character g := by
      intro g
      have a := character_eq_subrepresentation_add_quotient ρ₁ _ hK g
      have b := character_eq_subrepresentation_add_quotient ρ₂ _ hR g
      have c := char_quot_ker ρ₁ ρ₂ f hK hR g
      linear_combination b - a - c
    have e1 := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    have e2 := Submodule.finrank_quotient_add_finrank (LinearMap.range f.toLinearMap)
    have hpos : 0 < finrank ℂ (LinearMap.range f.toLinearMap) := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h
      exact hf (Representation.IntertwiningMap.ext h)
    obtain ⟨χ, hχ⟩ := ih _ (by omega) _ _ ρ₁' ρ₂' rfl (by simp_rw [hch]; exact hn)
      (by rw [hch]; exact h1)
    exact ⟨χ, fun g => by rw [← hch]; exact hχ g⟩

end G
end PadicSections
