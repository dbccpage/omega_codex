import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.EqualCountDefs

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedPlaceCountEq_of_hurwitzFixedPlacesOfElement (hH : HurwitzFixedPlacesOfElement) (hE : FixedFieldHasGenus) :
    FixedPlacesCountEqOfGroupIso := by
  intro l a a' hl K F E K' F' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlK hlK' hF hF' ha ha' φ hφ σ hσ
  have hσ' : φ σ ≠ 1 := fun h => hσ (by simpa using congrArg φ.symm h)
  obtain ⟨g₁, h₁⟩ := hE K F E hF (Subgroup.zpowers σ)
  obtain ⟨g₂, h₂⟩ := hE K F E hF (Subgroup.zpowers (σ ^ l))
  have m₁ : (Subgroup.zpowers σ).map φ.toMonoidHom = Subgroup.zpowers (φ σ) := by
    rw [MonoidHom.map_zpowers]; rfl
  have m₂ : (Subgroup.zpowers (σ ^ l)).map φ.toMonoidHom = Subgroup.zpowers (φ σ ^ l) := by
    rw [MonoidHom.map_zpowers, map_pow]; rfl
  have h₁' := (hφ _ inferInstance g₁).1 h₁
  have h₂' := (hφ _ inferInstance g₂).1 h₂
  rw [m₁] at h₁'
  rw [m₂] at h₂'
  obtain ⟨hf, e⟩ := hH l a hl K F E hlK hF ha σ hσ g₁ g₂ h₁ h₂
  obtain ⟨-, e'⟩ := hH l a' hl K' F' E' hlK' hF' ha' (φ σ) hσ' g₁ g₂ h₁' h₂'
  refine ⟨hf, ?_⟩
  have hl1 : ((l : ℤ) - 1) ≠ 0 := by
    have := hl.two_le; omega
  have := mul_left_cancel₀ hl1 (e.trans e'.symm)
  exact_mod_cast this

end G
end PadicSections
