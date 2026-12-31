import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem autActionOnForms_maps_differentialSpace (q : ℕ) : FormActionMapsSections.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g _ _ _ _ hC σ P hP E ω hω
  have hS := hC.2.1 k F hq hF
  rw [hS] at hω ⊢
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push σ V = W := ⟨_, HPlace.push_inv σ W⟩
  have hu := IsUnif.of_push σ V ht
  obtain ⟨h, rfl, hh⟩ := hω V _ hu
  refine ⟨σ.σ h, ?_, ?_⟩
  · rw [hP.smul, hP.d, RingEquiv.apply_symm_apply]
  · rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff, map_zpow₀, map_zpow₀,
      RingEquiv.symm_apply_apply]
    exact hh

end O
end PadicSections
