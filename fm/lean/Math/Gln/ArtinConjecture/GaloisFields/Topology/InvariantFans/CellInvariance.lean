import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TFanR
open Classical Pointwise ArtinGalois.TFan Filter Topology

theorem cellsInv_holds : ArtinGalois.TFanR.CellsInv := by
  unfold ArtinGalois.TFanR.CellsInv
  intro E _ _ Ω S G _ act hΩ hS γ F hF
  obtain ⟨hne, ℓ, hpos, heq⟩ := hF
  refine ⟨hne.image _, ℓ.comp (act γ⁻¹ : E →L[ℝ] E), ?_, ?_⟩
  · intro x hx hx0
    refine hpos _ ?_ ?_
    · exact map_mem_closure (act γ⁻¹).continuous hx (fun y hy => hΩ γ⁻¹ y hy)
    · simpa using hx0
  · have hinv : ∀ x, act γ⁻¹ (act γ x) = x := by
      intro x
      show (act γ⁻¹ * act γ) x = x
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have hinv' : ∀ x, act γ (act γ⁻¹ x) = x := by
      intro x
      show (act γ * act γ⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hSm : ∀ x, act γ x ∈ S ↔ x ∈ S := by
      intro x
      constructor
      · intro h
        have : act γ⁻¹ (act γ x) ∈ (act γ⁻¹ : E → E) '' S := ⟨_, h, rfl⟩
        rwa [hS γ⁻¹, hinv] at this
      · intro h
        rw [← hS γ]; exact ⟨x, h, rfl⟩
    rw [Finset.coe_image]
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [heq] at hu
      refine ⟨(hSm u).2 hu.1, fun t ht => ?_⟩
      have ht' : act γ⁻¹ t ∈ S := (hSm _).1 (by rw [hinv']; exact ht)
      show ℓ (act γ⁻¹ (act γ u)) ≤ ℓ (act γ⁻¹ t)
      rw [hinv]; exact hu.2 _ ht'
    · rintro ⟨hs, hmin⟩
      refine ⟨act γ⁻¹ s, ?_, hinv' s⟩
      rw [heq]
      refine ⟨(hSm _).1 (by rw [hinv']; exact hs), fun t ht => ?_⟩
      have h2 : ℓ (act γ⁻¹ s) ≤ ℓ (act γ⁻¹ (act γ t)) := hmin _ ((hSm t).2 ht)
      rwa [hinv] at h2

end ArtinGalois.TFanR
