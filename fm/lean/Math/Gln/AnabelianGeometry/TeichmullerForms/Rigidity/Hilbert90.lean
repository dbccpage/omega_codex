import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open Topology

theorem exists_coboundary {K E : Type*} [Field K] [Field E] [Algebra K E] [Normal K E]
    (c : (E ≃ₐ[K] E) → E) (hc : ∀ σ τ, c (σ * τ) = σ (c τ) * c σ) (h : ∀ᶠ σ in 𝓝 1, c σ = 1) :
    ∃ b : E, b ≠ 0 ∧ ∀ σ, σ b * c σ = b := by
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff K E _).1 h
  have hlift (φ : L →ₐ[K] E) : ∃ σ : E ≃ₐ[K] E, ∀ y : L, σ y = φ y :=
    ⟨.ofBijective (φ.liftNormal E) (AlgHom.normal_bijective K E E _), φ.liftNormal_commutes E⟩
  choose s hs using hlift
  have hcs (φ : L →ₐ[K] E) (σ : E ≃ₐ[K] E) (hσ : ∀ y : L, φ y = σ y) : c (s φ) = c σ := by
    rw [← mul_inv_cancel_left σ (s φ), hc, show c (σ⁻¹ * s φ) = 1 from hL fun y => by simp [hs, hσ],
      map_one, one_mul]
  obtain ⟨z, hz⟩ : ∃ z : L, ∑ φ, c (s φ) * φ z ≠ 0 := by
    by_contra! hz
    have := Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K L E) (c ∘ s)
      (LinearMap.ext fun z => by simpa using hz z) L.val
    simp [hcs L.val 1 fun _ => rfl, h.self_of_nhds] at this
  refine ⟨_, hz, fun σ => ?_⟩
  rw [map_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (AlgEquiv.arrowCongr .refl σ) _ _ fun φ => ?_
  rw [hcs (AlgEquiv.arrowCongr .refl σ φ) (σ * s φ) fun y => by simp [hs], hc]
  simp [mul_right_comm]

end MainClauses.AnabelianReciprocity.Forms.Rigidity
