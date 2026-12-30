import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PoleOrders

noncomputable section

namespace PadicSections.G.CartierInjectivityTransport

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport PadicSections.G.PoleOrderTransport

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {C C₁ : Cv k Ω}
  (Θ : C.F ≃+* C₁.F) (τ : Ω ≃+* Ω) (hΘ : ∀ ω, Θ (algebraMap Ω C.F ω) = algebraMap Ω C₁.F (τ ω))
  (Δ : CoordinateDerivation₂ C) (Δ₁ : CoordinateDerivation₂ C₁) (u : C₁.F) (hu : u ≠ 0) (hrel : ∀ h, Δ₁.dr (Θ h) = u * Θ (Δ.dr h))

include hu hrel in
theorem omega_compatibility (X : C.Dv) (h : C.F) : h ∈ Δ.FormsWithBoundedPoles X ↔ u * Θ h ∈ Δ₁.FormsWithBoundedPoles (dm Θ τ hΘ X) := by
  unfold CoordinateDerivation₂.FormsWithBoundedPoles
  rw [mem_riemannRochSpace_iff_inL, mem_riemannRochSpace_iff_inL]
  constructor
  · intro H W s hs
    obtain ⟨V, rfl⟩ := (hq Θ τ hΘ).surjective W
    obtain ⟨t, rfl⟩ := Θ.surjective s
    have ht : IsUnif V t := (unif_iff Θ τ hΘ V t).2 hs
    have := (pole_order_bound_twist_iff Θ τ hΘ Δ Δ₁ u hu hrel V t ht h (X V)).1 (by
      have := H V t ht; rwa [Finsupp.add_apply] at this)
    rw [Finsupp.add_apply, divisorMap_apply, Equiv.symm_apply_apply]
    exact this
  · intro H V t ht
    have := (pole_order_bound_twist_iff Θ τ hΘ Δ Δ₁ u hu hrel V t ht h (X V)).2 (by
      have := H _ _ ((unif_iff Θ τ hΘ V t).1 ht)
      rwa [Finsupp.add_apply, divisorMap_apply, Equiv.symm_apply_apply] at this)
    rwa [Finsupp.add_apply]

include hu hrel in
theorem orT (p : ℕ)
    (hadd : ∀ a b, Δ.CartierOperator p (a + b) = Δ.CartierOperator p a + Δ.CartierOperator p b)
    (hker : ∀ h, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f)
    (hadd₁ : ∀ a b, Δ₁.CartierOperator p (a + b) = Δ₁.CartierOperator p a + Δ₁.CartierOperator p b)
    (hker₁ : ∀ h, Δ₁.CartierOperator p h = 0 ↔ ∃ f, h = Δ₁.dr f) (X : C.Dv) :
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles X : Set C.F) ↔ Set.InjOn (Δ₁.CartierOperator p) (Δ₁.FormsWithBoundedPoles (dm Θ τ hΘ X) : Set C₁.F) := by
  rw [injOn_iff _ hadd _ _ hker, injOn_iff _ hadd₁ _ _ hker₁]
  constructor
  · intro H h₁ hh₁ ⟨g, hg⟩
    have e : u * Θ (Θ.symm (u⁻¹ * h₁)) = h₁ := by
      rw [RingEquiv.apply_symm_apply, mul_inv_cancel_left₀ hu]
    have hm : Θ.symm (u⁻¹ * h₁) ∈ Δ.FormsWithBoundedPoles X := (omega_compatibility Θ τ hΘ Δ Δ₁ u hu hrel X _).2 (by rw [e]; exact hh₁)
    have hx : ∃ f, Θ.symm (u⁻¹ * h₁) = Δ.dr f := by
      refine ⟨Θ.symm g, ?_⟩
      apply Θ.injective
      apply mul_left_cancel₀ hu
      rw [e, hg, ← hrel, RingEquiv.apply_symm_apply]
    have := H _ hm hx
    rw [← e, this, map_zero, mul_zero]
  · intro H h hh ⟨f, hf⟩
    have hm := (omega_compatibility Θ τ hΘ Δ Δ₁ u hu hrel X h).1 hh
    have := H _ hm ⟨Θ f, by rw [hrel, hf]⟩
    have h2 : Θ h = 0 := (mul_eq_zero.1 this).resolve_left hu
    exact Θ.injective (h2.trans (map_zero _).symm)

end PadicSections.G.CartierInjectivityTransport
