import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.SpanImage

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (σ : Ω ≃ Ω) (τ : F ≃+* F)

theorem img_span (hτ : ∀ (a : Ω) (x : F), τ (a • x) = σ a • τ x) (A : Set F) :
    τ '' (Submodule.span Ω A : Set F) = (Submodule.span Ω (τ '' A) : Set F) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
    | zero => simp
    | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul a x _ h => rw [hτ]; exact Submodule.smul_mem _ _ h
  · intro hy
    change y ∈ Submodule.span Ω (τ '' A) at hy
    induction hy using Submodule.span_induction with
    | mem x h =>
        obtain ⟨z, hz, rfl⟩ := h
        exact ⟨z, Submodule.subset_span hz, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero τ⟩
    | add x z _ _ h1 h2 =>
        obtain ⟨x', hx', rfl⟩ := h1
        obtain ⟨z', hz', rfl⟩ := h2
        exact ⟨x' + z', add_mem hx' hz', map_add τ _ _⟩
    | smul a x _ h =>
        obtain ⟨x', hx', rfl⟩ := h
        exact ⟨σ.symm a • x', Submodule.smul_mem _ _ hx', by rw [hτ, Equiv.apply_symm_apply]⟩

theorem img_sub (hτ : ∀ (a : Ω) (x : F), τ (a • x) = σ a • τ x) (P : Submodule Ω F) :
    (Submodule.span Ω (τ '' (P : Set F)) : Set F) = τ '' (P : Set F) := by
  rw [← img_span σ τ hτ, Submodule.span_eq]

theorem img_mul (hτ : ∀ (a : Ω) (x : F), τ (a • x) = σ a • τ x) (P Q : Submodule Ω F) :
    Submodule.span Ω (τ '' ((P * Q : Submodule Ω F) : Set F)) =
      Submodule.span Ω (τ '' (P : Set F)) * Submodule.span Ω (τ '' (Q : Set F)) := by
  rw [Submodule.span_mul_span, Submodule.mul_eq_span_mul_set P Q, img_span σ τ hτ,
    Submodule.span_span]
  congr 1
  exact Set.image_mul (m := τ)

end PadicSections.G.ThetaVarieties.SpanImage
