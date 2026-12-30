import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

variable {M N Ω : Type} [AddCommGroup M] [AddCommGroup N] [Field Ω]

theorem isQuadraticUnitsFunction_mul {Q₁ Q₂ : M → Ωˣ} (h₁ : IsQuadraticUnitsFunction Q₁) (h₂ : IsQuadraticUnitsFunction Q₂) : IsQuadraticUnitsFunction fun m => Q₁ m * Q₂ m := by
  intro x a b c
  dsimp only
  have e₁ := h₁ x a b c
  have e₂ := h₂ x a b c
  calc _ = (Q₁ (x + a + b + c) * Q₁ (x + a) * Q₁ (x + b) * Q₁ (x + c)) *
        (Q₂ (x + a + b + c) * Q₂ (x + a) * Q₂ (x + b) * Q₂ (x + c)) := by ac_rfl
    _ = (Q₁ (x + a + b) * Q₁ (x + a + c) * Q₁ (x + b + c) * Q₁ x) *
        (Q₂ (x + a + b) * Q₂ (x + a + c) * Q₂ (x + b + c) * Q₂ x) := by rw [e₁, e₂]
    _ = _ := by ac_rfl

theorem isQuadraticUnitsFunction_inv {Q : M → Ωˣ} (h : IsQuadraticUnitsFunction Q) : IsQuadraticUnitsFunction fun m => (Q m)⁻¹ := by
  intro x a b c
  have e := h x a b c
  simp only [← mul_inv]
  rw [e]

theorem isQuadraticUnitsFunction_comp_affine {Q : N → Ωˣ} (h : IsQuadraticUnitsFunction Q) (f : M →+ N) (x₀ : N) :
    IsQuadraticUnitsFunction fun m => Q (x₀ + f m) := by
  intro x a b c
  have e := h (x₀ + f x) (f a) (f b) (f c)
  simpa only [map_add, add_assoc] using e

theorem isQuadraticUnitsFunction_of_polarization (φ : M → Ωˣ) (B : M → M → Ωˣ)
    (hl : ∀ u u' w, B (u + u') w = B u w * B u' w)
    (hφ : ∀ u w, φ (u + w) = φ u * φ w * B u w) : IsQuadraticUnitsFunction φ := by
  intro x a b c
  simp only [hφ, hl]
  ac_rfl

theorem isQuadraticUnitsFunction_addMonoidHom (f : M →+ Additive Ωˣ) : IsQuadraticUnitsFunction fun m => Additive.toMul (f m) := by
  refine isQuadraticUnitsFunction_of_polarization _ (fun _ _ => 1) (fun _ _ _ => by simp) ?_
  intro u w
  simp [map_add, toMul_add]

theorem isQuadraticUnitsFunction_const (u : Ωˣ) : IsQuadraticUnitsFunction fun _ : M => u := by
  intro x a b c
  rfl

end PadicSections.G.ThetaVarieties
