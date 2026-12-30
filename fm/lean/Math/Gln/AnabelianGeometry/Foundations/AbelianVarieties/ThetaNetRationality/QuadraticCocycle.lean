import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

variable {M G D Ω : Type} [AddCommGroup M] [AddCommGroup G] [AddCommGroup D] [Field Ω]

theorem quasiPeriodicity_factor_add (ι : G →+ D) (dd : D → Ω) (c : G → Ωˣ) (χ : G →+ D →+ Additive Ωˣ)
    (h : ∀ X y, dd (X + ι y) = (c y : Ω) * ((Additive.toMul (χ y X) : Ωˣ) : Ω) * dd X)
    (X₀ : D) (h₀ : dd X₀ ≠ 0) (y y' : G) :
    c (y + y') = c y * c y' * Additive.toMul (χ y' (ι y)) := by
  have e₁ := h X₀ (y + y')
  have e₂ := h (X₀ + ι y) y'
  have e₃ := h X₀ y
  rw [map_add ι, ← add_assoc, e₂, e₃] at e₁
  simp only [map_add, AddMonoidHom.add_apply, toMul_add, Units.val_mul] at e₁
  have hA : ((Additive.toMul (χ y X₀) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  have hB : ((Additive.toMul (χ y' X₀) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  ext
  simp only [Units.val_mul]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h₀ hA) hB)
  linear_combination (-1 : Ω) * e₁

theorem isQuadraticUnitsFunction_units_map {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (f : Ω →* Ω) : IsQuadraticUnitsFunction fun m => Units.map f (Q m) := by
  intro x a b c
  have e := congrArg (Units.map f) (hQ x a b c)
  simpa only [map_mul] using e

end PadicSections.G.ThetaVarieties
