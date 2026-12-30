import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CharacterDifference.TraceSubquotient

namespace PadicSections
namespace G

open Module

theorem character_eq_subrepresentation_add_quotient {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (W : Submodule ℂ V)
    (h : ∀ g, W ≤ W.comap (ρ g)) (g : Γ) :
    ρ.character g = (ρ.subrepresentation W h).character g + (ρ.quotient W h).character g :=
  trace_eq_trace_restrict_add_trace_mapQ₂ W (ρ g) (h g)

theorem char_quot_ker {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W)
    (f : Representation.IntertwiningMap ρ σ)
    (hK : ∀ g, LinearMap.ker f.toLinearMap ≤ (LinearMap.ker f.toLinearMap).comap (ρ g))
    (hR : ∀ g, LinearMap.range f.toLinearMap ≤ (LinearMap.range f.toLinearMap).comap (σ g))
    (g : Γ) :
    (ρ.quotient (LinearMap.ker f.toLinearMap) hK).character g =
      (σ.subrepresentation (LinearMap.range f.toLinearMap) hR).character g := by
  unfold Representation.character
  set e := f.toLinearMap.quotKerEquivRange
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    apply Subtype.ext
    simp [e, LinearEquiv.conj_apply, f.isIntertwining]

theorem char_linear {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (h1 : finrank ℂ V = 1) :
    ∃ χ : Γ →* ℂˣ, ∀ g, ρ.character g = (χ g : ℂ) := by
  refine ⟨(LinearMap.det.comp ρ).toHomUnits, fun g => ?_⟩
  simp only [MonoidHom.coe_toHomUnits, MonoidHom.coe_comp, Function.comp_apply,
    Representation.character]
  let b : Basis (Fin 1) ℂ V := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end G
end PadicSections
