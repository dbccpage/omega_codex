import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_algEquiv_restrict_normal {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E : IntermediateField F Ω)
    [Normal F E] (ρ : Ω →+* Ω) (hρ : ∀ y, ρ (algebraMap F Ω y) = algebraMap F Ω y) :
    ∃ τ : E ≃ₐ[F] E, ∀ x : E, (τ x : Ω) = ρ x := by
  let ρA : Ω →ₐ[F] Ω := { ρ with commutes' := hρ }
  let f : E →ₐ[F] Ω := ρA.comp E.val
  have hr : f.fieldRange = E := AlgHom.fieldRange_of_normal f
  have hmem : ∀ x, f x ∈ E.toSubalgebra := by
    intro x
    have h1 : f x ∈ f.fieldRange := ⟨x, rfl⟩
    rw [hr] at h1
    exact h1
  let g : E →ₐ[F] E := f.codRestrict E.toSubalgebra hmem
  have hb : Function.Bijective g := Algebra.IsAlgebraic.algHom_bijective g
  refine ⟨AlgEquiv.ofBijective g hb, fun x => rfl⟩

end G
end PadicSections
