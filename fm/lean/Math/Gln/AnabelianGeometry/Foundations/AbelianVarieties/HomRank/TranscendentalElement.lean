import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.ParameterFunctionField

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem fun_tau {E : IntermediateField k Ω} (hE : IsFunField k E) :
    ∃ τ : Ω, τ ∈ E ∧ Transcendental k τ ∧ (∀ a ∈ E, IsAlgebraic (IntermediateField.adjoin k {τ}) a) ∧
      IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E ≠ 0 := by
  obtain ⟨⟨s, hs⟩, ⟨x, hx, halg⟩, -⟩ := hE
  set F := IntermediateField.adjoin k {(x : Ω)} with hF
  have hFl : IntermediateField.lift (IntermediateField.adjoin k {x}) = F :=
    by rw [IntermediateField.lift_adjoin, Set.image_singleton]
  have hmem : ∀ t : IntermediateField.adjoin k {x}, ((t : E) : Ω) ∈ F := by
    intro t; rw [← hFl]; exact ⟨t, t.2, rfl⟩
  let φ : IntermediateField.adjoin k {x} →+* F :=
    { toFun := fun t => ⟨((t : E) : Ω), hmem t⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun a b h => by
    have h' := congrArg (fun t : F => (t : Ω)) h
    exact Subtype.ext (Subtype.ext h')
  have hal : ∀ a ∈ E, IsAlgebraic F a := by
    intro a ha
    exact (halg.isAlgebraic ⟨a, ha⟩).ringHom_of_comp_eq (f := φ) (g := (E.val : E →+* Ω)) hφ
      (by ext t; rfl)
  refine ⟨x, x.2, ?_, hal, ?_⟩
  · intro h; exact hx ((isAlgebraic_algHom_iff E.val Subtype.val_injective).1 h)
  · have hFE : F ≤ E := IntermediateField.adjoin_simple_le_iff.2 x.2
    rw [IntermediateField.relfinrank_eq_finrank_of_le hFE]
    have hE' : E = IntermediateField.adjoin k (Subtype.val '' (s : Set E)) := by
      rw [← IntermediateField.lift_adjoin, hs, IntermediateField.lift_top]
    let S : Set Ω := Subtype.val '' (s : Set E)
    have : Finite S := (s.finite_toSet.image _).to_subtype
    have hSint : ∀ y ∈ S, IsIntegral F y := by
      rintro _ ⟨y, -, rfl⟩; exact (hal _ y.2).isIntegral
    have := IntermediateField.finiteDimensional_adjoin hSint
    have hle : IntermediateField.extendScalars hFE ≤ IntermediateField.adjoin F S := by
      intro y hy
      have hy' : y ∈ E := hy
      rw [hE'] at hy'
      have : IntermediateField.adjoin k S ≤ (IntermediateField.adjoin F S).restrictScalars k := by
        rw [IntermediateField.restrictScalars_adjoin]
        exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
      exact this hy'
    have : FiniteDimensional F (IntermediateField.extendScalars hFE) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).toRingHom.injective
    exact Module.finrank_pos.ne'

end PadicSections.G.ParameterFunctionField
