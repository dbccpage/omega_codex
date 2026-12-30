import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.StabilityStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem algEquiv_eq_of_eq_on_fieldRange {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) {Fk : Type} [Field Fk]
    (j : Fk →+* C.F) (L0 : IntermediateField k Ω) (hT : C.FunctionSubfieldOver ⊤ = ⊤) (hL : C.FunctionSubfieldOver L0 = j.fieldRange)
    (γ₁ γ₂ : C.F ≃ₐ[Ω] C.F) (h : ∀ x, γ₁ (j x) = γ₂ (j x)) : γ₁ = γ₂ := by
  apply AlgEquiv.ext
  intro f
  have hf : f ∈ C.FunctionSubfieldOver ⊤ := by rw [hT]; trivial
  have key : Set.EqOn ((γ₁ : C.F ≃+* C.F) : C.F →+* C.F) ((γ₂ : C.F ≃+* C.F) : C.F →+* C.F)
      ((C.F₀ : Set C.F) ∪ ⇑(algebraMap Ω C.F) '' ((⊤ : IntermediateField k Ω) : Set Ω)) := by
    rintro y (hy | ⟨c, -, rfl⟩)
    · have hy' : y ∈ C.FunctionSubfieldOver L0 := Subfield.subset_closure (Or.inl hy)
      rw [hL] at hy'
      obtain ⟨x, rfl⟩ := hy'
      exact h x
    · simp
  exact RingHom.eqOn_field_closure key hf

end PadicSections.G.Mv
