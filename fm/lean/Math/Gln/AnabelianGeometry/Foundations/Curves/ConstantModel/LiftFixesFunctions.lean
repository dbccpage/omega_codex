import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.Statement

noncomputable section

open Classical

namespace PadicSections.G.ConstantModelTransport

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem constantModel_of_equiv (C C₁ : Cv k Ω) (e : C₁.F ≃+* C.F)
    (hFL : ∀ y : C₁.F, y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ e y ∈ C.FunctionSubfieldOver (k0 k k Ω))
    (hk : ∀ y : C₁.F, y ∈ algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω) ↔
      e y ∈ algebraMap Ω C.F '' (k0 k k Ω : Set Ω))
    (hM : MoC C) : MoC C₁ := by
  intro J₁ hJ₁
  set J : Finset C.F := J₁.map e.toEquiv.toEmbedding with hJdef
  have hJ : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) =
      C.FunctionSubfieldOver (k0 k k Ω) := by
    have h1 : (algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F) =
        (e : C₁.F →+* C.F) '' ((algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω)) ∪ (J₁ : Set C₁.F)) := by
      ext z
      constructor
      · rintro (hz | hz)
        · refine ⟨e.symm z, Or.inl ((hk _).2 (by simpa using hz)), by simp⟩
        · rw [hJdef, Finset.coe_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact ⟨w, Or.inr hw, rfl⟩
      · rintro ⟨w, hw | hw, rfl⟩
        · exact Or.inl ((hk w).1 hw)
        · right
          rw [hJdef, Finset.coe_map]
          exact ⟨w, hw, rfl⟩
    rw [h1, ← RingHom.map_field_closure, hJ₁]
    ext z
    simp only [Subfield.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hFL w).1 hw
    · intro hz
      exact ⟨e.symm z, (hFL _).2 (by simpa using hz), by simp⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hM J hJ
  rw [hJdef, Finset.mem_map] at hx hy
  obtain ⟨x₁, hx₁, rfl⟩ := hx
  obtain ⟨y₁, hy₁, rfl⟩ := hy
  refine ⟨x₁, hx₁, y₁, hy₁, ?_⟩
  have hbot : ∀ z ∈ (⊥ : Subfield C₁.F), (e : C₁.F →+* C.F) z ∈ (⊥ : Subfield C.F) := by
    intro z hz
    rw [← Subfield.map_bot (e : C₁.F →+* C.F)]
    exact ⟨z, hz, rfl⟩
  let f : (⊥ : Subfield C₁.F) →+* (⊥ : Subfield C.F) := (e : C₁.F →+* C.F).restrict _ _ hbot
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact e.injective (congrArg Subtype.val hab)
  refine AlgebraicIndependent.of_ringHom_of_comp_eq f (e : C₁.F →+* C.F) ?_ hf ?_
  · have : ((e : C₁.F →+* C.F) ∘ ![x₁, y₁]) = ![e x₁, e y₁] := by
      funext t
      fin_cases t <;> rfl
    rw [this]
    exact hxy
  · ext z
    rfl

theorem lift_fix (C : Cv k Ω) (hC : C.IsCurveModel) (σ : Ω ≃ₐ[k] Ω) (f : C.F)
    (hf : f ∈ C.FunctionSubfieldOver (k0 k k Ω)) : (C.lift σ).σ f = f := by
  have hle : C.FunctionSubfieldOver (k0 k k Ω) ≤
      RingHom.eqLocusField ((C.lift σ).σ : C.F →+* C.F) (RingHom.id C.F) := by
    apply Subfield.closure_le.2
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact (hC.2.2.2.2.2.2.1 σ).2 z hz
    · show (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
      rw [(hC.2.2.2.2.2.2.1 σ).1 a]
      obtain ⟨c, rfl⟩ := ha
      congr 1
      exact σ.commutes c
  exact hle hf

end PadicSections.G.ConstantModelTransport
