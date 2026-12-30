import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem isAlgebraic_subfield_of_algebraMap_mem {R Ω : Type} [Field R] [Field Ω] [Algebra R Ω] (B : Subfield Ω)
    (hB : ∀ r, algebraMap R Ω r ∈ B) {z : Ω} (h : IsAlgebraic R z) : IsAlgebraic B z := by
  obtain ⟨P, hP0, hPz⟩ := h
  let f : R →+* B := (algebraMap R Ω).codRestrict B hB
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff f.injective).2 hP0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap B Ω).comp f = algebraMap R Ω := RingHom.ext fun _ => rfl
  rw [this, ← Polynomial.aeval_def, hPz]

theorem subfield_isAlgebraic_trans₂ {Ω : Type} [Field Ω] {B A : Subfield Ω} (hle : B ≤ A)
    (hA : ∀ a ∈ A, IsAlgebraic B a) {z : Ω} (hz : IsAlgebraic A z) : IsAlgebraic B z := by
  let _ : Algebra B A := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower B A Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic B A :=
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap A Ω).injective).1 (hA a a.2)⟩
  exact hz.restrictScalars B

theorem subfield_isAlgebraic_mono₂ {Ω : Type} [Field Ω] {B A : Subfield Ω} (hle : B ≤ A) {z : Ω}
    (hz : IsAlgebraic B z) : IsAlgebraic A z := by
  let _ : Algebra B A := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower B A Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.extendScalars (algebraMap B A).injective

theorem isAlgebraic_of_mem_subfield_closure {Ω : Type} [Field Ω] (B : Subfield Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, IsAlgebraic B s) : ∀ a ∈ Subfield.closure ((B : Set Ω) ∪ S), IsAlgebraic B a := by
  intro a ha
  have hle : Subfield.closure ((B : Set Ω) ∪ S) ≤ (algebraicClosure B Ω).toSubfield := by
    rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨y, hy⟩ : B))
    · exact mem_algebraicClosure_iff.2 (hS y hy)
  exact mem_algebraicClosure_iff.1 (hle ha)

theorem isAlgebraic_adjoin_exchange {k A : Type} [Field k] [Field A] [Algebra k A] {s x : A}
    (hs : Transcendental k s) (hsx : IsAlgebraic (IntermediateField.adjoin k {x}) s) :
    IsAlgebraic (IntermediateField.adjoin k {s}) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at hsx ⊢
  by_contra hx
  have h0 : AlgebraicIndependent k (fun _ : Unit => s) := algebraicIndependent_unique_type_iff.2 hs
  have h1 := (h0.option_iff_transcendental x).2 (by rwa [Set.range_const])
  have h2 := h1.transcendental_adjoin (s := {none}) (i := some ()) (by simp)
  rw [Set.image_singleton] at h2
  exact h2 hsx

end G
end PadicSections

end
