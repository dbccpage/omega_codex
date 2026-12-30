import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.PointFieldTower

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem isAlgebraic_of_injective_of_algebraMap_comp {Ω R S : Type} [Field Ω] [CommRing R] [CommRing S] [Algebra R Ω]
    [Algebra S Ω] (f : R →+* S) (hf : Function.Injective f)
    (hc : ∀ r, algebraMap S Ω (f r) = algebraMap R Ω r) {y : Ω} (hy : IsAlgebraic R y) :
    IsAlgebraic S y := by
  let _ : Algebra R S := f.toAlgebra
  have : IsScalarTower R S Ω := IsScalarTower.of_algebraMap_eq (fun r => (hc r).symm)
  exact hy.extendScalars hf

theorem alg_sa {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L0 : IntermediateField K Ω} (E₁ : Subalgebra L0 Ω) (E₂ : IntermediateField K Ω)
    (h : ∀ x ∈ E₁, x ∈ E₂) {y : Ω} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  isAlgebraic_of_injective_of_algebraMap_comp
    { toFun := fun x => ⟨x.1, h x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b hab => Subtype.ext (by have h2 := congrArg Subtype.val hab; exact h2))
    (fun _ => rfl) hy

theorem isAlgebraic_of_intermediateField_subset {K Ω B : Type} [Field K] [Field Ω] [Algebra K Ω] [Field B] [Algebra B Ω]
    (E₁ : IntermediateField K Ω) (E₂ : IntermediateField B Ω)
    (h : ∀ x ∈ E₁, x ∈ E₂) {y : Ω} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  isAlgebraic_of_injective_of_algebraMap_comp
    { toFun := fun x => ⟨x.1, h x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun a b hab => Subtype.ext (by have h2 := congrArg Subtype.val hab; exact h2))
    (fun _ => rfl) hy

theorem transcendental_of_forall_isAlgebraic {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {L : IntermediateField K Ω} (N : IntermediateField L Ω) (M : IntermediateField K Ω)
    (hM : ∀ x ∈ M, IsAlgebraic N x) {y : Ω} (hy : Transcendental N y) : Transcendental M y := by
  intro halg
  apply hy
  have h1 : IsAlgebraic (algebraicClosure N Ω) y :=
    isAlgebraic_of_intermediateField_subset M (algebraicClosure N Ω) (fun x hx => (mem_algebraicClosure_iff).2 (hM x hx)) halg
  exact h1.restrictScalars N

end PadicSections.G.ThetaVarieties
