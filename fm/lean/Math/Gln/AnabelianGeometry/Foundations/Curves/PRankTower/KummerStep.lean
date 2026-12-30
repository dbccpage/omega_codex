import Mathlib

namespace PadicSections
namespace G
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem kummer_extension_of_not_pow (A B : IntermediateField K L) (hAB : A ≤ B) (y : L)
    (hB : B = IntermediateField.adjoin K ((A : Set L) ∪ {y})) {l : ℕ} (hl : l.Prime) (f : A)
    (hy : y ^ l = (f : L)) (hnp : ¬ ∃ c : A, c ^ l = f) (hyB : y ∈ B) :
    letI : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
    Algebra.adjoin A {(⟨y, hyB⟩ : B)} = ⊤ ∧ Module.finrank A B = l := by
  letI : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  have hirr : Irreducible (X ^ l - C f) :=
    X_pow_sub_C_irreducible_of_prime hl (fun b hb => hnp ⟨b, hb⟩)
  have hroot : aeval y (X ^ l - C f) = 0 := by simp [hy]
  have hint : IsIntegral A y :=
    ⟨X ^ l - C f, monic_X_pow_sub_C _ hl.ne_zero, by rw [← aeval_def]; exact hroot⟩
  have hmin : X ^ l - C f = minpoly A y :=
    minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hl.ne_zero)
  have hmem : ∀ x : L, x ∈ B ↔ x ∈ IntermediateField.adjoin A {y} := by
    intro x
    rw [hB, ← IntermediateField.restrictScalars_adjoin]
    rfl
  let e : B ≃ₐ[A] IntermediateField.adjoin A {y} :=
    { toFun := fun b => ⟨b.1, (hmem _).1 b.2⟩
      invFun := fun b => ⟨b.1, (hmem _).2 b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  constructor
  · have h1 : (Algebra.adjoin A {(⟨y, hyB⟩ : B)}).map e.toAlgHom = ⊤ := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      have := (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
      rw [IntermediateField.adjoin.powerBasis_gen] at this
      exact this
    have h2 : (⊤ : Subalgebra A B).map e.toAlgHom = ⊤ := by
      rw [Algebra.map_top]
      exact (AlgHom.range_eq_top _).2 e.surjective
    exact Subalgebra.map_injective (f := e.toAlgHom) e.injective (h1.trans h2.symm)
  · rw [e.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hint, ← hmin,
      natDegree_X_pow_sub_C]

end G
end PadicSections
