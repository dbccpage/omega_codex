import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Equivalence

open CategoryTheory

variable {C : Type*} [Category C]

/--
**Theorem: Subobject Classifier (Topos Axiom 1)**

A subobject classifier in a category is an object Ω equipped with, for
each object `X`, a bijection between morphisms `X ⟶ Ω` and subobjects
of `X`.
-/
def topos_subobject_classifier (Ω : C) : Prop :=
  ∀ X : C, Nonempty ((X ⟶ Ω) ≃ Subobject X)

universe u

/-- Proof that `Type u` has a subobject classifier (`Prop`) -/
noncomputable def topos_subobject_classifier_type :
    (Ω : Type u) × (∀ X : Type u, Nonempty ((X ⟶ Ω) ≃ Subobject X)) :=
  ⟨Prop, fun X => ⟨Equiv.trans (Equiv.refl _) (Types.subobjectEquivSet X).toEquiv.symm⟩⟩

