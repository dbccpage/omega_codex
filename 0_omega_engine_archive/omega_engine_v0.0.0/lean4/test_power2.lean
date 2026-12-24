import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable def topos_power_objects_type (X : Type u) :
    Σ' (P_X : Type u), ∀ S : Type u, Nonempty ((S ⟶ P_X) ≃ Subobject (Limits.prod S X)) := by
  use (X → Prop)
  intro S
  have e1 : (S ⟶ (X → Prop)) ≃ (S × X → Prop) := Equiv.curry.symm
  have e2 : (S × X → Prop) ≃ Set (S × X) := Equiv.refl _
  have e3 : Set (S × X) ≃ Subobject (Limits.prod S X) := (Types.subobjectEquivSet (Limits.prod S X)).symm
  exact ⟨Equiv.trans e1 (Equiv.trans e2 e3)⟩
