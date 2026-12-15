import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types

open CategoryTheory
open CategoryTheory.Limits

def topos_power_objects {C : Type*} [Category C] [HasBinaryProducts C] (X P_X : C) : Prop :=
  ∀ S : C, Nonempty ((S ⟶ P_X) ≃ Subobject (S ⨯ X))

noncomputable def topos_power_objects_types (X : Type u) :
    Σ (P_X : Type u), topos_power_objects X P_X :=
  ⟨X → Prop, fun S => ⟨
    calc
      (S ⟶ X → Prop) ≃ (S × X → Prop) := Equiv.curry.symm
      _ ≃ Set (S × X) := Equiv.refl _
      _ ≃ Subobject (S ⨯ X) := (Types.subobjectEquivSet (S ⨯ X)).symm
  ⟩⟩
