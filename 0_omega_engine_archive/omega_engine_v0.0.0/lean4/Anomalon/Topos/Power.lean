import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

open CategoryTheory
open CategoryTheory.Limits

variable {C : Type*} [Category C] [HasBinaryProducts C]

/--
**Theorem: Power Objects (Topos Axiom 2)**

A power object for `X` is an object `P(X)` such that, for every `S : C`,
there is a bijection (here given as an equivalence of types) between
morphisms `S ⟶ P(X)` and subobjects of `S ⨯ X`.
-/
def topos_power_objects (X P_X : C) : Prop :=
  ∀ S : C, Nonempty ((S ⟶ P_X) ≃ Subobject (S ⨯ X))

universe u

-- We will show that `Type u` has power objects.
-- The power object of X is X → Prop.
noncomputable def topos_power_objects_type (X : Type u) :
    Σ' (P_X : Type u), ∀ S : Type u, Nonempty ((S ⟶ P_X) ≃ Subobject (Limits.prod S X)) :=
  ⟨X → Prop, fun S => ⟨
    Equiv.trans (Equiv.curry (α := S) (β := X) (γ := Prop)).symm
      (Types.subobjectEquivSet (Limits.prod S X)).toEquiv.symm
  ⟩⟩
