import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Equivalence

open CategoryTheory

variable {C D E : Type*} [Category C] [Category D] [Category E]

/--
**Theorem: Universal Property of Left Kan Extension**

A left Kan extension (Lan_K F, η) of a functor F : C ⥤ E along K : C ⥤ D
is universal. This is equivalently expressed as a natural bijection:
  Nat(Lan_K F, G) ≅ Nat(F, K ⋙ G)
for any functor G : D ⥤ E.
-/
def left_kan_extension_universal
    (K : C ⥤ D) (F : C ⥤ E) (Lan_K : D ⥤ E) : Prop :=
  ∀ G : D ⥤ E, Nonempty ((Lan_K ⟶ G) ≃ (F ⟶ K ⋙ G))

/--
**Theorem: Universal Property of Right Kan Extension**

A right Kan extension (Ran_K F, ε) of a functor F : C ⥤ E along K : C ⥤ D
is universal. This is equivalently expressed as a natural bijection:
  Nat(G, Ran_K F) ≅ Nat(K ⋙ G, F)
for any functor G : D ⥤ E.
-/
def right_kan_extension_universal
    (K : C ⥤ D) (F : C ⥤ E) (Ran_K : D ⥤ E) : Prop :=
  ∀ G : D ⥤ E, Nonempty ((G ⟶ Ran_K) ≃ (K ⋙ G ⟶ F))
