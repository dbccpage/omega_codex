import Anomalon.CategoryTheory.YonedaLemma
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Equivalence

open CategoryTheory

universe v u

/--
**Theorem: Yoneda Embedding**

The Yoneda embedding is a fully faithful functor from C to the
category of presheaves on C.
-/
def yoneda_embedding (C : Type u) [Category.{v} C] : C ⥤ (Cᵒᵖ ⥤ Type v) :=
  yoneda

/--
**Theorem: Yoneda Embedding is Fully Faithful**
-/
noncomputable def yoneda_embedding_fully_faithful (C : Type u) [Category.{v} C] :
    (yoneda_embedding C).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful yoneda

