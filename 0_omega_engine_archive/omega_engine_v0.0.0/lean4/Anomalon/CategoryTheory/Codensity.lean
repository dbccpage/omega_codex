import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Equivalence
import Anomalon.CategoryTheory.Kan

open CategoryTheory

variable {C D : Type*} [Category C] [Category D]

/--
**Theorem: Codensity Monad Universal Property**

The codensity monad T : D ⥤ D of a functor K : C ⥤ D is
the Right Kan Extension of K along itself (Ran_K K).
-/
def codensity_monad
    (K : C ⥤ D) (T : D ⥤ D) : Prop :=
  right_kan_extension_universal K K T
