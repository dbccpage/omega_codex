import Mathlib.CategoryTheory.Yoneda
open CategoryTheory
def yoneda_embedding (C : Type u) [Category.{v} C] : (yoneda (C := C)).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful yoneda
