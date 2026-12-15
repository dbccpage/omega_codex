/-
  FUNCTOR LAWS FORMALIZATION
  ==========================

  Formalizes the functor laws from omega_core/src/catkit/functor.rs

  Rust module status: SOLID (evil functor mapped)
  Lean 4 target: DIAMOND (machine-checked proofs)

  A functor F : C → D must satisfy:
    1. Identity preservation:    F(id_X) = id_{F(X)}
    2. Composition preservation: F(g ∘ f) = F(g) ∘ F(f)

  These are the laws that EvilFunctor in functor.rs deliberately breaks.
-/

import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Category.Basic

namespace Anomalon.CategoryTheory

open CategoryTheory

/-!
## Functor Laws (Direct Formalization)

These laws ensure that functors preserve the categorical structure.
Without them, the "mapping" would distort the original category.
-/

section FunctorLaws

variable {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]

/--
**Identity Preservation**
-/
def functor_preserves_identity :=
  @CategoryTheory.Functor.map_id

/--
**Composition Preservation**
-/
def functor_preserves_composition :=
  @CategoryTheory.Functor.map_comp

/--
**Functors Preserve Isomorphisms**
-/
def functor_preserves_iso :=
  @CategoryTheory.Functor.mapIso

end FunctorLaws

/-!
## Why Functor Laws Matter for the FSP

The FSP framework uses functors everywhere:
  - Presheaves are functors F : C^op → Set
  - The coboundary operator δ is a natural transformation between functors
  - The Yoneda embedding is a functor y : C → [C^op, Set]

If functors didn't preserve structure, the entire framework would collapse.
The functor laws are the guarantee that our categorical constructions are sound.
-/

end Anomalon.CategoryTheory
