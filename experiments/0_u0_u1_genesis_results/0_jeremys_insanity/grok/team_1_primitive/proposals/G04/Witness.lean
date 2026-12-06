/-!
G04. Carrier `Bool`. `D x y = (x, y)`, and `Z` holds exactly when the
two components are equal. The offer is `y = false`. Sameness is
symmetric and transitive. `false` is a nothingness witness against
that offer and not a somethingness witness against the same offer.
The exclusion step uses those two witness definitions.
-/

set_option autoImplicit false

namespace GrokCosmos

abbrev Difference (X : Type) (R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

def Somethingness {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    (against : X → Prop) (x : X) : Prop :=
  ∃ y, against y ∧ ¬ Z (D x y)

def Nothingness {X R : Type} (D : Difference X R) (Z : ZeroRelation R)
    (against : X → Prop) (x : X) : Prop :=
  (∃ y, against y) ∧ ∀ y, against y → Z (D x y)

def pairD (x y : Bool) : Bool × Bool := (x, y)

def pairZ (p : Bool × Bool) : Prop := p.1 = p.2

def offerFalse (y : Bool) : Prop := y = false

theorem g04_nothingness_excludes_somethingness :
    (∀ x y : Bool, pairZ (pairD x y) → pairZ (pairD y x)) ∧
    (∀ x y z : Bool,
      pairZ (pairD x y) → pairZ (pairD y z) → pairZ (pairD x z)) ∧
    Nothingness pairD pairZ offerFalse false ∧
    ¬ Somethingness pairD pairZ offerFalse false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ same
    exact same.symm
  · intro _ _ _ left right
    exact left.trans right
  · exact ⟨⟨false, rfl⟩, fun _ offered => offered.symm⟩
  · intro ⟨_y, offered, apart⟩
    exact apart offered.symm

end GrokCosmos
