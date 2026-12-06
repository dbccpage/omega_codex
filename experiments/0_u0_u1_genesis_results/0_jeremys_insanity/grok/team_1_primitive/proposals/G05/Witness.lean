/-!
G05. A one-point carrier with `D x x` outside `Z` is not a sameness of that point with itself.
-/

set_option autoImplicit false

namespace GrokCosmos

abbrev Difference (X : Type) (R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

def oneD (_ _ : Unit) : Unit := ()

def oneZ (_ : Unit) : Prop := False

theorem g05_not_self_sameness :
    (∀ y : Unit, y = ()) ∧
    ¬ oneZ (oneD () ()) ∧
    ¬ Sameness oneD oneZ () () := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    cases y
    rfl
  · intro outside
    exact outside
  · intro selfSameness
    exact selfSameness

end GrokCosmos
