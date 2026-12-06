/-!
G03. If `Z (D x x)` and not `Z (D x y)`, then `x ≠ y`.
-/

set_option autoImplicit false

namespace GrokCosmos

abbrev Difference (X : Type) (R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

def sameBit : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | false, true => false
  | true, false => false

def bitZero (result : Bool) : Prop := result = true

theorem g03_diagonal_zero_separates {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) {x y : X}
    (diag : Z (D x x)) (off : ¬ Z (D x y)) : x ≠ y := by
  intro same
  cases same
  exact off diag

theorem g03_bool_false_ne_true :
    false ≠ true :=
  g03_diagonal_zero_separates sameBit bitZero
    rfl
    (fun h => Bool.noConfusion h)

end GrokCosmos
