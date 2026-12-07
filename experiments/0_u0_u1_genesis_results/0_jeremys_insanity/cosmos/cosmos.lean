/-!
Compressed cosmos. Core Lean 4 only.
AuthorityEffect: None. This file does not land in the derivation DAG.

Fresh statements, absorbed from the grok packets and from
`experiments/grok_cosmos` on origin/main:
G01, G02, G03, the G14 covering inequality, G21, and G22.

`g06SheetsDisagree` exhibits the G06 mismatch. It adopts neither sheet.
`g22PairNeG23Pair` exhibits the thrown-out identification of the two pairs.

`S(n)` and `MSS-N` are not defined here.
Kernel axioms are not Terms.
-/

set_option autoImplicit false

namespace CompressedCosmos

abbrev Difference (X R : Type) := X → X → R

abbrev ZeroRelation (R : Type) := R → Prop

theorem g01DifferenceAndZeroRelation (X R : Type) :
    (Difference X R = (X → X → R)) ∧ (ZeroRelation R = (R → Prop)) :=
  ⟨rfl, rfl⟩

def Sameness {X R : Type} (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop :=
  Z (D x y)

theorem g02SamenessIsZero {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) :
    Sameness D Z x y = Z (D x y) := rfl

def sameBit : Bool → Bool → Bool
  | false, false => true
  | true, true => true
  | false, true => false
  | true, false => false

def bitZero (result : Bool) : Prop := result = true

theorem g03DiagonalZeroSeparates {X R : Type}
    (D : Difference X R) (Z : ZeroRelation R) {x y : X}
    (diag : Z (D x x)) (off : ¬ Z (D x y)) : x ≠ y := by
  intro same
  cases same
  exact off diag

theorem g03BoolFalseNeTrue :
    false ≠ true :=
  g03DiagonalZeroSeparates sameBit bitZero
    rfl
    (fun h => Bool.noConfusion h)

theorem coveringInequality (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps)
    (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hmul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  omega

theorem coveringExample :
    let N : Nat := 4
    let cellWidth : Int := 3
    let eps : Int := 2
    let L : Int := 12
    cellWidth ≤ 2 * eps ∧
      L ≤ (N : Int) * cellWidth ∧
      0 ≤ (N : Int) ∧
      L ≤ (N : Int) * (2 * eps) := by
  decide

/-- Integer arithmetic only. The value `4` is this sum. -/
def chsh (a b c d : Int) : Int :=
  a + b + c - d

theorem g21 : chsh 1 1 1 (-1) = 4 := by
  unfold chsh
  decide

/-- The sides are `196` and `200`. -/
theorem g22 : (14 : Int) * 14 < 8 * (5 * 5) := by
  decide

/-- Thrown out. The two G06 sheets disagree on `false` against `true`. Neither is adopted. -/
def leftCompare (x _y : Bool) : Bool := x

def ineqCompare (x y : Bool) : Bool := x != y

def countsAsZero (b : Bool) : Prop := b = false

theorem g06SheetsDisagree :
    countsAsZero (leftCompare false true) ∧
      ¬ countsAsZero (ineqCompare false true) := by
  show leftCompare false true = false ∧ ineqCompare false true ≠ false
  decide

/-- Thrown out. The numeral pairs are different comparisons. -/
theorem g22PairNeG23Pair :
    ((14 : Int) * 14, (8 : Int) * ((5 : Int) * 5)) ≠ ((14 : Int), (2 : Int) * 5) := by
  decide

end CompressedCosmos
