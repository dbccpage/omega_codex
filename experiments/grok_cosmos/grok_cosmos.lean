/-!
Condensed grok swarm cosmos. Core Lean 4 only.
AuthorityEffect: None. This file does not land in the derivation DAG.
Fresh statements are the ones Woland labeled fresh.
`g06SheetsDisagree` exhibits a thrown-out reading. It adopts neither sheet.
`g22PairNeG23Pair` exhibits the thrown-out identification. It is not a fresh claim.
-/

set_option autoImplicit false

namespace GrokSwarmCosmos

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

/-- Integer arithmetic only. Not a quantum bound and not an operator product. -/
def chsh (a b c d : Int) : Int :=
  a + b + c - d

theorem g21 : chsh 1 1 1 (-1) = 4 := by
  unfold chsh
  decide

/-- `196 < 200`. Not a tuple, not `14 > 2 * 5`, and not `14 > 10`. -/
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

/-- Thrown out. These numeral pairs are not the same comparison. Not a fresh claim. -/
theorem g22PairNeG23Pair :
    ((14 : Int) * 14, (8 : Int) * ((5 : Int) * 5)) ≠ ((14 : Int), (2 : Int) * 5) := by
  decide

end GrokSwarmCosmos
