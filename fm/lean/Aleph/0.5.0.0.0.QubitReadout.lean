import Aleph.Sciences.Quantum.FiniteQM
import Aleph.«0.2.3.2.0.InstrumentReports»

/-!
Two promised rational, real-symmetric two-level preparations. A device can answer
an admitted ideal probability query on the preparation family. A setting costs one
query. The policy selects a setting from the budget alone. Reusing a Z-dephased
specimen has a different transition and a different X probability.
-/

namespace Aleph.QubitReadout

open FiniteQM Obstruction InstrumentReports ExtensionMinimum

inductive Preparation where | plus | minus deriving Repr, DecidableEq
inductive Setting where | zZero | xPlus deriving Repr, DecidableEq

def matrix : Preparation → Mat2Rat
  | .plus  => ⟨1/2,  1/2,  1/2, 1/2⟩
  | .minus => ⟨1/2, -1/2, -1/2, 1/2⟩

def zZero : Mat2Rat := diag2Rat 1 0
def zOne : Mat2Rat := diag2Rat 0 1

def probability (effect state : Mat2Rat) : Rat := Mat2Rat.tr (effect.mul state)

def valid (s : Mat2Rat) : Prop :=
  s.transpose = s ∧ s.tr = 1 ∧ ∀ x y : Rat, 0 ≤ s.quadForm x y

private theorem half_square (q : Rat) : 0 ≤ (1/2 : Rat) * (q*q) := by
  apply Rat.mul_nonneg (by decide +kernel)
  have h := Lean.Grind.OrderedRing.sq_nonneg (a := q)
  grind

theorem admissible (p : Preparation) : valid (matrix p) := by
  cases p with
  | plus =>
    refine ⟨by decide +kernel, by decide +kernel, fun x y => ?_⟩
    have eq : (matrix .plus).quadForm x y = (1/2 : Rat) * ((x+y)*(x+y)) := by
      unfold matrix Mat2Rat.quadForm
      grind
    rw [eq]
    exact half_square _
  | minus =>
    refine ⟨by decide +kernel, by decide +kernel, fun x y => ?_⟩
    have eq : (matrix .minus).quadForm x y = (1/2 : Rat) * ((x-y)*(x-y)) := by
      unfold matrix Mat2Rat.quadForm
      grind
    rw [eq]
    exact half_square _

theorem projective_settings :
    zZero.mul zZero = zZero ∧ zOne.mul zOne = zOne ∧ zZero.mul zOne = Mat2Rat.zero ∧
    zZero.add zOne = Mat2Rat.id ∧
    (matrix .plus).mul (matrix .plus) = matrix .plus ∧
    (matrix .minus).mul (matrix .minus) = matrix .minus ∧
    (matrix .plus).mul (matrix .minus) = Mat2Rat.zero ∧
    (matrix .plus).add (matrix .minus) = Mat2Rat.id := by decide +kernel

def zReport (p : Preparation) : Rat × Rat :=
  (probability zZero (matrix p), probability zOne (matrix p))

def xNeed (p : Preparation) : Rat := probability (matrix .plus) (matrix p)

def read : Setting → Preparation → Rat
  | .zZero, p => probability zZero (matrix p)
  | .xPlus, p => probability (matrix .plus) (matrix p)

theorem probabilities :
    zReport .plus = (1/2,1/2) ∧ zReport .minus = (1/2,1/2) ∧
    xNeed .plus = 1 ∧ xNeed .minus = 0 := by decide +kernel

theorem z_obstruction : O zReport xNeed .plus .minus := ⟨by decide +kernel, by decide +kernel⟩

theorem no_z_decoder : ¬ Factors zReport xNeed := O_blocks_factors _ _ z_obstruction

/-- The planner knows the offered settings and budget. It has no preparation argument. -/
def plan (budget : Nat) : List Setting := if budget = 0 then [] else [.xPlus]

theorem fits_budget (budget : Nat) : (plan budget).length ≤ budget := by
  cases budget with
  | zero => decide +kernel
  | succ n => exact Nat.succ_le_succ (Nat.zero_le _)

theorem paid_answer : Factors (record zReport read (plan 1)) xNeed :=
  ⟨fun r => r.2.headD 0, fun _ => rfl⟩

def one_query : Attained (task zReport read xNeed) natCost List.length 1 where
  operation := plan 1
  result := record zReport read (plan 1)
  applied := rfl
  preserved := retained _ _ _
  discharged := paid_answer
  paid := rfl
  lower := one_query_lower _ z_obstruction

theorem unfunded : ¬ (task zReport read xNeed).Feasible (plan 0) :=
  fun h => answers_separate z_obstruction ((feasible_iff _ _ _ _).mp h) rfl

def dephase (s : Mat2Rat) : Mat2Rat :=
  ((zZero.mul s).mul zZero).add ((zOne.mul s).mul zOne)

theorem dephased (p : Preparation) : dephase (matrix p) = rhoReal2 := by cases p <;> decide +kernel

theorem after_z (p : Preparation) : probability (matrix .plus) (dephase (matrix p)) = 1/2 := by
  rw [dephased]
  decide +kernel

/-- The retained Z outcome and a later X outcome have the same four joint probabilities. -/
theorem sequential_z_x (p : Preparation) (oneZ minusX : Bool) :
    let z := if oneZ then zOne else zZero
    let x := if minusX then matrix .minus else matrix .plus
    probability x ((z.mul (matrix p)).mul z) = 1/4 := by
  cases p <;> cases oneZ <;> cases minusX <;> decide +kernel

/-- A classical device reports a fair coin from either box. The hidden box label
is a second explicitly offered ideal reading, with exactly the same obstruction. -/
def classicalCoin (_ : Bool) : Rat × Rat := (1/2, 1/2)
def classicalTag (b : Bool) : Rat := if b then 1 else 0

theorem classical_rival : O classicalCoin classicalTag true false := ⟨rfl, by decide +kernel⟩

theorem classical_no_decoder : ¬ Factors classicalCoin classicalTag :=
  O_blocks_factors _ _ classical_rival

theorem classical_paid_answer :
    Factors (record classicalCoin (fun (_ : Unit) b => classicalTag b) [()] ) classicalTag :=
  ⟨fun r => r.2.headD 0, fun _ => rfl⟩

#print axioms admissible
#print axioms one_query
#print axioms after_z
#print axioms sequential_z_x

end Aleph.QubitReadout
