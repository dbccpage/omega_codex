/-!
G20. Kill. A two-point separation has no cost field.
The same cut accepts an external cost 0 and an external cost 2,
so the separation does not establish a cost floor of 2.
-/

set_option autoImplicit false

namespace GrokCosmos

structure TwoPointCut where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def sampleCut : TwoPointCut where
  left := 0
  right := 1

structure ExternalCost where
  cut : TwoPointCut
  cost : Nat
  deriving DecidableEq, Repr

def externalCostZero : ExternalCost := { cut := sampleCut, cost := 0 }
def externalCostTwo : ExternalCost := { cut := sampleCut, cost := 2 }

theorem g20_two_points : sampleCut.left ≠ sampleCut.right := by
  decide

theorem g20_same_cut_not_a_floor :
    externalCostZero.cut = externalCostTwo.cut ∧
    externalCostZero.cost = 0 ∧
    externalCostTwo.cost = 2 ∧
    externalCostZero.cost ≠ externalCostTwo.cost := by
  decide

end GrokCosmos
