import Mathlib.Data.Nat.Basic

namespace Paper022.OperationCostModel

-- Finite operation model with a positive cost floor.
structure CostModel where
  costFloor : Nat
  positive : costFloor > 0

def totalCost (model : CostModel) (ops : Nat) : Nat :=
  ops * model.costFloor

def maxOperations (model : CostModel) (budget : Nat) : Nat :=
  budget / model.costFloor

theorem operations_bounded_by_budget
    (model : CostModel)
    (budget ops : Nat)
    (h : totalCost model ops <= budget) :
    ops <= maxOperations model budget := by
  exact (Nat.le_div_iff_mul_le model.positive).mpr h

theorem zero_budget_allows_no_positive_cost_ops
    (model : CostModel)
    (ops : Nat)
    (h : totalCost model ops <= 0) :
    ops = 0 := by
  have hBound : ops <= maxOperations model 0 :=
    operations_bounded_by_budget model 0 ops h
  simp [maxOperations] at hBound
  exact hBound

end Paper022.OperationCostModel
