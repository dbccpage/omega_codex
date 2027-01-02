import Paper022.OperationCostModel

namespace Paper022.CostTraceCertificates

abbrev CostModel := OperationCostModel.CostModel

-- A finite run trace is admissible when its recorded charge matches the cost
-- model and the recorded charge stays within the declared budget.
structure CostTraceCertificate where
  model : CostModel
  budget : Nat
  observed_ops : Nat
  charged_cost : Nat
  charge_matches_model :
    charged_cost = OperationCostModel.totalCost model observed_ops
  charge_within_budget : charged_cost <= budget

theorem trace_charge_matches_model
    (cert : CostTraceCertificate) :
    cert.charged_cost =
      OperationCostModel.totalCost cert.model cert.observed_ops :=
  cert.charge_matches_model

theorem trace_charge_within_budget
    (cert : CostTraceCertificate) :
    cert.charged_cost <= cert.budget :=
  cert.charge_within_budget

theorem trace_operations_bounded
    (cert : CostTraceCertificate) :
    cert.observed_ops <=
      OperationCostModel.maxOperations cert.model cert.budget := by
  exact OperationCostModel.operations_bounded_by_budget
    cert.model cert.budget cert.observed_ops
    (by
      exact Eq.subst
        (motive := fun cost => cost <= cert.budget)
        cert.charge_matches_model
        cert.charge_within_budget)

theorem zero_budget_trace_has_no_operations
    (cert : CostTraceCertificate)
    (hBudget : cert.budget = 0) :
    cert.observed_ops = 0 := by
  exact OperationCostModel.zero_budget_allows_no_positive_cost_ops
    cert.model cert.observed_ops
    (by
      have hWithinModel :
          OperationCostModel.totalCost cert.model cert.observed_ops <=
            cert.budget :=
        Eq.subst
          (motive := fun cost => cost <= cert.budget)
          cert.charge_matches_model
          cert.charge_within_budget
      simpa [hBudget] using hWithinModel)

def unitCostModel : CostModel :=
  { costFloor := 1
    positive := by decide }

def threeOperationTrace : CostTraceCertificate :=
  { model := unitCostModel
    budget := 5
    observed_ops := 3
    charged_cost := 3
    charge_matches_model := by rfl
    charge_within_budget := by decide }

theorem three_operation_trace_bounded :
    threeOperationTrace.observed_ops <=
      OperationCostModel.maxOperations
        threeOperationTrace.model
        threeOperationTrace.budget := by
  exact trace_operations_bounded threeOperationTrace

theorem three_operation_trace_bound_value :
    OperationCostModel.maxOperations
        threeOperationTrace.model
        threeOperationTrace.budget =
      5 := by
  rfl

def zeroBudgetTrace : CostTraceCertificate :=
  { model := unitCostModel
    budget := 0
    observed_ops := 0
    charged_cost := 0
    charge_matches_model := by rfl
    charge_within_budget := by decide }

theorem zero_budget_trace_example_has_no_operations :
    zeroBudgetTrace.observed_ops = 0 := by
  exact zero_budget_trace_has_no_operations zeroBudgetTrace rfl

end Paper022.CostTraceCertificates
