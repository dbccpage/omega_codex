import Aleph.Sciences.Quantum.DerivationDagQMClosure

open QuantumMechanics.DerivationDagQMClosure

namespace Reasoning.GradeOne.BudgetGate

/-- A pair consumes one unused slot and must distinguish its endpoints. -/
def pairWithinBudget (x y used cap : Nat) := decide (x ≠ y) && decide (used < cap)

-- OWE-4436
theorem operations_and_pair_budget :
    (type_of% pg_six_operations_and_primdiff_admission_gate) ∧
    (∀ x y used cap, pairWithinBudget x y used cap = true ↔ x ≠ y ∧ used < cap) := by
  constructor
  · intro op n
    constructor
    · cases op <;> first
      | exact ⟨fun h => False.elim (h rfl), fun h => nomatch h⟩
      | exact ⟨fun _ => rfl, fun _ => Nat.succ_ne_self n⟩
    · intro x y
      exact ⟨fun h eq => h.1 (Fin.ext eq), fun h => ⟨fun e => h (congrArg Fin.val e), by decide⟩⟩
  · intro x y used cap
    simp [pairWithinBudget]

end Reasoning.GradeOne.BudgetGate
