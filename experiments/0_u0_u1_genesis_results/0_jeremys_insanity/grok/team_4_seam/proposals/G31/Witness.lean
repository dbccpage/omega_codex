/-!
G31. Two carriers, one shared report, opposite Bool decisions.
No function sends that report to both decisions.
-/

set_option autoImplicit false

namespace GrokCosmos

structure G31Row where
  carrier : Nat
  report : Bool
  decision : Bool

/-- Two-row table. The carriers differ. The report does not. -/
structure G31Table where
  row0 : G31Row
  row1 : G31Row

def g31Table : G31Table where
  row0 := { carrier := 0, report := true, decision := true }
  row1 := { carrier := 1, report := true, decision := false }

theorem g31_two_carriers : g31Table.row0.carrier ≠ g31Table.row1.carrier := by
  decide

theorem g31_same_report : g31Table.row0.report = g31Table.row1.report := rfl

theorem g31_opposite_decisions : g31Table.row0.decision ≠ g31Table.row1.decision := by
  decide

theorem g31_no_report_to_decision :
    ¬ ∃ f : Bool → Bool,
      f g31Table.row0.report = g31Table.row0.decision ∧
      f g31Table.row1.report = g31Table.row1.decision := by
  intro h
  rcases h with ⟨f, hf0, hf1⟩
  have contra : true = false := hf0.symm.trans hf1
  cases contra

end GrokCosmos
