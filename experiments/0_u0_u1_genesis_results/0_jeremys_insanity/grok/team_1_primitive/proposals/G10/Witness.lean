set_option autoImplicit false

namespace GrokCosmos

def row0Report : Bool := false
def row0Decision : Bool := false
def row1Report : Bool := false
def row1Decision : Bool := true

theorem reports_equal : row0Report = row1Report := rfl

theorem decisions_unequal : row0Decision ≠ row1Decision := by
  decide

/-- Equal reports and unequal decisions are not the graph of a function. -/
theorem no_function_from_report_to_decision :
    ¬ ∃ f : Bool → Bool,
        f row0Report = row0Decision ∧ f row1Report = row1Decision :=
  fun ⟨f, rows⟩ =>
    decisions_unequal ((rows.1.symm.trans (congrArg f reports_equal)).trans rows.2)

end GrokCosmos
