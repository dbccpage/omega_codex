namespace Paper022.ResidualTerminalizerContract

-- Categorical residual exists purely as an object/detector output.
structure CategoricalResidual where
  unexplained_content : Bool

-- A terminal status requires an explicit certification classification.
inductive TerminalStatus
| ExactRepair
| StabilizedSurvivor
| OpenObstruction
| LicensedLift
| BudgetUnknown
| NoRule
| Refused
deriving DecidableEq

-- A terminalizer is the explicit function assigning status to a residual.
def Terminalizer := CategoricalResidual → TerminalStatus

def exactRepairTerminalizer : Terminalizer :=
  fun _ => TerminalStatus.ExactRepair

def openObstructionTerminalizer : Terminalizer :=
  fun _ => TerminalStatus.OpenObstruction

-- Theorem B: residual content alone does not determine terminal status.
-- The same residual can be routed differently by different terminalizers.
theorem same_residual_different_terminalizers (r : CategoricalResidual) :
    exactRepairTerminalizer r ≠ openObstructionTerminalizer r := by
  simp [exactRepairTerminalizer, openObstructionTerminalizer]

theorem residual_has_no_intrinsic_terminal_status :
    ∃ r : CategoricalResidual,
      exactRepairTerminalizer r ≠ openObstructionTerminalizer r := by
  exact ⟨{ unexplained_content := true }, same_residual_different_terminalizers _⟩

-- You can extract status only after providing a terminalizer.
def extractStatus (r : CategoricalResidual) (T : Terminalizer) : TerminalStatus :=
  T r

end Paper022.ResidualTerminalizerContract
