import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

-- Target 3: Trichotomy terminalizer mapping

inductive TerminalStatus
  | ExactRepair
  | StabilizedSurvivor
  | OpenObstruction
  | BudgetUnknown
  | NoRule
  | Refused
  | LicensedLift
  deriving Repr, DecidableEq

-- A packet's metrics
structure PacketMetrics where
  phi1 : ℚ
  gamma2 : ℚ

-- The mapping function
def terminalize (metrics : PacketMetrics) (budget_exhausted : Bool) (rule_exists : Bool) (policy_violation : Bool) : TerminalStatus :=
  if policy_violation = true then
    TerminalStatus.Refused
  else if rule_exists = false then
    TerminalStatus.NoRule
  else if budget_exhausted = true then
    TerminalStatus.BudgetUnknown
  else if metrics.phi1 ≤ 0 then
    TerminalStatus.ExactRepair
  else if metrics.gamma2 ≤ 0 then
    TerminalStatus.StabilizedSurvivor
  else
    TerminalStatus.OpenObstruction

-- Simple theorem confirming the mapping logic
theorem exact_repair_when_phi1_zero (m : PacketMetrics) (h : m.phi1 ≤ 0) :
  terminalize m false true false = TerminalStatus.ExactRepair := by
  dsimp [terminalize]
  simp [h]
