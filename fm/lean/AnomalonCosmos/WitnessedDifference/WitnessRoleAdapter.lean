namespace WitnessedDifference.WitnessRoleAdapter

inductive Role where
  | registration
  | distinction
  | residual
  | observation
  | evaluation
  | reaccess
  | receipt
  deriving DecidableEq

inductive GateDecision where
  | pass
  | scopeViolation

/-- A declaration identifies an ordered source and target. -/
def gate (source target : Role) (declared : List (Role × Role)) : GateDecision :=
  if source = target then .pass
  else if (source, target) ∈ declared then .pass
  else .scopeViolation

theorem same_role_passes_gate (role : Role) (declared : List (Role × Role)) :
    gate role role declared = .pass := by
  simp [gate]

theorem cross_role_passes_gate_iff_declared (source target : Role)
    (different : source ≠ target) (declared : List (Role × Role)) :
    gate source target declared = .pass ↔ (source, target) ∈ declared := by
  by_cases present : (source, target) ∈ declared <;> simp [gate, different, present]

theorem undeclared_cross_role_refuses (source target : Role)
    (different : source ≠ target) (declared : List (Role × Role))
    (missing : (source, target) ∉ declared) :
    gate source target declared = .scopeViolation := by
  simp [gate, different, missing]

end WitnessedDifference.WitnessRoleAdapter
