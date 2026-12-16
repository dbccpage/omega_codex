inductive PfpTerminal where
  | Exact
  | Verified
  | VerifiedWithResiduals
  | StabilizedSurvivor
  | NeedsExternalOracle
  | OpenObstruction
  | BlockedByEvidence
  | InfrastructureFailure
  | Refused
  | BudgetExhausted
  deriving DecidableEq, Repr

inductive RoutingTerminal where
  | CheckPassed
  | RequiresLift
  | Refusal
  | Refused
  | BudgetUnknown
  deriving DecidableEq, Repr

def routeTerminal : PfpTerminal → RoutingTerminal
  | .Exact => .CheckPassed
  | .Verified => .CheckPassed
  | .VerifiedWithResiduals => .CheckPassed
  | .StabilizedSurvivor => .RequiresLift
  | .NeedsExternalOracle => .RequiresLift
  | .OpenObstruction => .Refusal
  | .BlockedByEvidence => .Refusal
  | .InfrastructureFailure => .Refusal
  | .Refused => .Refused
  | .BudgetExhausted => .BudgetUnknown

def IsObstruction (r : RoutingTerminal) : Prop :=
  r = .Refusal

theorem route_Exact :
    routeTerminal .Exact = .CheckPassed := rfl

theorem route_Verified :
    routeTerminal .Verified = .CheckPassed := rfl

theorem route_VerifiedWithResiduals :
    routeTerminal .VerifiedWithResiduals = .CheckPassed := rfl

theorem route_StabilizedSurvivor :
    routeTerminal .StabilizedSurvivor = .RequiresLift := rfl

theorem route_NeedsExternalOracle :
    routeTerminal .NeedsExternalOracle = .RequiresLift := rfl

theorem route_OpenObstruction :
    routeTerminal .OpenObstruction = .Refusal := rfl

theorem route_BlockedByEvidence :
    routeTerminal .BlockedByEvidence = .Refusal := rfl

theorem route_InfrastructureFailure :
    routeTerminal .InfrastructureFailure = .Refusal := rfl

theorem route_Refused :
    routeTerminal .Refused = .Refused := rfl

theorem route_BudgetExhausted :
    routeTerminal .BudgetExhausted = .BudgetUnknown := rfl

theorem budget_exhausted_not_obstruction :
    ¬ IsObstruction (routeTerminal .BudgetExhausted) := by
  simp [IsObstruction, routeTerminal]

structure TerminalRouting where
  route : PfpTerminal → RoutingTerminal
  budget_exhausted_route : route .BudgetExhausted = .BudgetUnknown
  budget_exhausted_not_obstruction : ¬ IsObstruction (route .BudgetExhausted)

def canonicalTerminalRouting : TerminalRouting where
  route := routeTerminal
  budget_exhausted_route := route_BudgetExhausted
  budget_exhausted_not_obstruction := budget_exhausted_not_obstruction

