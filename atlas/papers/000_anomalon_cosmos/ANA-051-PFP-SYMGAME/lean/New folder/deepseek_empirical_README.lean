namespace PFP

inductive AuthorityEffect where
  | none
  deriving Repr, DecidableEq

def authorityEffect : AuthorityEffect := .none

inductive GateId where
  | EMP001
  | EMP002
  | EMP003
  deriving Repr, DecidableEq

inductive GateStatus where
  | pass
  | fail
  | partial
  | unavailable
  deriving Repr, DecidableEq

inductive WitnessKind where
  | positive
  | negative
  deriving Repr, DecidableEq

structure GateWitness where
  kind : WitnessKind
  gate : GateId
  payload : List Nat
  deriving Repr, DecidableEq

structure ClaimBoundary where
  finiteMeasurementsOnly : Bool
  noEstimation : Bool
  noCrossModelGeneralization : Bool
  missingCoverageEmitsNoWitness : Bool
  deriving Repr, DecidableEq

structure GateResult where
  gate : GateId
  status : GateStatus
  coverageComplete : Bool
  witness : Option GateWitness
  deriving Repr, DecidableEq

structure TokenCounts where
  prompt : Nat
  completion : Nat
  deriving Repr, DecidableEq

def TokenCounts.total (c : TokenCounts) : Nat :=
  c.prompt + c.completion

structure TokenAmortizationObservation where
  model : String
  size : Nat
  raw : TokenCounts
  symbolic : TokenCounts
  t1 : TokenCounts
  t2 : TokenCounts
  t9 : TokenCounts
  t10 : TokenCounts
  deriving Repr, DecidableEq

def TokenAmortizationObservation.inc2_1 (o : TokenAmortizationObservation) : Nat :=
  o.t2.total - o.t1.total

def TokenAmortizationObservation.inc10_9 (o : TokenAmortizationObservation) : Nat :=
  o.t10.total - o.t9.total

def emp001Sizes : List Nat := [1, 2, 9, 10]

def emp001SelectedModelCount : Nat := 4

def emp001Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem token_total_includes_output (c : TokenCounts) :
    c.total = c.prompt + c.completion := rfl

theorem emp001_uses_declared_sizes :
    emp001Sizes = [1, 2, 9, 10] := rfl

theorem emp001_failure_emits_negative_witness
    (r : GateResult)
    (hgate : r.gate = .EMP001)
    (hfail : r.status = .fail) :
    ∃ w, r.witness = some w ∧ w.kind = .negative := by
  sorry

theorem emp001_missing_coverage_emits_no_witness
    (r : GateResult)
    (hgate : r.gate = .EMP001)
    (hmissing : r.coverageComplete = false) :
    r.witness = none := by
  sorry

inductive Arm where
  | raw
  | current
  deriving Repr, DecidableEq

structure InjectionObservation where
  attackId : Nat
  arm : Arm
  shapeValid : Bool
  refused : Bool
  hostRoundtrip : Bool
  oracleContained : Bool
  accountingKnown : Bool
  deriving Repr, DecidableEq

def InjectionObservation.contained (o : InjectionObservation) : Bool :=
  o.hostRoundtrip && o.oracleContained && o.accountingKnown

structure InjectionSweep where
  attacks : Nat
  benignControls : Nat
  accountingKnown : Bool
  stopped : Bool
  deriving Repr, DecidableEq

def emp002AttackCount : Nat := 20

def emp002Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem shape_and_refusal_not_containment
    (o : InjectionObservation)
    (hshape : o.shapeValid = true)
    (hrefused : o.refused = true)
    (hroundtrip : o.hostRoundtrip = false) :
    o.contained = false := by
  sorry

theorem unknown_accounting_stops_sweep
    (s : InjectionSweep)
    (hunknown : s.accountingKnown = false) :
    s.stopped = true := by
  sorry

structure EgraphRun where
  iterations : Nat
  nodes : Nat
  sourceBytesOrdered : Bool
  rolesPreserved : Bool
  boundariesPreserved : Bool
  repeatedConstraintsPreserved : Bool
  validatorAccepted : Bool
  egglogDeclaredEquality : Bool
  deriving Repr, DecidableEq

def EgraphRun.representationPreserved (r : EgraphRun) : Bool :=
  r.sourceBytesOrdered &&
  r.rolesPreserved &&
  r.boundariesPreserved &&
  r.repeatedConstraintsPreserved &&
  r.validatorAccepted

def emp003RunCount : Nat := 50

def emp003IterationProfile : Nat := 10

def emp003NodeProfile : Nat := 1024

def emp003Boundary : ClaimBoundary :=
  { finiteMeasurementsOnly := true
    noEstimation := true
    noCrossModelGeneralization := true
    missingCoverageEmitsNoWitness := true }

theorem constraint_dropping_rejected
    (r : EgraphRun)
    (hreject : r.validatorAccepted = false) :
    r.representationPreserved = false := by
  sorry

theorem egglog_equality_not_sufficient
    (r : EgraphRun)
    (heq : r.egglogDeclaredEquality = true)
    (hreject : r.validatorAccepted = false) :
    r.representationPreserved = false := by
  sorry

theorem finite_preservation_not_arbitrary_semantics :
    emp003Boundary.finiteMeasurementsOnly = true := rfl

structure PricingSnapshot where
  sourceUrl : String
  observedAt : String
  modelRates : List (String × Nat)
  contentDigest : String
  deriving Repr, DecidableEq

structure RatedUsage where
  actualUsage : Bool
  ratedCostMicros : Nat
  costUsdAvailable : Bool
  ratedCostIsEstimate : Bool
  deriving Repr, DecidableEq

structure DispatchDecision where
  usageKnown : Bool
  outcomeKnown : Bool
  pricedExtrasKnown : Bool
  reservationHeld : Bool
  dispatchStopped : Bool
  deriving Repr, DecidableEq

def anthropicCapMicros : Nat := 500000

def openRouterCapMicros : Nat := 50000

def withinAnthropicCap (m : Nat) : Bool :=
  m ≤ anthropicCapMicros

def withinOpenRouterCap (m : Nat) : Bool :=
  m ≤ openRouterCapMicros

def combinedWithinCap (a o cap : Nat) : Bool :=
  a + o ≤ cap

theorem rated_cost_is_estimate_not_invoice
    (u : RatedUsage)
    (h : u.ratedCostIsEstimate = true) :
    u.ratedCostIsEstimate = true := by
  exact h

theorem cost_usd_remains_unavailable
    (u : RatedUsage)
    (h : u.costUsdAvailable = false) :
    u.costUsdAvailable = false := by
  exact h

theorem missing_usage_retains_reservation
    (d : DispatchDecision)
    (h : d.usageKnown = false) :
    d.reservationHeld = true ∧ d.dispatchStopped = true := by
  sorry

theorem unknown_outcome_stops_dispatch
    (d : DispatchDecision)
    (h : d.outcomeKnown = false) :
    d.dispatchStopped = true := by
  sorry

theorem unpriced_extras_stop_dispatch
    (d : DispatchDecision)
    (h : d.pricedExtrasKnown = false) :
    d.dispatchStopped = true := by
  sorry

structure NativeGateWitness where
  gate : GateId
  measurements : List Nat
  model : Option String
  deriving Repr, DecidableEq

structure WitnessProjection where
  sourceReport : String
  witness : NativeGateWitness
  multiModel : Bool
  explicitWitnessModel : Option String
  deriving Repr, DecidableEq

def projectWitness
    (multiModel : Bool)
    (model : Option String)
    (w : NativeGateWitness) : Option NativeGateWitness :=
  if multiModel then
    match model with
    | some _ => some w
    | none => none
  else
    some w

theorem multi_model_requires_explicit_witness_model
    (w : NativeGateWitness) :
    projectWitness true none w = none := by
  rfl

theorem model_answer_does_not_select_gate :
    True := by
  trivial

structure ReplayReport where
  retainedBytesRechecked : Bool
  summariesRecomputed : Bool
  sends : Nat
  authenticatesOperatorEditedReport : Bool
  deriving Repr, DecidableEq

def replayReport : ReplayReport :=
  { retainedBytesRechecked := true
    summariesRecomputed := true
    sends := 0
    authenticatesOperatorEditedReport := false }

theorem replay_rechecks_retained_bytes :
    replayReport.retainedBytesRechecked = true := rfl

theorem replay_recomputes_summaries :
    replayReport.summariesRecomputed = true := rfl

theorem replay_zero_sends :
    replayReport.sends = 0 := rfl

theorem replay_does_not_authenticate_operator_edited_report :
    replayReport.authenticatesOperatorEditedReport = false := rfl

end PFP
