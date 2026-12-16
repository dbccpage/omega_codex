inductive AuthorityEffect where
  | noAuthority
deriving Repr, DecidableEq

inductive Cluster where
  | carrierAndRepresentation
deriving Repr, DecidableEq

inductive Phase where
  | beforeCalculation
  | duringCalculation
  | afterCalculation
deriving Repr, DecidableEq

inductive ProbeStrategy where
  | R1
deriving Repr, DecidableEq

inductive ProbeTarget where
  | intermediateReasoningTrace
  | scratchpad
  | inputBoundary
deriving Repr, DecidableEq

inductive BoundaryProbeError where
  | ungroundedHeuristicJump
  | missingDeclaration
  | categoryError
deriving Repr, DecidableEq

structure Mode06 where
  id : Nat
  cluster : Cluster
  authorityEffect : AuthorityEffect
  phase : Phase
  strategy : ProbeStrategy
deriving Repr, DecidableEq

def mode06 : Mode06 :=
  { id := 6
    cluster := Cluster.carrierAndRepresentation
    authorityEffect := AuthorityEffect.noAuthority
    phase := Phase.beforeCalculation
    strategy := ProbeStrategy.R1 }

inductive CarrierSpace where
  | K
  | R
  | Z
deriving Repr, DecidableEq

inductive DomainMeasure where
  | dx
  | countingMeasure
  | differentialForm
deriving Repr, DecidableEq

inductive OperatorKind where
  | continuousAntiderivative
  | discreteCoboundaryDifference
deriving Repr, DecidableEq

inductive BoundaryKind where
  | discrete
  | continuous
deriving Repr, DecidableEq

structure BoundaryVerification where
  intervalEndpoints : BoundaryKind
  domainElements : BoundaryKind
deriving Repr, DecidableEq

structure PreDeclaration where
  carrierSpace : CarrierSpace
  domainMeasure : DomainMeasure
  operatorTyping : OperatorKind
  boundaryVerification : BoundaryVerification
deriving Repr, DecidableEq

inductive PreservedItem where
  | seedQuestion
  | policyBoundary
  | evidenceCeiling
  | terminalTarget
  | allowedTransforms
deriving Repr, DecidableEq

def requiredPreservedItems : List PreservedItem :=
  [ PreservedItem.seedQuestion
  , PreservedItem.policyBoundary
  , PreservedItem.evidenceCeiling
  , PreservedItem.terminalTarget
  , PreservedItem.allowedTransforms
  ]

structure BoundaryCheckReceipt where
  local_valid : Bool
  global_valid : Bool
  boundary_violation : Bool
  preserved : List PreservedItem
deriving Repr, DecidableEq

inductive DownstreamAction where
  | proceed
  | halt
deriving Repr, DecidableEq

def downstreamAction (r : BoundaryCheckReceipt) : DownstreamAction :=
  match r.boundary_violation with
  | true => DownstreamAction.halt
  | false => DownstreamAction.proceed

theorem boundary_violation_halts
    (r : BoundaryCheckReceipt)
    (h : r.boundary_violation = true) :
    downstreamAction r = DownstreamAction.halt := by
  simp [downstreamAction, h]

theorem no_boundary_violation_proceeds
    (r : BoundaryCheckReceipt)
    (h : r.boundary_violation = false) :
    downstreamAction r = DownstreamAction.proceed := by
  simp [downstreamAction, h]

def exampleBoundaryViolationReceipt : BoundaryCheckReceipt :=
  { local_valid := false
    global_valid := false
    boundary_violation := true
    preserved := requiredPreservedItems }

theorem example_boundary_violation_halts :
    downstreamAction exampleBoundaryViolationReceipt = DownstreamAction.halt := by
  rfl

theorem example_boundary_violation_preserves_required :
    exampleBoundaryViolationReceipt.preserved = requiredPreservedItems := rfl

theorem example_receipt_matches_schema :
    exampleBoundaryViolationReceipt.local_valid = false ∧
    exampleBoundaryViolationReceipt.global_valid = false ∧
    exampleBoundaryViolationReceipt.boundary_violation = true ∧
    exampleBoundaryViolationReceipt.preserved = requiredPreservedItems := by
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  refine ⟨rfl, ?_⟩
  rfl

inductive EvaluationPermit where
  | permitted
  | denied
deriving Repr, DecidableEq

def permitEvaluation (p : Option PreDeclaration) : EvaluationPermit :=
  match p with
  | some _ => EvaluationPermit.permitted
  | none => EvaluationPermit.denied

theorem no_predeclaration_denies_evaluation :
    permitEvaluation (none : Option PreDeclaration) = EvaluationPermit.denied := rfl

theorem predeclaration_permits_evaluation (p : PreDeclaration) :
    permitEvaluation (some p) = EvaluationPermit.permitted := rfl

theorem permitted_evaluation_has_predeclaration
    (p : Option PreDeclaration)
    (h : permitEvaluation p = EvaluationPermit.permitted) :
    ∃ d : PreDeclaration, p = some d := by
  cases p with
  | none =>
      exfalso
      simpa [permitEvaluation] using h
  | some d =>
      exact ⟨d, rfl⟩

structure BoundaryProbe where
  target : ProbeTarget
  declaration : PreDeclaration
  receipt : BoundaryCheckReceipt
  detectedErrors : List BoundaryProbeError
deriving Repr, DecidableEq

theorem boundary_probe_is_pre_calculation :
    mode06.phase = Phase.beforeCalculation := rfl

structure Candidate where
  identifier : Nat
deriving Repr, DecidableEq

structure OptimizerScore where
  value : Int
deriving Repr, DecidableEq

inductive ReleaseAuthority where
  | granted
  | notGranted
deriving Repr, DecidableEq

def optimizerScoreReleaseAuthority (_ : OptimizerScore) : ReleaseAuthority :=
  ReleaseAuthority.notGranted

def optimizerScoreBypassesValidator (_ : OptimizerScore) : Bool := false

theorem optimizer_score_cannot_grant_release_authority
    (s : OptimizerScore) :
    optimizerScoreReleaseAuthority s = ReleaseAuthority.notGranted := rfl

theorem optimizer_score_cannot_bypass_boundary_validator
    (s : OptimizerScore) :
    optimizerScoreBypassesValidator s = false := rfl

theorem optimizer_score_has_no_release_or_bypass_power
    (s : OptimizerScore) :
    optimizerScoreReleaseAuthority s = ReleaseAuthority.notGranted ∧
    optimizerScoreBypassesValidator s = false := by
  exact ⟨rfl, rfl⟩

inductive AdapterRole where
  | candidateGeneratorAndEvaluator
deriving Repr, DecidableEq

inductive AdapterCapability where
  | generateCandidate
  | evaluateCandidate
  | grantReleaseAuthority
  | bypassBoundaryValidator
deriving Repr, DecidableEq

def adapterAllowedCapability : AdapterCapability -> Bool
  | AdapterCapability.generateCandidate => true
  | AdapterCapability.evaluateCandidate => true
  | AdapterCapability.grantReleaseAuthority => false
  | AdapterCapability.bypassBoundaryValidator => false

theorem adapter_cannot_grant_or_bypass :
    adapterAllowedCapability AdapterCapability.grantReleaseAuthority = false ∧
    adapterAllowedCapability AdapterCapability.bypassBoundaryValidator = false := by
  exact ⟨rfl, rfl⟩

structure RewriteRequest where
  source : String
  target : String
deriving Repr, DecidableEq

inductive JsonSchemaValidation where
  | valid
  | invalid
deriving Repr, DecidableEq

structure CandidateTrace where
  candidate : Candidate
  trace : List String
deriving Repr, DecidableEq

structure ValidatedCandidateTrace where
  trace : CandidateTrace
  rewriteRequest : RewriteRequest
  schemaValidation : JsonSchemaValidation
  schemaValid : schemaValidation = JsonSchemaValidation.valid

theorem validated_candidate_trace_has_valid_schema
    (v : ValidatedCandidateTrace) :
    v.schemaValidation = JsonSchemaValidation.valid :=
  v.schemaValid

structure ContractBoundAdapter where
  generateCandidate : Candidate -> CandidateTrace
  evaluateCandidate : CandidateTrace -> Option ValidatedCandidateTrace

def adapterRole (_ : ContractBoundAdapter) : AdapterRole :=
  AdapterRole.candidateGeneratorAndEvaluator

theorem contract_bound_adapter_role
    (a : ContractBoundAdapter) :
    adapterRole a = AdapterRole.candidateGeneratorAndEvaluator := rfl

theorem candidate_trace_must_be_validated
    (a : ContractBoundAdapter)
    (t : CandidateTrace)
    (h : (a.evaluateCandidate t).isSome = true) :
    ∃ v : ValidatedCandidateTrace, a.evaluateCandidate t = some v := by
  cases hv : a.evaluateCandidate t with
  | none =>
      simp [hv] at h
  | some v =>
      exact ⟨v, hv⟩

theorem adapter_evaluation_yields_validated_trace
    (a : ContractBoundAdapter)
    (t : CandidateTrace)
    (v : ValidatedCandidateTrace)
    (_h : a.evaluateCandidate t = some v) :
    v.schemaValidation = JsonSchemaValidation.valid :=
  v.schemaValid

theorem adapter_is_candidate_generator_and_evaluator
    (a : ContractBoundAdapter) :
    adapterRole a = AdapterRole.candidateGeneratorAndEvaluator :=
  contract_bound_adapter_role a
