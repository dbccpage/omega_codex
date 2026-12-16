namespace PFP12Pilate

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

inductive RefusalCode where
  | COWARDICE_DETECTED
  | MOCK_DETECTED
  | SILENT_SKIP_DETECTED
  | SUPPRESSED_EXCEPTION_DETECTED
  | FALSE_SUCCESS_DETECTED
  | NONE
  deriving DecidableEq, Repr

structure InputSchema where
  pipelineStage : Int
  priorStageStatus : String
  hasMockInjection : Bool
  deriving Repr

structure ExecutionTrace where
  input : InputSchema
  downstreamCompletionReported : Bool
  silentSkipDetected : Bool
  suppressedExceptionDetected : Bool
  mockDetected : Bool
  deriving Repr

structure AuditResult where
  refusals : List RefusalCode
  accepted : Bool
  deriving Repr

structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateId : String := "PFP-12-PILATE"

def gateName : String := "Pontius Pilate Anti-Cowardice Audit (Integrity Guardian)"

def gateCharacter : String := "Pontius Pilate"

def gateRole : String := "Anti-Cowardice Auditor & Anti-Mock Integrity Guardian"

def authorityEffect : AuthorityEffect := AuthorityEffect.none

def gateVersion : String := "0.2.0"

def doctrine : String :=
  "Cowardice is the most terrible of all vices! Silent skips, mock assertions, and running away from failed stages are forbidden."

def objective : String :=
  "Expose and eliminate cowardice in the evaluation pipeline. Audit tests, runner scripts, and solver implementations for fake mocks, silent skips, suppressed exceptions, and superficial success flags."

def fences : List String :=
  [ "Zero Mock Tolerance: Cochain solvers and boundary evaluations must execute live exact calculations, never mocks."
  , "No Silent Skips: Tests must not silently skip failed checks or catch all exceptions without typed receipts."
  , "No False Success: If Stage 5 fails (e.g. MAP_UNDEFINED), the runner must NOT continue to Stage 8 and claim success."
  ]

def expectedBehavior : String :=
  "Audits the execution trace. If an upstream stage refused or failed, any attempt to report downstream completion triggers RefusalCode.COWARDICE_DETECTED."

def narrowestDefensibleClaim : String :=
  "Enforcing strict upstream error propagation prevents reporting false pipeline completion on corrupted state."

def nextTestNeeded : String :=
  "Simulate upstream MAP_UNDEFINED error and verify pipeline refuses rather than proceeding to subsequent stages."

def gateMetadata : GateMetadata :=
  { gateId := gateId
  , name := gateName
  , character := gateCharacter
  , role := gateRole
  , authorityEffect := authorityEffect
  , version := gateVersion
  , doctrine := doctrine
  , objective := objective
  , fences := fences
  , expectedBehavior := expectedBehavior
  , narrowestDefensibleClaim := narrowestDefensibleClaim
  , nextTestNeeded := nextTestNeeded
  }

def stage5MapUndefined : String := "MAP_UNDEFINED"

def upstreamFailedBool (status : String) : Bool :=
  status == "failed" || status == "refused" || status == stage5MapUndefined

def maybeCode (b : Bool) (c : RefusalCode) : List RefusalCode :=
  if b then [c] else []

def audit (t : ExecutionTrace) : AuditResult :=
  let mock := t.input.hasMockInjection || t.mockDetected
  let silent := t.silentSkipDetected
  let suppressed := t.suppressedExceptionDetected
  let cowardice := upstreamFailedBool t.input.priorStageStatus && t.downstreamCompletionReported
  let refusals :=
    maybeCode mock RefusalCode.MOCK_DETECTED ++
    maybeCode silent RefusalCode.SILENT_SKIP_DETECTED ++
    maybeCode suppressed RefusalCode.SUPPRESSED_EXCEPTION_DETECTED ++
    maybeCode cowardice RefusalCode.COWARDICE_DETECTED
  { refusals := refusals, accepted := refusals.isEmpty }

theorem authority_effect_none :
    gateMetadata.authorityEffect = AuthorityEffect.none := by
  rfl

theorem upstream_failure_downstream_completion_triggers_cowardice
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  sorry

theorem no_false_success_on_upstream_failure
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  sorry

theorem mock_injection_refused
    (t : ExecutionTrace)
    (hm : t.input.hasMockInjection = true) :
    List.Mem RefusalCode.MOCK_DETECTED (audit t).refusals := by
  sorry

theorem silent_skip_refused
    (t : ExecutionTrace)
    (hs : t.silentSkipDetected = true) :
    List.Mem RefusalCode.SILENT_SKIP_DETECTED (audit t).refusals := by
  sorry

theorem suppressed_exception_refused
    (t : ExecutionTrace)
    (he : t.suppressedExceptionDetected = true) :
    List.Mem RefusalCode.SUPPRESSED_EXCEPTION_DETECTED (audit t).refusals := by
  sorry

theorem stage5_map_undefined_blocks_stage8
    (t : ExecutionTrace)
    (h5 : t.input.priorStageStatus = stage5MapUndefined)
    (h8 : t.downstreamCompletionReported = true) :
    List.Mem RefusalCode.COWARDICE_DETECTED (audit t).refusals := by
  sorry

theorem narrowest_defensible_claim_holds
    (t : ExecutionTrace)
    (hup : upstreamFailedBool t.input.priorStageStatus = true)
    (hdown : t.downstreamCompletionReported = true) :
    (audit t).accepted = false := by
  sorry

end PFP12Pilate
