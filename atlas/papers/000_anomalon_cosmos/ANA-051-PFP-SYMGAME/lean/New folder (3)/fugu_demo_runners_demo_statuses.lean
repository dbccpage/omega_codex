namespace PfpDemoRunners

structure SchemaMetadata where
  schema : String
  authorityEffect : Option String
  title : String
  description : String
deriving Repr, DecidableEq

def demoRunnerStatusesSchema : SchemaMetadata :=
  { schema := "pfp.demo-runners-statuses.v1"
    authorityEffect := none
    title := "PFP Demo Runners Statuses and Attestations Taxonomy"
    description := "Authoritative lifecycle statuses and attestation modes for MSS-N demonstration runners." }

theorem demoRunnerStatusesSchema_authorityEffect :
    demoRunnerStatusesSchema.authorityEffect = none := rfl

inductive PfpStageStatus where
  | PASS
  | FAIL
  | STOPPED
  | SKIPPED
deriving Repr, DecidableEq

def PfpStageStatus.id : PfpStageStatus → String
  | .PASS => "PASS"
  | .FAIL => "FAIL"
  | .STOPPED => "STOPPED"
  | .SKIPPED => "SKIPPED"

def PfpStageStatus.description : PfpStageStatus → String
  | .PASS => "Stage execution passed all internal verification gates."
  | .FAIL => "Stage execution failed one or more assertions or verification checks."
  | .STOPPED => "Stage execution halted cleanly due to upstream termination or policy constraint."
  | .SKIPPED => "Stage execution skipped per run configuration or prerequisite condition."

def allPfpStageStatuses : List PfpStageStatus :=
  [PfpStageStatus.PASS, PfpStageStatus.FAIL, PfpStageStatus.STOPPED, PfpStageStatus.SKIPPED]

theorem pfpStageStatuses_exhaustive (s : PfpStageStatus) :
    s = PfpStageStatus.PASS ∨ s = PfpStageStatus.FAIL ∨
      s = PfpStageStatus.STOPPED ∨ s = PfpStageStatus.SKIPPED := by
  cases s <;> simp

theorem allPfpStageStatuses_length : allPfpStageStatuses.length = 4 := rfl

inductive ProposalStatus where
  | ACCEPTED
  | NON_DESCENT
  | TYPED_REFUSAL
  | OBSTRUCTION_FOUND
deriving Repr, DecidableEq

def ProposalStatus.id : ProposalStatus → String
  | .ACCEPTED => "ACCEPTED"
  | .NON_DESCENT => "NON_DESCENT"
  | .TYPED_REFUSAL => "TYPED_REFUSAL"
  | .OBSTRUCTION_FOUND => "OBSTRUCTION_FOUND"

def ProposalStatus.description : ProposalStatus → String
  | .ACCEPTED => "Candidate proposal accepted with certified boundary or topological descent."
  | .NON_DESCENT => "Candidate proposal rejected due to non-descent or energy increase."
  | .TYPED_REFUSAL => "Candidate proposal halted with an immutable typed refusal certificate."
  | .OBSTRUCTION_FOUND => "Candidate proposal encountered an unresolvable topological or algebraic obstruction."

def allProposalStatuses : List ProposalStatus :=
  [ProposalStatus.ACCEPTED, ProposalStatus.NON_DESCENT,
    ProposalStatus.TYPED_REFUSAL, ProposalStatus.OBSTRUCTION_FOUND]

theorem proposalStatuses_exhaustive (s : ProposalStatus) :
    s = ProposalStatus.ACCEPTED ∨ s = ProposalStatus.NON_DESCENT ∨
      s = ProposalStatus.TYPED_REFUSAL ∨ s = ProposalStatus.OBSTRUCTION_FOUND := by
  cases s <;> simp

theorem allProposalStatuses_length : allProposalStatuses.length = 4 := rfl

inductive ExecutionAttestationMode where
  | LIVE_PROVIDER
  | FIXTURE_REPLAY
deriving Repr, DecidableEq

def ExecutionAttestationMode.id : ExecutionAttestationMode → String
  | .LIVE_PROVIDER => "LIVE_PROVIDER"
  | .FIXTURE_REPLAY => "FIXTURE_REPLAY"

def ExecutionAttestationMode.isLive : ExecutionAttestationMode → Bool
  | .LIVE_PROVIDER => true
  | .FIXTURE_REPLAY => false

def ExecutionAttestationMode.description : ExecutionAttestationMode → String
  | .LIVE_PROVIDER => "Live external API provider dispatch under GATE_EXECUTION_HONESTY_001."
  | .FIXTURE_REPLAY => "Deterministic local replay from static JSON/YAML test fixtures."

def allExecutionAttestationModes : List ExecutionAttestationMode :=
  [ExecutionAttestationMode.LIVE_PROVIDER, ExecutionAttestationMode.FIXTURE_REPLAY]

theorem executionAttestationModes_exhaustive (m : ExecutionAttestationMode) :
    m = ExecutionAttestationMode.LIVE_PROVIDER ∨
      m = ExecutionAttestationMode.FIXTURE_REPLAY := by
  cases m <;> simp

theorem liveProvider_isLive :
    ExecutionAttestationMode.isLive ExecutionAttestationMode.LIVE_PROVIDER = true := rfl

theorem fixtureReplay_isNotLive :
    ExecutionAttestationMode.isLive ExecutionAttestationMode.FIXTURE_REPLAY = false := rfl

theorem allExecutionAttestationModes_length :
    allExecutionAttestationModes.length = 2 := rfl

structure RunnerStatusTaxonomy where
  pfpStageStatuses : List PfpStageStatus
  proposalStatuses : List ProposalStatus
  executionAttestationModes : List ExecutionAttestationMode
deriving Repr

def demoRunnerStatusTaxonomy : RunnerStatusTaxonomy :=
  { pfpStageStatuses := allPfpStageStatuses
    proposalStatuses := allProposalStatuses
    executionAttestationModes := allExecutionAttestationModes }

theorem demoRunnerStatusTaxonomy_executionAttestationModes :
    demoRunnerStatusTaxonomy.executionAttestationModes =
      [ExecutionAttestationMode.LIVE_PROVIDER, ExecutionAttestationMode.FIXTURE_REPLAY] := rfl

end PfpDemoRunners
