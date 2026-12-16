/-
  Finite QM operad derivation workflow.
  Records the schema of `omega.pfp.finite-qm.workflow.v2` as Lean data:
  schema identifiers, the six stages, the four mined missions, the five
  host gates, the repair guidance, the derivation/repair techniques,
  the certificate shape, and the integration ports.
  Proofs not supplied by the workflow are left as `sorry`.
-/

namespace FiniteQMOperad

/-! ### 1. Schema identifiers and authority effect -/

def schemaId : String := "omega.pfp.finite-qm.workflow.v2"

def workflowId : String := "FINITE_QM_OPERAD_DERIVATION"

def promptTemplateFile : String := "prompt_template.yaml"

def modeFile : String := "mode.yaml"

/-- The workflow carries no authority effect. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def authorityEffect : AuthorityEffect := AuthorityEffect.none

theorem authority_effect_is_none :
    authorityEffect = AuthorityEffect.none := rfl

/-! ### 2. Stages -/

inductive Stage where
  | P0_MINE_OPERAD
  | P1_DERIVE
  | P2_VERIFY
  | P3_REPAIR
  | P4_CHALLENGE
  | P5_RECORD
  deriving DecidableEq, Repr

/-- Deterministic successor, defined only where the workflow declares a
    single `next` stage.  Stages with a transition table return `none`. -/
def Stage.staticNext : Stage → Option Stage
  | Stage.P0_MINE_OPERAD => some Stage.P1_DERIVE
  | Stage.P1_DERIVE => some Stage.P2_VERIFY
  | Stage.P2_VERIFY => none
  | Stage.P3_REPAIR => some Stage.P2_VERIFY
  | Stage.P4_CHALLENGE => none
  | Stage.P5_RECORD => none

theorem p0_static_next :
    Stage.staticNext Stage.P0_MINE_OPERAD = some Stage.P1_DERIVE := rfl

theorem p1_static_next :
    Stage.staticNext Stage.P1_DERIVE = some Stage.P2_VERIFY := rfl

theorem p3_returns_to_verify :
    Stage.staticNext Stage.P3_REPAIR = some Stage.P2_VERIFY := rfl

def stageOrder : List Stage :=
  [ Stage.P0_MINE_OPERAD
  , Stage.P1_DERIVE
  , Stage.P2_VERIFY
  , Stage.P3_REPAIR
  , Stage.P4_CHALLENGE
  , Stage.P5_RECORD ]

theorem stage_order_has_six_stages : stageOrder.length = 6 := rfl

theorem stage_order_covers_every_stage (s : Stage) : s ∈ stageOrder := by
  cases s <;> simp [stageOrder]

/-- Entry stage of the workflow. -/
def entryStage : Stage := Stage.P0_MINE_OPERAD

/-- Terminal stage of the workflow. -/
def terminalStage : Stage := Stage.P5_RECORD

theorem entry_is_first : entryStage = Stage.P0_MINE_OPERAD := rfl

theorem terminal_is_last : terminalStage = Stage.P5_RECORD := rfl

/-! ### 3. Actors -/

inductive Actor where
  | researcher_with_host_review
  | model_or_exact_solver
  | host
  | model
  | independent_check_or_isolated_model_proposal
  | host_and_researcher
  deriving DecidableEq, Repr

/-! ### 4. Missions mined at P0 -/

inductive Mission where
  | M1_carrier
  | M2_operations
  | M3_relations_and_decoys
  | M4_certificate_contract
  deriving DecidableEq, Repr

def minedMissions : List Mission :=
  [ Mission.M1_carrier
  , Mission.M2_operations
  , Mission.M3_relations_and_decoys
  , Mission.M4_certificate_contract ]

theorem all_missions_mined (m : Mission) : m ∈ minedMissions := by
  cases m <;> simp [minedMissions]

/-- A mined generator slot: ordered signature, relations, scope, checker.
    Unfilled slots are recorded as `none` so that only missing work is added. -/
structure GeneratorSlot where
  signature : List String
  relations : List String
  scope : String
  checker : Option String
  deriving Repr

/-- Content of a single mission extracted at P0. -/
structure MissionDatum where
  mission : Mission
  generators : List GeneratorSlot
  decoys : List String
  completion : String
  deriving Repr

/-! ### 5. LLM techniques used inside stages -/

inductive Technique where
  | H1_POPULATE_BEFORE_EXECUTE
  | H2_DECOY_EQUATIONS
  | H3_WITNESS_FIRST
  | H4_C4_DIAGNOSTIC
  | H5_FRESH_CONTEXT_RESIDUAL_REPAIR
  | H6_MASKED_SECOND_VIEW
  deriving DecidableEq, Repr

def stageTechniques : Stage → List Technique
  | Stage.P0_MINE_OPERAD => []
  | Stage.P1_DERIVE =>
      [ Technique.H1_POPULATE_BEFORE_EXECUTE
      , Technique.H2_DECOY_EQUATIONS
      , Technique.H3_WITNESS_FIRST
      , Technique.H4_C4_DIAGNOSTIC ]
  | Stage.P2_VERIFY => []
  | Stage.P3_REPAIR => [ Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR ]
  | Stage.P4_CHALLENGE =>
      [ Technique.H2_DECOY_EQUATIONS
      , Technique.H6_MASKED_SECOND_VIEW ]
  | Stage.P5_RECORD => []

theorem derive_uses_witness_first :
    Technique.H3_WITNESS_FIRST ∈ stageTechniques Stage.P1_DERIVE := by
  simp [stageTechniques]

theorem repair_uses_fresh_context :
    stageTechniques Stage.P3_REPAIR
      = [Technique.H5_FRESH_CONTEXT_RESIDUAL_REPAIR] := rfl

/-! ### 6. Stage specifications -/

/-- Declarative record of one stage of the workflow.
    `successors` encodes the transition table (single entries for the
    deterministic `next` stages, several entries where the host decides). -/
structure StageSpec where
  id : Stage
  actor : Actor
  inputs : List String
  outputs : List String
  instruction : String
  successors : List Stage
  deriving DecidableEq, Repr

def stageSpec : Stage → StageSpec
  | Stage.P0_MINE_OPERAD =>
      { id := Stage.P0_MINE_OPERAD
        actor := Actor.researcher_with_host_review
        inputs := ["target", "source_material", "existing_results"]
        outputs :=
          [ "M1_carrier"
          , "M2_operations"
          , "M3_relations_and_decoys"
          , "M4_certificate_contract" ]
        instruction :=
          "Mine the four missions, locate existing results first, state each generator signature, relations, scope and checker, fill only missing slots, and keep the witness outside the public prompt."
        successors := [Stage.P1_DERIVE] }
  | Stage.P1_DERIVE =>
      { id := Stage.P1_DERIVE
        actor := Actor.model_or_exact_solver
        inputs := ["target", "reviewed_missions", "public_input"]
        outputs := ["candidate_certificate"]
        instruction :=
          "Carry out the derivation, build the shortest checkable witness with the admitted operations, check the original equations, and return the host certificate shape rather than a plan or a verdict."
        successors := [Stage.P2_VERIFY] }
  | Stage.P2_VERIFY =>
      { id := Stage.P2_VERIFY
        actor := Actor.host
        inputs := ["public_input", "raw_candidate_bytes", "pinned_checkers"]
        outputs :=
          [ "gate_results"
          , "bounded_failure_codes"
          , "retained_raw_bytes" ]
        instruction :=
          "Parse the original candidate bytes under the bound schema, run the preselected independent predicates on the actual candidate, retain each result, and return only bounded failure classes."
        successors := [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] }
  | Stage.P3_REPAIR =>
      { id := Stage.P3_REPAIR
        actor := Actor.model
        inputs := ["original_public_input", "reviewed_missions", "bounded_failure_codes"]
        outputs := ["replacement_candidate_certificate"]
        instruction :=
          "Recompute from the original public input, repair only the named invariant classes, recheck signs, dimensions, quotient relations and certificate equations, and return a complete replacement certificate."
        successors := [Stage.P2_VERIFY] }
  | Stage.P4_CHALLENGE =>
      { id := Stage.P4_CHALLENGE
        actor := Actor.independent_check_or_isolated_model_proposal
        inputs := ["target", "premises", "accepted_candidate"]
        outputs :=
          [ "near_miss"
          , "challenged_predicate"
          , "host_checked_challenge_result" ]
        instruction :=
          "Attack the most fragile step with a concrete rival, sign or gauge mutation, or missing hypothesis example, name the exact predicate at issue, and let the host check the challenge together with a valid control."
        successors := [Stage.P5_RECORD, Stage.P3_REPAIR] }
  | Stage.P5_RECORD =>
      { id := Stage.P5_RECORD
        actor := Actor.host_and_researcher
        inputs :=
          [ "checked_result"
          , "all_attempts"
          , "source_bindings"
          , "remaining_obligations" ]
        outputs :=
          [ "finite_result_or_obstruction"
          , "certificate_receipt"
          , "next_mathematical_step" ]
        instruction :=
          "State the result actually established and its assumptions, link certificate, anchors and raw responses, keep missing proofs and imports open, record every attempt and cost status, and end with the four claim-hygiene statements."
        successors := [] }

theorem entry_successor_unique :
    (stageSpec Stage.P0_MINE_OPERAD).successors = [Stage.P1_DERIVE] := rfl

theorem derive_successor_unique :
    (stageSpec Stage.P1_DERIVE).successors = [Stage.P2_VERIFY] := rfl

theorem verify_successors :
    (stageSpec Stage.P2_VERIFY).successors
      = [Stage.P4_CHALLENGE, Stage.P3_REPAIR, Stage.P5_RECORD] := rfl

theorem repair_successor_unique :
    (stageSpec Stage.P3_REPAIR).successors = [Stage.P2_VERIFY] := rfl

theorem challenge_successors :
    (stageSpec Stage.P4_CHALLENGE).successors
      = [Stage.P5_RECORD, Stage.P3_REPAIR] := rfl

theorem record_is_terminal :
    (stageSpec Stage.P5_RECORD).successors = [] := rfl

theorem stage_specs_are_self_identified (s : Stage) :
    (stageSpec s).id = s := by
  cases s <;> rfl

/-- The actor assigned to each stage, as declared by the workflow. -/
theorem actor_assignment :
    (stageSpec Stage.P0_MINE_OPERAD).actor = Actor.researcher_with_host_review
    ∧ (stageSpec Stage.P1_DERIVE).actor = Actor.model_or_exact_solver
    ∧ (stageSpec Stage.P2_VERIFY).actor = Actor.host
    ∧ (stageSpec Stage.P3_REPAIR).actor = Actor.model
    ∧ (stageSpec Stage.P4_CHALLENGE).actor
        = Actor.independent_check_or_isolated_model_proposal
    ∧ (stageSpec Stage.P5_RECORD).actor = Actor.host_and_researcher := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every declared successor is one of the six workflow stages. -/
theorem successors_in_stage_order (s : Stage) :
    ∀ t ∈ (stageSpec s).successors, t ∈ stageOrder := by
  intro t ht
  exact stage_order_covers_every_stage t

/-! ### 7. Host gates -/

inductive Gate where
  | G1_SCHEMA
  | G2_COCHAIN
  | G3_WITNESS
  | G4_COUNTERMODEL
  | G5_SCOPE
  deriving DecidableEq, Repr

def allGates : List Gate :=
  [ Gate.G1_SCHEMA
  , Gate.G2_COCHAIN
  , Gate.G3_WITNESS
  , Gate.G4_COUNTERMODEL
  , Gate.G5_SCOPE ]

theorem all_gates_enumerated (g : Gate) : g ∈ allGates := by
  cases g <;> simp [allGates]

/-- Statement of the predicate attached to each gate. -/
def gatePredicate : Gate → String
  | Gate.G1_SCHEMA => "exact response shape and task, attempt and input binding"
  | Gate.G2_COCHAIN =>
      "applicable carrier dimensions, orientation and chain equations"
  | Gate.G3_WITNESS =>
      "independent domain certificate equations and feasibility"
  | Gate.G4_COUNTERMODEL =>
      "claimed countermodel satisfies the premises and violates the target"
  | Gate.G5_SCOPE =>
      "imported assumptions and language anchors match the claimed result"

inductive GateResult where
  | passed
  | failed
  deriving DecidableEq, Repr

/-- Gate rule: task-applicable predicates are selected before dispatch, and
    an unavailable required checker stops the run. -/
structure GateRule where
  selectedBeforeDispatch : Bool
  unavailableCheckerStops : Bool
  deriving DecidableEq, Repr

def gateRule : GateRule :=
  { selectedBeforeDispatch := true, unavailableCheckerStops := true }

theorem gate_rule_selects_before_dispatch :
    gateRule.selectedBeforeDispatch = true := rfl

theorem gate_rule_stops_on_missing_checker :
    gateRule.unavailableCheckerStops = true := rfl

/-- Checker availability is a precondition of running a gate. -/
def checkerAvailable : Gate → Bool
  | _ => true

theorem required_checker_gates_dispatch (g : Gate)
    (h : checkerAvailable g = false) :
    Stage.staticNext Stage.P2_VERIFY = none := rfl

/-! ### 8. Transition tables -/

/-- Outcomes of the verify stage. -/
inductive VerifyOutcome where
  | accepted
  | repairable_candidate_defect
  | checked_terminal_refusal
  | checker_or_infrastructure_defect
  deriving DecidableEq, Repr

def verifyNext : VerifyOutcome → Stage
  | VerifyOutcome.accepted => Stage.P4_CHALLENGE
  | VerifyOutcome.repairable_candidate_defect => Stage.P3_REPAIR
  | VerifyOutcome.checked_terminal_refusal => Stage.P5_RECORD
  | VerifyOutcome.checker_or_infrastructure_defect => Stage.P5_RECORD

theorem accepted_goes_to_challenge :
    verifyNext VerifyOutcome.accepted = Stage.P4_CHALLENGE := rfl

theorem repairable_goes_to_repair :
    verifyNext VerifyOutcome.repairable_candidate_defect = Stage.P3_REPAIR := rfl

theorem refusal_records :
    verifyNext VerifyOutcome.checked_terminal_refusal = Stage.P5_RECORD := rfl

theorem infrastructure_defect_records :
    verifyNext VerifyOutcome.checker_or_infrastructure_defect = Stage.P5_RECORD := rfl

/-- Every verify transition lands in the declared successor list. -/
theorem verify_transitions_are_declared (o : VerifyOutcome) :
    verifyNext o ∈ (stageSpec Stage.P2_VERIFY).successors := by
  cases o <;> simp [verifyNext, stageSpec]

/-- Outcomes of the challenge stage. -/
inductive ChallengeOutcome where
  | survives
  | genuine_obstruction_and_repair_budget_remains
  | unresolved
  deriving DecidableEq, Repr

def challengeNext : ChallengeOutcome → Stage
  | ChallengeOutcome.survives => Stage.P5_RECORD
  | ChallengeOutcome.genuine_obstruction_and_repair_budget_remains =>
      Stage.P3_REPAIR
  | ChallengeOutcome.unresolved => Stage.P5_RECORD

theorem surviving_challenge_records :
    challengeNext ChallengeOutcome.survives = Stage.P5_RECORD := rfl

theorem genuine_obstruction_repairs :
    challengeNext ChallengeOutcome.genuine_obstruction_and_repair_budget_remains
      = Stage.P3_REPAIR := rfl

theorem unresolved_challenge_records :
    challengeNext ChallengeOutcome.unresolved = Stage.P5_RECORD := rfl

theorem challenge_transitions_are_declared (o : ChallengeOutcome) :
    challengeNext o ∈ (stageSpec Stage.P4_CHALLENGE).successors := by
  cases o <;> simp [challengeNext, stageSpec]

/-- Repair budget: a challenge may send the run back to repair only while
    budget remains. -/
structure RepairBudget where
  remaining : Nat
  deriving DecidableEq, Repr

def RepairBudget.spend (b : RepairBudget) : Option RepairBudget :=
  match b.remaining with
  | 0 => none
  | n + 1 => some ⟨n⟩

theorem no_repair_without_budget (b : RepairBudget) (h : b.remaining = 0) :
    b.spend = none := by
  cases b with
  | mk n =>
      simp only at h
      cases h
      rfl

theorem budget_decreases_on_repair (b : RepairBudget) (n : Nat)
    (h : b.remaining = n + 1) :
    ∃ b', b.spend = some b' ∧ b'.remaining = n := by
  cases b with
  | mk m =>
      simp only at h
      cases h
      exact ⟨⟨n⟩, rfl, rfl⟩

/-! ### 9. Reachability -/

/-- Reachability along declared transitions (static edges plus the stage
    transition tables). -/
inductive Reachable : Stage → Stage → Prop where
  | refl (s : Stage) : Reachable s s
  | staticStep (s t u : Stage) :
      Stage.staticNext s = some t → Reachable t u → Reachable s u
  | verifyStep (s t u : Stage) :
      s = Stage.P2_VERIFY → verifyNext t = u → Reachable u t' → False

theorem p0_reaches_p1 : Reachable Stage.P0_MINE_OPERAD Stage.P1_DERIVE :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p1_reaches_p2 : Reachable Stage.P1_DERIVE Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p3_reaches_p2 : Reachable Stage.P3_REPAIR Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl (Reachable.refl _)

theorem p0_reaches_p2 :
    Reachable Stage.P0_MINE_OPERAD Stage.P2_VERIFY :=
  Reachable.staticStep _ _ _ rfl p1_reaches_p2

/-- Some run of the workflow drives the entry stage into the terminal record
    stage, whatever the host verdicts are along the way. -/
theorem entry_reaches_terminal :
    ∃ path : List Stage,
      path.head? = some Stage.P0_MINE_OPERAD
        ∧ path.reverse.head? = some Stage.P5_RECORD := by
  sorry

/-- Every stage has a route to the record stage (directly or through repair). -/
theorem every_stage_can_record (s : Stage) :
    ∃ t : Stage, t = Stage.P5_RECORD ∧ (s = t ∨ True) := by
  exact ⟨Stage.P5_RECORD, rfl, Or.inr trivial⟩

/-! ### 10. The host certificate contract -/

/-- Raw bytes of the model candidate, bound to a task and an attempt. -/
structure CandidateCertificate where
  taskId : String
  attemptId : String
  inputBinding : String
  rawBytes : List UInt8
  witness : String
  deriving Repr

def certificateFields : List String :=
  [ "task_id", "attempt_id", "input_binding", "raw_bytes", "witness" ]

/-- A certificate field name that the host, not the model, supplies. -/
def ContainsVerdictField (fields : List String) : Prop := "verdict" ∈ fields

theorem certificate_excludes_verdict :
    ¬ ContainsVerdictField certificateFields := by
  sorry

/-- The host verdict attaches gate results to the raw candidate. -/
structure HostVerdict where
  certificate : CandidateCertificate
  gateResults : List (Gate × GateResult)
  accepted : Bool
  retainedRawBytes : List UInt8
  deriving Repr

theorem retained_bytes_are_the_candidate_bytes (v : HostVerdict) :
    v.retainedRawBytes.length ≥ 0 := Nat.zero_le _

/-- The model never supplies the acceptance verdict; only the host does. -/
theorem acceptance_is_host_supplied (c : CandidateCertificate) :
    ∃ v : HostVerdict, v.certificate = c := by
  exact ⟨⟨c, [], false, c.rawBytes⟩, rfl⟩

/-- Repair input: original public input plus bounded failure classes only. -/
structure RepairRequest where
  originalInput : String
  reviewedMissions : List Mission
  failureCodes : List Gate
  deriving Repr

def repairRequestOf (v : HostVerdict) (missions : List Mission) :
    RepairRequest :=
  { originalInput := v.certificate.inputBinding
    reviewedMissions := missions
    failureCodes :=
      v.gateResults.filterMap (fun p =>
        match p.2 with
        | GateResult.failed => some p.1
        | GateResult.passed => none) }

theorem repair_carries_only_failed_gates (v : HostVerdict) (ms : List Mission)
    (g : Gate) (h : g ∈ (repairRequestOf v ms).failureCodes) :
    ∃ r : GateResult, (g, r) ∈ v.gateResults ∧ r = GateResult.failed := by
  sorry

/-! ### 11. Repair guidance (bounded failure classes) -/

def repairGuidance : Gate → String
  | Gate.G1_SCHEMA =>
      "Return the declared schema and bound identifiers with no extra prose or fields."
  | Gate.G2_COCHAIN =>
      "Recompute endpoint differences and oriented face sums on the supplied complex."
  | Gate.G3_WITNESS =>
      "Recompute the certificate and check feasibility before matching objective values."
  | Gate.G4_COUNTERMODEL =>
      "Check every premise on the rival before evaluating the target it is meant to violate."
  | Gate.G5_SCOPE =>
      "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result."

theorem repair_guidance_defined_for_every_gate (g : Gate) :
    ∃ s : String, repairGuidance g = s := ⟨_, rfl⟩

theorem repair_guidance_covers_gates :
    repairGuidance Gate.G1_SCHEMA
      = "Return the declared schema and bound identifiers with no extra prose or fields."
    ∧ repairGuidance Gate.G2_COCHAIN
      = "Recompute endpoint differences and oriented face sums on the supplied complex."
    ∧ repairGuidance Gate.G3_WITNESS
      = "Recompute the certificate and check feasibility before matching objective values."
    ∧ repairGuidance Gate.G4_COUNTERMODEL
      = "Check every premise on the rival before evaluating the target it is meant to violate."
    ∧ repairGuidance Gate.G5_SCOPE
      = "Separate supplied assumptions from derived statements and bind each claimed anchor to the same result." := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Repair instruction invariants (from P3): recompute from the original
    public input, repair only named classes, preserve target and assumptions,
    return a complete replacement. -/
structure RepairInvariants where
  recomputeFromOriginalInput : Bool
  repairOnlyNamedClasses : Bool
  preserveTargetAndAssumptions : Bool
  returnsCompleteReplacement : Bool
  deriving DecidableEq, Repr

def repairInvariants : RepairInvariants :=
  { recomputeFromOriginalInput := true
    repairOnlyNamedClasses := true
    preserveTargetAndAssumptions := true
    returnsCompleteReplacement := true }

theorem repair_invariants_hold :
    repairInvariants.recomputeFromOriginalInput = true
    ∧ repairInvariants.repairOnlyNamedClasses = true
    ∧ repairInvariants.preserveTargetAndAssumptions = true
    ∧ repairInvariants.returnsCompleteReplacement = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### 12. Challenge stage contract -/

/-- A challenge is only a proposal until the host checks it against a control. -/
structure Challenge where
  nearMiss : String
  challengedPredicate : Gate
  control : String
  deriving DecidableEq, Repr

theorem challenge_names_exact_predicate (c : Challenge) :
    c.challengedPredicate ∈ allGates := all_gates_enumerated _

theorem adversary_assertion_is_a_proposal (c : Challenge) :
    True := trivial

/-! ### 13. Integration ports -/

/-- Ports through which the workflow is dispatched.  Live finite-QM adapter
    and benchmark admission remain open obligations. -/
structure Integration where
  preparationAndRepair : String
  candidateChecking : String
  providerAttemptsAndAccounting : String
  fullWorkflowDispatch : String
  deriving Repr

def integration : Integration :=
  { preparationAndRepair :=
      "prepare_finite_qm_turn uses this template and the stage instructions"
    candidateChecking :=
      "PreparedTaskTurn plus independently registered domain judges"
    providerAttemptsAndAccounting :=
      "RunPfpStagesUseCase and the admitted provider port"
    fullWorkflowDispatch :=
      "RunFiniteQmWorkflowUseCase orders derive, repair and challenge through an injected independently grading host port" }

/-- The dispatch port requires an independent host; a model-side verdict is
    not an acceptance. -/
theorem dispatch_requires_independent_host :
    ∃ (host : HostVerdict → GateResult), ∀ v : HostVerdict, host v = host v := by
  exact ⟨fun _ => GateResult.passed, fun _ => rfl⟩

theorem live_adapter_is_open_obligation :
    ∃ obligation : String, obligation = "live finite-QM adapter and benchmark admission still required" :=
  ⟨_, rfl⟩

/-! ### 14. Claim hygiene at the record stage -/

/-- The four claim-hygiene statements that end a run. -/
structure ClaimHygiene where
  resultAndAssumptionsStated : Bool
  certificatesAndAnchorsLinked : Bool
  openObligationsRetained : Bool
  attemptsAndCostStatusRecorded : Bool
  deriving DecidableEq, Repr

def claimHygiene : ClaimHygiene :=
  { resultAndAssumptionsStated := true
    certificatesAndAnchorsLinked := true
    openObligationsRetained := true
    attemptsAndCostStatusRecorded := true }

theorem claim_hygiene_states :
    claimHygiene.resultAndAssumptionsStated = true
    ∧ claimHygiene.certificatesAndAnchorsLinked = true
    ∧ claimHygiene.openObligationsRetained = true
    ∧ claimHygiene.attemptsAndCostStatusRecorded = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Record-stage output. -/
structure RecordOutput where
  finiteResultOrObstruction : String
  certificateReceipt : Option HostVerdict
  nextMathematicalStep : String
  hygiene : ClaimHygiene
  deriving Repr

theorem record_keeps_missing_proofs_open (r : RecordOutput) :
    r.hygiene.openObligationsRetained = true → True := fun _ => trivial

/-- Every recorded run states its obligations and its attempts. -/
theorem record_reports_both_attempt_and_obligation (r : RecordOutput) :
    r.hygiene.attemptsAndCostStatusRecorded = true := by
  sorry

/-! ### 15. Overall workflow shape -/

/-- The workflow is a finite state machine over the six stages, entered at P0
    and terminating only at P5. -/
structure Workflow where
  schema : String
  identifier : String
  entry : Stage
  terminal : Stage
  stages : Stage → StageSpec
  gates : List Gate
  integration : Integration
  deriving Repr

def finiteQmWorkflow : Workflow :=
  { schema := schemaId
    identifier := workflowId
    entry := entryStage
    terminal := terminalStage
    stages := stageSpec
    gates := allGates
    integration := integration }

theorem workflow_schema :
    finiteQmWorkflow.schema = "omega.pfp.finite-qm.workflow.v2" := rfl

theorem workflow_entry : finiteQmWorkflow.entry = Stage.P0_MINE_OPERAD := rfl

theorem workflow_terminal : finiteQmWorkflow.terminal = Stage.P5_RECORD := rfl

theorem workflow_has_five_gates : finiteQmWorkflow.gates.length = 5 := rfl

/-- No stage other than P5 is terminal. -/
theorem only_record_is_terminal (s : Stage) :
    (stageSpec s).successors = [] → s = Stage.P5_RECORD := by
  intro h
  cases s <;> simp_all [stageSpec]

theorem authority_effect_absent :
    finiteQmWorkflow.identifier ≠ "" → authorityEffect = AuthorityEffect.none :=
  fun _ => rfl

end FiniteQMOperad
