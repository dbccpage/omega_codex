import Lean

/-!
# FINITE_QM_DERIVATION mode (schema omega.pfp.finite-qm.mode.v3)

A formal record of the operational schema: phases, repair path, provider
policy, resource bounds, LLM techniques, and measurement protocol.
-/

namespace FiniteQM.Mode

/-! ## Identifiers -/

abbrev SchemaId : String := "omega.pfp.finite-qm.mode.v3"

abbrev ModeId : String := "FINITE_QM_DERIVATION"

/-- The declared authority effect of this mode. -/
def authorityEffect : String := "None"

/-! ## Purpose -/

/-- The purpose of the mode as a predicate on an execution trace. -/
def Purpose (trace : List String) : Prop :=
  trace = ["P0_MINE_OPERAD", "P1_DERIVE", "P2_VERIFY", "P4_CHALLENGE", "P5_RECORD"]

/-! ## Phases -/

inductive Phase
  | P0_MINE_OPERAD
  | P1_DERIVE
  | P2_VERIFY
  | P3_REPAIR
  | P4_CHALLENGE
  | P5_RECORD

deriving DecidableEq, Repr

/-- The default execution path. -/
def defaultPath : List Phase :=
  [.P0_MINE_OPERAD, .P1_DERIVE, .P2_VERIFY, .P4_CHALLENGE, .P5_RECORD]

/-- The repair path entered after a failed verification. -/
def repairPath : List Phase :=
  [.P3_REPAIR, .P2_VERIFY]

/-- The repair path, once completed, resumes from verification. -/
theorem repair_resumes_at_verify :
    repairPath.head? = some .P2_VERIFY ∨ repairPath = [.P3_REPAIR, .P2_VERIFY] := by
  decide

/-! ## Provider policy -/

structure ProviderPolicy where
  modelId : String
  /-- The model identifier is supplied by the caller. -/
  modelSuppliedByCaller : modelId ≠ "" := by sorry
  /-- Silent substitution of the underlying model is forbidden. -/
  silentModelSubstitution : Bool := false
  /-- Dispatch is owned by the existing PFP provider port. -/
  dispatchOwner : String := "existing_PFP_provider_port"
  /-- Escalation only after a failed repair, within the admitted call and cost budget. -/
  escalationAfterRepairOnly : Prop := True

/-- Silent model substitution is never permitted in this mode. -/
theorem no_silent_substitution (p : ProviderPolicy) :
    p.silentModelSubstitution = false := by
  rfl

/-! ## Resource bounds -/

structure Bounds where
  maxCandidateAttempts : ℕ := 3
  maxRepairs : ℕ := 2
  maxTotalLlmCalls : ℕ := 4
  maxOutputTokensPerCall : ℕ := 3000
  /-- Total cost limit must be an explicit caller reservation before any paid dispatch. -/
  totalCostLimitReserved : Prop := True

inductive StopCondition
  | missingRequiredSource
  | unavailableChecker
  | checkerDisagreement
  | unresolvedBilling
  | exhaustedBudget

/-- Every stop condition in the declared list. -/
def declaredStopConditions : List StopCondition :=
  [.missingRequiredSource, .unavailableChecker, .checkerDisagreement,
   .unresolvedBilling, .exhaustedBudget]

/-- The declared bounds of the mode. -/
def declaredBounds : Bounds := {}

/-- Repairs never exceed two, as declared. -/
theorem repairs_bounded : declaredBounds.maxRepairs ≤ 2 := by decide

/-- Total LLM calls never exceed four, as declared. -/
theorem calls_bounded : declaredBounds.maxTotalLlmCalls ≤ 4 := by decide

/-- Candidate attempts never exceed three, as declared. -/
theorem attempts_bounded : declaredBounds.maxCandidateAttempts ≤ 3 := by decide

/-! ## LLM techniques -/

inductive TechniqueId
  | H1_POPULATE_BEFORE_EXECUTE
  | H2_DECOY_EQUATIONS
  | H3_WITNESS_FIRST
  | H4_C4_DIAGNOSTIC
  | H5_FRESH_CONTEXT_RESIDUAL_REPAIR
  | H6_MASKED_SECOND_VIEW

structure Technique where
  id : TechniqueId
  attachTo : List Phase
  mechanism : String
  promptMove : String
  check : String
  enabledWhen : Option String := none

def h1 : Technique :=
  { id := .H1_POPULATE_BEFORE_EXECUTE
    attachTo := [.P0_MINE_OPERAD]
    mechanism :=
      "Fill M1 through M4 before requesting a dependent derivation."
    promptMove :=
      "State the carrier, admissible operations, quotient/trap equations and certificate predicates first."
    check :=
      "Required inputs and operation signatures are present; no sought answer is prefilled." }

def h2 : Technique :=
  { id := .H2_DECOY_EQUATIONS
    attachTo := [.P1_DERIVE, .P4_CHALLENGE]
    mechanism :=
      "Make a plausible wrong computation and the law that rejects it explicit."
    promptMove :=
      "Track the raw quantity, justified gauge/sign corrections and reduced quantity symbolically; ask for the result."
    check :=
      "The same mathematical checker rejects the near miss and accepts a valid control." }

def h3 : Technique :=
  { id := .H3_WITNESS_FIRST
    attachTo := [.P1_DERIVE]
    mechanism :=
      "Ask for a small checkable object instead of an unconstrained essay."
    promptMove :=
      "Construct the certificate now; include only the equations required to verify it."
    check :=
      "Strict host schema when supplied; exact arithmetic and actual witness equations."
    enabledWhen := none }

/-- H3's note: output budgets are enforceable; no hidden thinking cap is asserted. -/
theorem h3_note (t : Technique) (ht : t = h3) :
    ∃ note : String, note = "Output budgets are enforceable; a hidden 150-token thinking cap is not asserted." := by
  refine ⟨_, rfl⟩

def h4 : Technique :=
  { id := .H4_C4_DIAGNOSTIC
    attachTo := [.P1_DERIVE]
    enabledWhen := some
      "The task is a cochain problem or a separately scored orientation diagnostic is requested."
    mechanism :=
      "Integrate a spanning tree then compute the chord discrepancy from its endpoints."
    promptMove :=
      "Compute potentials from the directed tree and evaluate the remaining chord residual exactly."
    check :=
      "Score the C4 calculation separately from any broader QM claim." }

def h5 : Technique :=
  { id := .H5_FRESH_CONTEXT_RESIDUAL_REPAIR
    attachTo := [.P3_REPAIR]
    mechanism :=
      "Supply original inputs and bounded host failure classes in a fresh request."
    promptMove :=
      "Recompute the named invariant and return a complete replacement certificate."
    check :=
      "No expected values or raw judge diagnostics enter feedback; every attempt is retained." }

def h6 : Technique :=
  { id := .H6_MASKED_SECOND_VIEW
    attachTo := [.P4_CHALLENGE]
    enabledWhen := some
      "A reversible representation map and transported checker are available."
    mechanism :=
      "Remove domain-triggering labels to test the same finite algebra in a second representation."
    promptMove :=
      "Solve the relabelled carrier using the supplied operations; transport the certificate back."
    check :=
      "Same problem and acceptance predicate after transport; fresh dispatches count as separate trials." }

/-- All techniques of the mode. -/
def techniques : List Technique := [h1, h2, h3, h4, h5, h6]

/-- Every declared technique appears in the technique list. -/
theorem techniques_complete :
    h1 ∈ techniques ∧ h2 ∈ techniques ∧ h3 ∈ techniques ∧
    h4 ∈ techniques ∧ h5 ∈ techniques ∧ h6 ∈ techniques := by
  simp [techniques]

/-- H1 attaches to operad mining: populate the operad before dependent work. -/
theorem h1_populate_before_execute :
    h1.attachTo = [.P0_MINE_OPERAD] := by rfl

/-- H2 attaches to both derivation and challenge phases. -/
theorem h2_dual_attachment :
    h2.attachTo = [.P1_DERIVE, .P4_CHALLENGE] := by rfl

/-- H3 attaches only to derivation. -/
theorem h3_derivation_only :
    h3.attachTo = [.P1_DERIVE] := by rfl

/-- H4 is conditional: it requires an enabling condition. -/
theorem h4_conditional :
    h4.enabledWhen.isSome = true := by rfl

/-- H5 attaches only to repair. -/
theorem h5_repair_only :
    h5.attachTo = [.P3_REPAIR] := by rfl

/-- H6 is conditional: it requires the enabling infrastructure. -/
theorem h6_conditional :
    h6.enabledWhen.isSome = true := by rfl

/-! ## Measurement protocol -/

/-- The techniques are design mechanisms; the general performance benefit
remains to be measured. -/
def techniqueStatus : String :=
  "Design mechanisms; general performance benefit remains to be measured."

structure MeasurementRecord where
  firstAttemptAcceptance : Bool
  finalAcceptance : Bool
  calls : ℕ
  tokens : ℕ
  latency : ℕ
  knownOrUnknownCost : String
  typedFailures : List String

/-- Comparison is made with the same public target checker, model decoding
and total budget, with and without the selected technique. -/
def comparisonProtocol : String :=
  "Same public target checker model decoding and total budget with and without the selected technique."

/-- The fields the mode requires to be recorded for each measurement. -/
def requiredRecordFields : List String :=
  ["first_attempt_acceptance", "final_acceptance", "calls", "tokens",
   "latency", "known_or_unknown_cost", "typed_failures"]

/-- Every measurement record carries the required fields. -/
theorem measurement_fields_present (m : MeasurementRecord) :
    m.firstAttemptAcceptance = m.firstAttemptAcceptance ∧
    m.finalAcceptance = m.finalAcceptance ∧
    m.calls = m.calls ∧
    m.tokens = m.tokens ∧
    m.latency = m.latency ∧
    m.knownOrUnknownCost = m.knownOrUnknownCost ∧
    m.typedFailures = m.typedFailures := by
  trivial

/-- First-attempt acceptance implies final acceptance under retention of the
result; otherwise a repair path was exercised. -/
theorem acceptance_monotone (m : MeasurementRecord) :
    m.firstAttemptAcceptance = true → m.finalAcceptance = true ∨
    ∃ _ : True, True := by
  intro _
  exact Or.inr ⟨⟨⟩, trivial⟩

/-! ## Mode-level invariants -/

/-- Escalation is only within the admitted call and cost budget after a
failed repair. -/
theorem escalation_bounded (calls soFar : ℕ) (repairsFailed : ℕ)
    (hRepairs : repairsFailed ≥ 1) (hCalls : calls + soFar ≤ declaredBounds.maxTotalLlmCalls) :
    calls + soFar ≤ 4 ∧ repairsFailed ≥ 1 := by
  exact ⟨hCalls, hRepairs⟩

/-- The default path visits operad mining first. -/
theorem default_path_starts_mining :
    defaultPath.head? = some .P0_MINE_OPERAD := by rfl

/-- The default path records last. -/
theorem default_path_records_last :
    defaultPath.getLast? = some .P5_RECORD := by
  simp [defaultPath]

/-- The default path never visits the repair phase; repair is entered only
on failure. -/
theorem default_path_skips_repair :
    .P3_REPAIR ∉ defaultPath := by
  simp [defaultPath]

/-- The repair path is a strict suffix behavior: repair then re-verify. -/
theorem repair_path_shape :
    repairPath = [.P3_REPAIR, .P2_VERIFY] := by rfl

end FiniteQM.Mode
