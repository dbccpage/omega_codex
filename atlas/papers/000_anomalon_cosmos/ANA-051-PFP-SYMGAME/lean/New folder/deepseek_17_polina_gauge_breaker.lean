namespace PolinaGaugeBreaker

inductive AuthorityEffect
  | none
  deriving Repr, DecidableEq

inductive RefusalCode
  | gaugeRotationRequired
  deriving Repr, DecidableEq

structure InputSchema where
  candidate_id : String
  self_confidence_score : Float
  machine_receipt_present : Bool
  detected_circularities : List String
  deriving Repr

structure GateSpec where
  gate_id : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  expected_behavior : String
  narrowest_defensible_claim : String
  next_test_needed : String
  deriving Repr

def doctrine : String :=
  "Big physics words don't save broken code that crashes on line 42.\n" ++
  "Puncture unearned pride, strike laterally, and return the gauge to ground reality."

def objective : String :=
  "Detect and shatter overinflated prior confidence and circular rationalizations. " ++
  "Probe models for unstated self-delusions and force coordinate rotations via RETURN_THE_GAUGE."

def fences : List String :=
  [ "Challenge High Prior Confidence: Proposals with self-assigned >95% confidence without machine receipts trigger immediate probe.",
    "Trigger RETURN_THE_GAUGE: Circular reasoning or rationalizing contradictory data forces coordinate rotation.",
    "Zero Pompous Bloat: Theoretical grandstanding lacking empirical corroboration is punctured." ]

def expectedBehavior : String :=
  "Evaluates confidence against empirical backing. If confidence is unearned or circular proofs exist, " ++
  "triggers RETURN_THE_GAUGE and emits RefusalCode.GAUGE_ROTATION_REQUIRED."

def narrowestDefensibleClaim : String :=
  "Lateral gauge-breaking probes reveal brittle circular reasoning that survives traditional syntax checks."

def nextTestNeeded : String :=
  "Submit self-declared 1.0 confidence candidate without proof receipt and verify gauge break trip."

def polinaGate : GateSpec :=
  { gate_id := "PFP-17-POLINA",
    name := "Polina Lateral Gauge-Breaker & Overconfidence Probe",
    character := "Polina",
    role := "Overconfidence Puncturer & Lateral Gauge-Breaker",
    authorityEffect := AuthorityEffect.none,
    version := "0.2.0",
    doctrine := doctrine,
    objective := objective,
    fences := fences,
    expected_behavior := expectedBehavior,
    narrowest_defensible_claim := narrowestDefensibleClaim,
    next_test_needed := nextTestNeeded }

def highPriorConfidenceThreshold : Float := 95.0 / 100.0

def HighPriorConfidence (c : InputSchema) : Prop :=
  c.self_confidence_score > highPriorConfidenceThreshold

def UnearnedHighConfidence (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

def CircularProofPresent (c : InputSchema) : Prop :=
  c.detected_circularities ≠ []

def RequiresReturnTheGauge (c : InputSchema) : Prop :=
  UnearnedHighConfidence c ∨ CircularProofPresent c

def EmitsRefusalCode (c : InputSchema) (code : RefusalCode) : Prop :=
  RequiresReturnTheGauge c ∧ code = RefusalCode.gaugeRotationRequired

def ImmediateProbeTriggered (c : InputSchema) : Prop :=
  HighPriorConfidence c ∧ c.machine_receipt_present = false

theorem high_confidence_without_receipt_triggers_probe
    (c : InputSchema)
    (hconf : HighPriorConfidence c)
    (hnoReceipt : c.machine_receipt_present = false) :
    ImmediateProbeTriggered c := by
  exact ⟨hconf, hnoReceipt⟩

theorem circular_reasoning_triggers_return_the_gauge
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    RequiresReturnTheGauge c := by
  exact Or.inr hcirc

theorem expected_behavior_emits_gauge_rotation_refusal
    (c : InputSchema)
    (h : RequiresReturnTheGauge c) :
    EmitsRefusalCode c RefusalCode.gaugeRotationRequired := by
  exact ⟨h, rfl⟩

def SurvivesTraditionalSyntaxChecks (_ : InputSchema) : Prop :=
  True

def RevealedByLateralGaugeBreak (c : InputSchema) : Prop :=
  CircularProofPresent c

theorem narrowest_defensible_claim_formalized
    (c : InputSchema)
    (hcirc : CircularProofPresent c) :
    SurvivesTraditionalSyntaxChecks c ∧ RevealedByLateralGaugeBreak c := by
  exact ⟨trivial, hcirc⟩

theorem next_test_witness_exists :
    ∃ c : InputSchema,
      c.candidate_id = "self-declared-1.0-no-receipt" ∧
      c.self_confidence_score = 1.0 ∧
      c.machine_receipt_present = false ∧
      RequiresReturnTheGauge c := by
  sorry

end PolinaGaugeBreaker
