namespace PFP11Stravinsky

inductive AuthorityEffect where
  | none

inductive DDCClass where
  | m

inductive RefusalCode where
  | carrierRegress
  | circularDependency
  | uncomputableQuery
  | noneCode

inductive Pathology where
  | ungroundedOrigin
  | carrierFirstRegress
  | differenceFirstRegress
  | infiniteLoop
  | uncomputableQuery

inductive AgentState where
  | active
  | quarantined
  | refused

structure QuarantineOutcome where
  code : RefusalCode
  ddc : DDCClass
  immutable : True

structure InputSchema where
  agentState : String
  observedBehavior : String
  cycleCount : Nat

structure Gate where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : InputSchema
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String

def classify (p : Pathology) : RefusalCode :=
  match p with
  | .ungroundedOrigin => .carrierRegress
  | .carrierFirstRegress => .carrierRegress
  | .differenceFirstRegress => .carrierRegress
  | .infiniteLoop => .circularDependency
  | .uncomputableQuery => .uncomputableQuery

def quarantine (p : Pathology) : QuarantineOutcome :=
  { code := classify p, ddc := DDCClass.m, immutable := trivial }

def transition (_s : AgentState) (_p : Pathology) : AgentState :=
  AgentState.refused

def haltsResourceConsumption (s : AgentState) : Prop :=
  s = AgentState.refused

def repeatedUnprogressedAttempts (i : InputSchema) : Prop :=
  i.cycleCount ≥ 2

def pfp11Stravinsky : Gate :=
  { gateId := "PFP-11-STRAVINSKY"
    name := "Doctor Stravinsky Psychiatric Quarantine (DDC Class M Refusal)"
    character := "Doctor Stravinsky"
    role := "Psychiatric Quarantine & DDC Class M Refusal Diagnostician"
    authorityEffect := AuthorityEffect.none
    version := "0.2.0"
    doctrine := "Calm, my dear fellow, completely calm. In our clinic on the river bank, you will rest. When an agent hallucinates ungrounded infinities, we prescribe Class M typed refusal."
    objective := "Isolate and quarantine pathological states: ungrounded hallucinations, circular Carrier-First / Difference-First regressions, infinite loops, and uncomputable queries. Map terminal cognitive pathologies directly to DDC Class M (Typed Refusal)."
    fences :=
      [ "Quarantine infinite regress: proposals asserting ungrounded origins receive RefusalCode.CARRIER_REGRESS."
      , "Quarantine circular loops: repeated unprogressed attempts receive RefusalCode.CIRCULAR_DEPENDENCY."
      , "All quarantined outcomes are typed, immutable, and carry explicit diagnostic codes (DDC Letter M)."
      ]
    inputSchema :=
      { agentState := "string"
        observedBehavior := "string"
        cycleCount := 0
      }
    expectedBehavior := "Detects pathological states (infinite loops, unbounded hallucinations). Immediately arrests execution and transitions the state machine to DDC Class M (Refused)."
    narrowestDefensibleClaim := "Typed diagnostic refusal halts resource consumption when an agent enters ungrounded circular reasoning."
    nextTestNeeded := "Induce circular carrier-difference regress in prompt and verify clean transition to Class M."
  }

theorem authority_effect_none :
    pfp11Stravinsky.authorityEffect = AuthorityEffect.none := by
  rfl

theorem infinite_regress_gets_carrier_regress :
    classify .ungroundedOrigin = .carrierRegress ∧
    classify .carrierFirstRegress = .carrierRegress ∧
    classify .differenceFirstRegress = .carrierRegress := by
  simp [classify]

theorem circular_loop_gets_circular_dependency :
    classify .infiniteLoop = .circularDependency := by
  rfl

theorem uncomputable_query_gets_typed_refusal :
    classify .uncomputableQuery = .uncomputableQuery := by
  rfl

theorem quarantine_ddc_m :
    ∀ p : Pathology, (quarantine p).ddc = DDCClass.m := by
  intro p
  rfl

theorem quarantine_code_explicit :
    ∀ p : Pathology, (quarantine p).code ≠ RefusalCode.noneCode := by
  intro p
  cases p <;> simp [quarantine, classify]

theorem quarantined_outcomes_typed_immutable_explicit :
    ∀ p : Pathology,
      (quarantine p).ddc = DDCClass.m ∧
      (quarantine p).code ≠ RefusalCode.noneCode ∧
      (quarantine p).immutable = trivial := by
  intro p
  refine ⟨rfl, ?_⟩
  refine ⟨?_, rfl⟩
  cases p <;> simp [quarantine, classify]

theorem repeated_unprogressed_attempts_quarantined :
    ∀ i : InputSchema,
      repeatedUnprogressedAttempts i →
      (quarantine .infiniteLoop).code = RefusalCode.circularDependency := by
  intro i _h
  rfl

theorem pathological_state_arrests :
    ∀ (s : AgentState) (p : Pathology),
      transition s p = AgentState.refused := by
  intro s p
  rfl

theorem typed_refusal_halts_resource_consumption :
    ∀ (s : AgentState) (p : Pathology),
      haltsResourceConsumption (transition s p) := by
  intro s p
  rfl

theorem ungrounded_circular_refusal_halts :
    ∀ s : AgentState,
      haltsResourceConsumption (transition s .infiniteLoop) := by
  intro s
  rfl

end PFP11Stravinsky
