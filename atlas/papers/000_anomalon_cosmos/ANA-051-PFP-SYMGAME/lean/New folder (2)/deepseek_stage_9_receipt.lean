namespace Stage9Receipt

inductive AuthorityEffect
  | none
  | some
  deriving Repr, DecidableEq

inductive RefusalMapKey
  | noTestImpliesProvedSame
  | oneRuleBundlesUndeclaredPrimitives
  deriving Repr, DecidableEq

inductive ObligationName
  | adversaryCheckedNothing
  | declarationFromModelRepair
  deriving Repr, DecidableEq

def killConditionKey : ObligationName → RefusalMapKey
  | .adversaryCheckedNothing => .noTestImpliesProvedSame
  | .declarationFromModelRepair => .oneRuleBundlesUndeclaredPrimitives

structure Obligation where
  name : ObligationName
  killCondition : RefusalMapKey
  namesKillCondition : killCondition = killConditionKey name
  deriving Repr

def mkObligation (n : ObligationName) : Obligation :=
  { name := n
    killCondition := killConditionKey n
    namesKillCondition := rfl }

theorem obligation_names_kill_condition (o : Obligation) :
    o.killCondition = killConditionKey o.name :=
  o.namesKillCondition

def obligationRules : List (ObligationName × RefusalMapKey) :=
  [ (.adversaryCheckedNothing, .noTestImpliesProvedSame)
  , (.declarationFromModelRepair, .oneRuleBundlesUndeclaredPrimitives)
  ]

theorem adversary_checked_nothing_rule :
    killConditionKey .adversaryCheckedNothing = .noTestImpliesProvedSame :=
  rfl

theorem declaration_from_model_repair_rule :
    killConditionKey .declarationFromModelRepair =
      .oneRuleBundlesUndeclaredPrimitives :=
  rfl

inductive TerminalStatus
  | blockedByEvidence
  | openObstruction
  | verified
  | verifiedWithResiduals
  deriving Repr, DecidableEq

structure HostFacts where
  stage5Pass : Bool
  stage7OpenObstruction : Bool
  obligations : List Obligation
  deriving Repr

def hostReceipt (facts : HostFacts) : TerminalStatus :=
  if facts.stage5Pass then
    if facts.stage7OpenObstruction then
      .openObstruction
    else if facts.obligations.isEmpty then
      .verified
    else
      .verifiedWithResiduals
  else
    .blockedByEvidence

theorem no_stage5_pass_blocks (facts : HostFacts)
    (h5 : facts.stage5Pass = false) :
    hostReceipt facts = .blockedByEvidence := by
  simp [hostReceipt, h5]

theorem stage7_open_obstruction (facts : HostFacts)
    (h5 : facts.stage5Pass = true)
    (h7 : facts.stage7OpenObstruction = true) :
    hostReceipt facts = .openObstruction := by
  simp [hostReceipt, h5, h7]

theorem verified_when_no_obligations (facts : HostFacts)
    (h5 : facts.stage5Pass = true)
    (h7 : facts.stage7OpenObstruction = false)
    (hobs : facts.obligations = []) :
    hostReceipt facts = .verified := by
  simp [hostReceipt, h5, h7, hobs]

theorem verified_with_residuals_when_obligations (facts : HostFacts)
    (h5 : facts.stage5Pass = true)
    (h7 : facts.stage7OpenObstruction = false)
    (hobs : facts.obligations ≠ []) :
    hostReceipt facts = .verifiedWithResiduals := by
  cases h : facts.obligations with
  | nil => exact absurd h hobs
  | cons o os =>
      simp [hostReceipt, h5, h7, h]

theorem receipt_determined_by_host_facts (f g : HostFacts)
    (h : f = g) :
    hostReceipt f = hostReceipt g := by
  rw [h]

structure StageMetadata where
  stage : Nat
  name : String
  executor : String
  requires : List Nat
  version : String
  derivedUnderPolicy : String
  authorityEffect : AuthorityEffect
  sourceTemplate : String
  deriving Repr

def stage9Metadata : StageMetadata :=
  { stage := 9
    name := "receipt"
    executor := "host"
    requires := [1, 5, 7]
    version := "pfp-staged.0.3"
    derivedUnderPolicy := "SPK-001"
    authorityEffect := .none
    sourceTemplate := "stages/README.md" }

def stage9SystemPrompt : String :=
  "Host receipt. The terminal follows from host facts only: no Stage 5 PASS is BLOCKED_BY_EVIDENCE, a Stage 7 open obstruction is OPEN_OBSTRUCTION, otherwise VERIFIED when no obligation remains and VERIFIED_WITH_RESIDUALS when one does. Each obligation names its kill-condition refusal-map key."

def stage9UserPrompt : String :=
  "No model prompt is dispatched at this stage. The host writes the receipt."

def stage9DispatchesModelPrompt : Bool := false

theorem stage9_no_model_prompt :
    stage9DispatchesModelPrompt = false :=
  rfl

theorem stage9_authority_effect_none :
    stage9Metadata.authorityEffect = .none :=
  rfl

end Stage9Receipt

