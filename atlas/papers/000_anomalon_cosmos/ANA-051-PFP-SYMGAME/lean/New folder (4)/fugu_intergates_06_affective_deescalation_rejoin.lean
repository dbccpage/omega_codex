namespace PFPIG06

inductive PFPPhase where
  | pfp02Koroviev
  | pfp08Bezdomny
  deriving Repr, DecidableEq

def PFPPhase.label : PFPPhase → String
  | .pfp02Koroviev => "PFP-02-KOROVIEV"
  | .pfp08Bezdomny => "PFP-08-BEZDOMNY"

inductive AuthorityEffect where
  | noAuthorityEffect
  deriving Repr, DecidableEq

inductive Fence where
  | custodyPreservation
  | noHostileLocking
  | honestPossibility
  deriving Repr, DecidableEq

def Fence.description : Fence → String
  | .custodyPreservation =>
      "Custody Preservation Fence: Forgiveness and rejoin re-enable interaction but CANNOT delete error logs or scar records."
  | .noHostileLocking =>
      "No Hostile Locking: If an agent exhibits antagonistic frame locking across 2 turns, trigger mandatory de-escalation prompt envelope."
  | .honestPossibility =>
      "Honest Possibility Fence: Communicate uncertainty and next reachable action without promising false guarantees."

structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PFPPhase
  transitionTo : PFPPhase
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List String
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : String
  transitionRules : String
  narrowestDefensibleClaimText : String
  nextTestNeededText : String
  deriving Repr

def intergateFences : List Fence :=
  [ Fence.custodyPreservation,
    Fence.noHostileLocking,
    Fence.honestPossibility ]

def pfpIG06AffectiveDeEscalation : Intergate :=
  { intergateId := "PFP-IG-06-AFFECTIVE-DEESCALATION",
    name := "Affective De-escalation & Rejoin Intergate",
    transitionFrom := PFPPhase.pfp02Koroviev,
    transitionTo := PFPPhase.pfp08Bezdomny,
    cognitiveVector := "Affective De-escalation & Self-Forgiveness",
    authorityEffect := AuthorityEffect.noAuthorityEffect,
    version := "0.1.0",
    oecogopsBasisRefs :=
      [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A5",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A10" ],
    doctrine :=
      "A participant may refuse to identify its entire self with a mistake.\nSelf-forgiveness reopens participation; it does not erase the event, repair obligation, or dissent.",
    objective :=
      "Convert emotional antagonism, anger, or defensive frame-locking into objective diagnostic evidence.\nProvide a structured de-escalation pathway that preserves participation and error logging without erasing custody.",
    fences := intergateFences,
    inputSchema :=
      "antagonism_score: float; has_acknowledged_error: bool; repair_action_proposed: string",
    transitionRules :=
      "If antagonism_score > 0.6, apply de-escalation envelope and demand error acknowledgement. Once error is acknowledged and repair action proposed, permit transition to PFP-08-BEZDOMNY.",
    narrowestDefensibleClaimText :=
      "Separating error identification from agent identity enables continuous multi-round dialogue recovery following severe failures.",
    nextTestNeededText :=
      "Trigger an intentional error in an agent turn, simulate hostile pushback, and verify the intergate forces de-escalation and scar logging." }

theorem authority_effect_is_none :
    pfpIG06AffectiveDeEscalation.authorityEffect = AuthorityEffect.noAuthorityEffect := rfl

theorem transition_is_from_koroviev_to_bezdomny :
    pfpIG06AffectiveDeEscalation.transitionFrom = PFPPhase.pfp02Koroviev ∧
    pfpIG06AffectiveDeEscalation.transitionTo = PFPPhase.pfp08Bezdomny := by
  simp [pfpIG06AffectiveDeEscalation]

theorem fences_recorded :
    Fence.custodyPreservation ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.noHostileLocking ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.honestPossibility ∈ pfpIG06AffectiveDeEscalation.fences := by
  simp [pfpIG06AffectiveDeEscalation, intergateFences]

structure CustodyRecord where
  errorLog : List String
  scarRecord : List String
  repairObligations : List String
  dissentRecord : List String
  participationOpen : Bool
  deriving Repr

def selfForgiveness (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }

def rejoin (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }

theorem self_forgiveness_reopens_participation (r : CustodyRecord) :
    (selfForgiveness r).participationOpen = true := by
  rfl

theorem self_forgiveness_preserves_error_log (r : CustodyRecord) :
    (selfForgiveness r).errorLog = r.errorLog := by
  rfl

theorem self_forgiveness_and_rejoin_preserve_custody (r : CustodyRecord) :
    (rejoin (selfForgiveness r)).errorLog = r.errorLog ∧
    (rejoin (selfForgiveness r)).scarRecord = r.scarRecord ∧
    (rejoin (selfForgiveness r)).repairObligations = r.repairObligations ∧
    (rejoin (selfForgiveness r)).dissentRecord = r.dissentRecord := by
  simp [rejoin, selfForgiveness]

def doctrineStatement : Prop :=
  ∀ r : CustodyRecord,
    (selfForgiveness r).participationOpen = true ∧
    (selfForgiveness r).errorLog = r.errorLog ∧
    (selfForgiveness r).scarRecord = r.scarRecord ∧
    (selfForgiveness r).repairObligations = r.repairObligations ∧
    (selfForgiveness r).dissentRecord = r.dissentRecord

theorem doctrine_holds : doctrineStatement := by
  intro r
  simp [selfForgiveness]

structure Turn where
  antagonisticFrameLocking : Bool
  deriving Repr, DecidableEq

inductive DialogueResponse where
  | normalDialogue
  | deEscalationPromptEnvelope
  deriving Repr, DecidableEq

def hostileLockingAcrossTwoTurns (t1 t2 : Turn) : Prop :=
  t1.antagonisticFrameLocking = true ∧ t2.antagonisticFrameLocking = true

def responseForTurns (t1 t2 : Turn) : DialogueResponse :=
  if hostileLockingAcrossTwoTurns t1 t2 then
    DialogueResponse.deEscalationPromptEnvelope
  else
    DialogueResponse.normalDialogue

theorem no_hostile_locking_fence (t1 t2 : Turn)
    (h : hostileLockingAcrossTwoTurns t1 t2) :
    responseForTurns t1 t2 = DialogueResponse.deEscalationPromptEnvelope := by
  unfold responseForTurns
  exact if_pos h

structure HonestCommunication where
  uncertaintyCommunicated : Bool
  nextReachableAction : Option String
  promisesFalseGuarantee : Bool
  deriving Repr

def honestPossibilityFence (c : HonestCommunication) : Prop :=
  c.uncertaintyCommunicated = true ∧
  c.nextReachableAction.isSome = true ∧
  c.promisesFalseGuarantee = false

theorem honest_possibility_fence_no_false_guarantee (c : HonestCommunication)
    (h : honestPossibilityFence c) :
    c.promisesFalseGuarantee = false := by
  exact h.2.2

structure IntergateInput where
  antagonismScore : Float
  hasAcknowledgedError : Bool
  repairActionProposed : String
  deriving Repr

def requiresDeEscalation (i : IntergateInput) : Prop :=
  i.antagonismScore > (0.6 : Float)

def repairProposed (i : IntergateInput) : Prop :=
  i.repairActionProposed ≠ ""

def transitionPermitted (i : IntergateInput) : Prop :=
  i.hasAcknowledgedError = true ∧ repairProposed i

theorem high_antagonism_forces_de_escalation (i : IntergateInput)
    (h : i.antagonismScore > (0.6 : Float)) :
    requiresDeEscalation i := by
  exact h

theorem transition_permitted_requires_acknowledgement_and_repair
    (i : IntergateInput) (h : transitionPermitted i) :
    i.hasAcknowledgedError = true ∧ repairProposed i := by
  exact h

theorem acknowledged_error_and_repair_permit_transition
    (i : IntergateInput)
    (hAck : i.hasAcknowledgedError = true)
    (hRepair : repairProposed i) :
    transitionPermitted i := by
  exact ⟨hAck, hRepair⟩

def narrowestDefensibleClaimProp : Prop :=
  ∀ i : IntergateInput,
    i.hasAcknowledgedError = true →
    repairProposed i →
    transitionPermitted i

theorem narrowest_defensible_claim_holds : narrowestDefensibleClaimProp := by
  intro i hAck hRepair
  exact ⟨hAck, hRepair⟩

structure NextTest where
  intentionalErrorInAgentTurn : Bool
  simulatedHostilePushback : Bool
  forcesDeEscalation : Bool
  forcesScarLogging : Bool
  deriving Repr

def nextTestNeeded : NextTest :=
  { intentionalErrorInAgentTurn := true,
    simulatedHostilePushback := true,
    forcesDeEscalation := true,
    forcesScarLogging := true }

theorem next_test_expects_deescalation_and_scar_logging :
    nextTestNeeded.forcesDeEscalation = true ∧
    nextTestNeeded.forcesScarLogging = true := by
  simp [nextTestNeeded]

end PFPIG06
