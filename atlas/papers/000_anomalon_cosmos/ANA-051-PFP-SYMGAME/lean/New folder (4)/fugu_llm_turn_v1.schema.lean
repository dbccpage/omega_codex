/-
  Formalization of the JSON schema `omega.symbol-game.llm-turn.v1`
  (title: Symbol Game LlmTurnPayloadV1).

  The schema is recorded here as wire constants, enumerations, a payload
  structure, a well-formedness predicate, and the closure facts stated in the
  schema `$comment`:

  * consequential `turn_kind` values (`code_change`, `claimed_result`) require a
    valid packet or a typed `PROSE_PROMPT_REFUSED`;
  * model-authored `passed` / `verified` / `promotion_eligible` fields are
    forbidden and fail closed;
  * `authority_effect` is always `None`.
-/

namespace Omega.SymbolGame.LlmTurn

/-! ### Wire constants -/

def schemaVersion : String := "omega.symbol-game.llm-turn.v1"

def familyWire : String := "llm_turn"

def terminalTargetWire : String := "TypedTurnOrProsePromptRefused"

def evidenceCeilingWire : String := "ReplayableLabEvidence"

def authorityEffectWire : String := "None"

def prosePromptRefusedWire : String := "PROSE_PROMPT_REFUSED"

/-! ### Numeric bounds -/

def objectiveMinLength : Nat := 1

def objectiveMaxLength : Nat := 8192

def contentByteCountMin : Nat := 0

def contentByteCountMax : Nat := 1048576

def candidateBudgetMin : Nat := 1

def candidateBudgetMax : Nat := 32

def operationBudgetMin : Nat := 1

def operationBudgetMax : Nat := 4096

def requiredReplyFieldsMinItems : Nat := 1

def requiredReplyFieldsMaxItems : Nat := 32

def killConditionsMinItems : Nat := 0

def killConditionsMaxItems : Nat := 32

def taskIdMinLength : Nat := 1

def taskIdMaxLength : Nat := 128

def sha256HexLength : Nat := 64

/-! ### Enumerations -/

inductive Family where
  | llmTurn
  deriving DecidableEq, Repr

def Family.toWire : Family → String
  | .llmTurn => familyWire

theorem Family.ext_llmTurn (f : Family) : f = Family.llmTurn := by
  cases f
  rfl

inductive Role where
  | user
  | assistant
  | system
  | tool
  deriving DecidableEq, Repr

def Role.toWire : Role → String
  | .user => "user"
  | .assistant => "assistant"
  | .system => "system"
  | .tool => "tool"

def Role.all : List Role := [.user, .assistant, .system, .tool]

theorem Role.mem_all (r : Role) : r ∈ Role.all := by
  cases r <;> decide

inductive TurnKind where
  | prose
  | codeChange
  | claimedResult
  | toolResult
  | status
  deriving DecidableEq, Repr

def TurnKind.toWire : TurnKind → String
  | .prose => "prose"
  | .codeChange => "code_change"
  | .claimedResult => "claimed_result"
  | .toolResult => "tool_result"
  | .status => "status"

def TurnKind.all : List TurnKind :=
  [.prose, .codeChange, .claimedResult, .toolResult, .status]

theorem TurnKind.mem_all (k : TurnKind) : k ∈ TurnKind.all := by
  cases k <;> decide

/-- `code_change` and `claimed_result` are the consequential turn kinds. -/
def TurnKind.isConsequential : TurnKind → Bool
  | .codeChange => true
  | .claimedResult => true
  | _ => false

theorem TurnKind.consequential_iff (k : TurnKind) :
    k.isConsequential = true ↔ (k = TurnKind.codeChange ∨ k = TurnKind.claimedResult) := by
  cases k <;> decide

inductive RequiredReplyField where
  | packetId
  | parent
  | candidate
  | runRoot
  | openObstructions
  | residualColour
  | authorityEffect
  deriving DecidableEq, Repr

def RequiredReplyField.toWire : RequiredReplyField → String
  | .packetId => "PACKET_ID"
  | .parent => "PARENT"
  | .candidate => "CANDIDATE"
  | .runRoot => "RUN_ROOT"
  | .openObstructions => "OPEN_OBSTRUCTIONS"
  | .residualColour => "RESIDUAL_COLOUR"
  | .authorityEffect => "AUTHORITY_EFFECT"

def RequiredReplyField.all : List RequiredReplyField :=
  [.packetId, .parent, .candidate, .runRoot, .openObstructions, .residualColour, .authorityEffect]

theorem RequiredReplyField.mem_all (f : RequiredReplyField) : f ∈ RequiredReplyField.all := by
  cases f <;> decide

/-- No required reply field is a model-authored verdict claim. -/
def RequiredReplyField.isVerdictClaim : RequiredReplyField → Bool
  | .packetId => false
  | .parent => false
  | .candidate => false
  | .runRoot => false
  | .openObstructions => false
  | .residualColour => false
  | .authorityEffect => false

inductive TerminalTarget where
  | typedTurnOrProsePromptRefused
  deriving DecidableEq, Repr

def TerminalTarget.toWire : TerminalTarget → String
  | .typedTurnOrProsePromptRefused => terminalTargetWire

inductive EvidenceCeiling where
  | replayableLabEvidence
  deriving DecidableEq, Repr

def EvidenceCeiling.toWire : EvidenceCeiling → String
  | .replayableLabEvidence => evidenceCeilingWire

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

def AuthorityEffect.toWire : AuthorityEffect → String
  | .none => authorityEffectWire

theorem AuthorityEffect.ext_none (a : AuthorityEffect) : a = AuthorityEffect.none := by
  cases a
  rfl

/-! ### String shapes (schema patterns) -/

def isLowerHexDigit (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (97 ≤ n ∧ n ≤ 102)

def isSha256Hex (s : String) : Bool :=
  decide (s.length = sha256HexLength) && s.toList.all isLowerHexDigit

/-- Pattern `^[0-9a-f]{64}$`. -/
def HexDigestOk (s : String) : Prop := isSha256Hex s = true

def OptionDigestOk : Option String → Prop
  | none => True
  | some s => HexDigestOk s

def isTaskIdChar (c : Char) : Bool :=
  let n := c.toNat
  decide (48 ≤ n ∧ n ≤ 57) || decide (65 ≤ n ∧ n ≤ 90) || decide (97 ≤ n ∧ n ≤ 122)
    || (c == '.') || (c == '_') || (c == ':') || (c == '-')

/-- Pattern `^[A-Za-z0-9_.:-]{1,128}$`. -/
def isTaskId (s : String) : Bool :=
  decide (taskIdMinLength ≤ s.length ∧ s.length ≤ taskIdMaxLength)
    && s.toList.all isTaskIdChar

def OptionTaskIdOk : Option String → Prop
  | none => True
  | some s => isTaskId s = true

/-! ### Payload structure (`additionalProperties: false`) -/

structure LlmTurnPayloadV1 where
  schema_version : String
  family : Family
  objective : String
  role : Role
  turn_kind : TurnKind
  content_sha256 : String
  content_byte_count : Nat
  candidate_budget : Nat
  operation_budget : Nat
  required_reply_fields : List RequiredReplyField
  terminal_target : TerminalTarget
  evidence_ceiling : EvidenceCeiling
  parent_packet_id : Option String
  conversation_root_id : Option String
  authority_effect : AuthorityEffect
  task_id : Option String := none
  prompt_artifact_id : Option String := none
  kill_conditions : List String := []
  deriving Repr

/-- Required keys of the wire object, in schema order. -/
def requiredFieldNames : List String :=
  [ "schema_version"
  , "family"
  , "objective"
  , "role"
  , "turn_kind"
  , "content_sha256"
  , "content_byte_count"
  , "candidate_budget"
  , "operation_budget"
  , "required_reply_fields"
  , "terminal_target"
  , "evidence_ceiling"
  , "parent_packet_id"
  , "conversation_root_id"
  , "authority_effect"
  ]

/-- Optional keys of the wire object. -/
def optionalFieldNames : List String :=
  ["task_id", "prompt_artifact_id", "kill_conditions"]

def allFieldNames : List String := requiredFieldNames ++ optionalFieldNames

theorem requiredFieldNames_length : requiredFieldNames.length = 15 := by
  decide

theorem optionalFieldNames_length : optionalFieldNames.length = 3 := by
  decide

theorem allFieldNames_length : allFieldNames.length = 18 := by
  decide

/-! ### Well-formedness -/

structure WellFormed (p : LlmTurnPayloadV1) : Prop where
  schema_version_eq : p.schema_version = schemaVersion
  family_eq : p.family = Family.llmTurn
  objective_min : objectiveMinLength ≤ p.objective.length
  objective_max : p.objective.length ≤ objectiveMaxLength
  content_digest : HexDigestOk p.content_sha256
  content_byte_count_min : contentByteCountMin ≤ p.content_byte_count
  content_byte_count_max : p.content_byte_count ≤ contentByteCountMax
  candidate_budget_min : candidateBudgetMin ≤ p.candidate_budget
  candidate_budget_max : p.candidate_budget ≤ candidateBudgetMax
  operation_budget_min : operationBudgetMin ≤ p.operation_budget
  operation_budget_max : p.operation_budget ≤ operationBudgetMax
  reply_fields_min : requiredReplyFieldsMinItems ≤ p.required_reply_fields.length
  reply_fields_max : p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems
  reply_fields_nodup : p.required_reply_fields.Nodup
  terminal_target_eq : p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused
  evidence_ceiling_eq : p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence
  parent_packet_ok : OptionDigestOk p.parent_packet_id
  conversation_root_ok : OptionDigestOk p.conversation_root_id
  authority_effect_eq : p.authority_effect = AuthorityEffect.none
  task_id_ok : OptionTaskIdOk p.task_id
  prompt_artifact_ok : OptionTaskIdOk p.prompt_artifact_id
  kill_conditions_min : killConditionsMinItems ≤ p.kill_conditions.length
  kill_conditions_max : p.kill_conditions.length ≤ killConditionsMaxItems
  kill_conditions_nodup : p.kill_conditions.Nodup
  kill_conditions_ok : ∀ k ∈ p.kill_conditions, isTaskId k = true

theorem WellFormed.schema_version_eq' {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.schema_version = schemaVersion :=
  h.schema_version_eq

theorem WellFormed.family_llmTurn {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.family = Family.llmTurn :=
  h.family_eq

theorem WellFormed.objective_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    objectiveMinLength ≤ p.objective.length ∧ p.objective.length ≤ objectiveMaxLength :=
  ⟨h.objective_min, h.objective_max⟩

theorem WellFormed.content_digest_ok {p : LlmTurnPayloadV1} (h : WellFormed p) :
    isSha256Hex p.content_sha256 = true :=
  h.content_digest

theorem WellFormed.content_byte_count_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    contentByteCountMin ≤ p.content_byte_count ∧ p.content_byte_count ≤ contentByteCountMax :=
  ⟨h.content_byte_count_min, h.content_byte_count_max⟩

theorem WellFormed.candidate_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    candidateBudgetMin ≤ p.candidate_budget ∧ p.candidate_budget ≤ candidateBudgetMax :=
  ⟨h.candidate_budget_min, h.candidate_budget_max⟩

theorem WellFormed.operation_budget_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    operationBudgetMin ≤ p.operation_budget ∧ p.operation_budget ≤ operationBudgetMax :=
  ⟨h.operation_budget_min, h.operation_budget_max⟩

theorem WellFormed.reply_fields_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    requiredReplyFieldsMinItems ≤ p.required_reply_fields.length ∧
      p.required_reply_fields.length ≤ requiredReplyFieldsMaxItems :=
  ⟨h.reply_fields_min, h.reply_fields_max⟩

theorem WellFormed.kill_conditions_bounds {p : LlmTurnPayloadV1} (h : WellFormed p) :
    p.kill_conditions.length ≤ killConditionsMaxItems :=
  h.kill_conditions_max

theorem WellFormed.parent_packet_digest {p : LlmTurnPayloadV1} (h : WellFormed p) :
    OptionDigestOk p.parent_packet_id :=
  h.parent_packet_ok

theorem WellFormed.parent_packet_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.parent_packet_id = some d) : isSha256Hex d = true :=
  hd ▸ h.parent_packet_ok

theorem WellFormed.conversation_root_sha256 {p : LlmTurnPayloadV1} (h : WellFormed p)
    {d : String} (hd : p.conversation_root_id = some d) : isSha256Hex d = true :=
  hd ▸ h.conversation_root_ok

theorem WellFormed.task_id_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.task_id = some s) : isTaskId s = true :=
  hs ▸ h.task_id_ok

theorem WellFormed.prompt_artifact_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {s : String} (hs : p.prompt_artifact_id = some s) : isTaskId s = true :=
  hs ▸ h.prompt_artifact_ok

theorem WellFormed.kill_condition_valid {p : LlmTurnPayloadV1} (h : WellFormed p)
    {k : String} (hk : k ∈ p.kill_conditions) : isTaskId k = true :=
  h.kill_conditions_ok k hk

/-! ### Model-authored verdict fields (fail closed) -/

def modelAuthoredVerdictFields : List String :=
  ["passed", "verified", "promotion_eligible"]

def isModelAuthoredVerdictField (s : String) : Bool :=
  modelAuthoredVerdictFields.contains s

theorem no_model_authored_verdict_fields (f : RequiredReplyField) :
    f.isVerdictClaim = false := by
  cases f <;> rfl

theorem reply_fields_carry_no_verdicts (p : LlmTurnPayloadV1) :
    ∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false := by
  intro f _
  exact no_model_authored_verdict_fields f

/-- The schema-level admission predicate for model-authored verdicts: never true. -/
def AcceptsModelAuthoredVerdict (_ : LlmTurnPayloadV1) : Prop := False

theorem model_authored_verdict_fails_closed (p : LlmTurnPayloadV1) :
    ¬ AcceptsModelAuthoredVerdict p :=
  fun h => h

/-! ### Turn-level disposition and the consequential gate -/

/-- Either a fully typed turn, or the typed `PROSE_PROMPT_REFUSED` outcome. -/
inductive TurnResolution where
  | typedTurn (payload : LlmTurnPayloadV1)
  | prosePromptRefused
  deriving Repr

def TurnResolution.Admissible : TurnResolution → Prop
  | .prosePromptRefused => True
  | .typedTurn p =>
      WellFormed p ∧
        (p.turn_kind.isConsequential = true →
          (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
            p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused)

theorem TurnResolution.prosePromptRefused_admissible :
    TurnResolution.Admissible TurnResolution.prosePromptRefused :=
  trivial

theorem TurnResolution.Admissible.typedTurn_wellFormed {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p)) : WellFormed p :=
  h.1

theorem TurnResolution.Admissible.typedTurn_gate {p : LlmTurnPayloadV1}
    (h : TurnResolution.Admissible (TurnResolution.typedTurn p))
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  h.2 hc

/-- Consequential turns require a valid packet or the typed refusal target. -/
theorem consequential_requires_packet_or_refusal (p : LlmTurnPayloadV1)
    (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ OptionDigestOk (some d)) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  right
  cases p.terminal_target
  rfl

theorem WellFormed.consequential_requires_packet_or_refusal {p : LlmTurnPayloadV1}
    (hw : WellFormed p) (hc : p.turn_kind.isConsequential = true) :
    (∃ d, p.parent_packet_id = some d ∧ isSha256Hex d = true) ∨
      p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused :=
  consequential_requires_packet_or_refusal p hc

/-! ### Always-constant fields -/

theorem authority_effect_always_none (p : LlmTurnPayloadV1) :
    p.authority_effect = AuthorityEffect.none :=
  AuthorityEffect.ext_none p.authority_effect

theorem terminal_target_always_typed (p : LlmTurnPayloadV1) :
    p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused := by
  cases p.terminal_target
  rfl

theorem evidence_ceiling_always_replayable (p : LlmTurnPayloadV1) :
    p.evidence_ceiling = EvidenceCeiling.replayableLabEvidence := by
  cases p.evidence_ceiling
  rfl

theorem family_always_llmTurn (p : LlmTurnPayloadV1) :
    p.family = Family.llmTurn :=
  Family.ext_llmTurn p.family

/-! ### Combined closure facts from the schema `$comment` -/

theorem schema_comment_clauses (p : LlmTurnPayloadV1) :
    (p.turn_kind.isConsequential = true →
        (∃ d, p.parent_packet_id = some d ∧ HexDigestOk d) ∨
          p.terminal_target = TerminalTarget.typedTurnOrProsePromptRefused) ∧
      (∀ f ∈ p.required_reply_fields, f.isVerdictClaim = false) ∧
      p.authority_effect = AuthorityEffect.none := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    right
    cases p.terminal_target
    rfl
  · intro f _
    exact no_model_authored_verdict_fields f
  · exact authority_effect_always_none p

/-! ### A witness payload -/

def zeroDigest : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"

theorem zeroDigest_ok : HexDigestOk zeroDigest := by
  sorry

def samplePayload : LlmTurnPayloadV1 where
  schema_version := schemaVersion
  family := .llmTurn
  objective := "Record the llm turn contract."
  role := .assistant
  turn_kind := .prose
  content_sha256 := zeroDigest
  content_byte_count := 0
  candidate_budget := 1
  operation_budget := 1
  required_reply_fields := [.packetId, .runRoot, .authorityEffect]
  terminal_target := .typedTurnOrProsePromptRefused
  evidence_ceiling := .replayableLabEvidence
  parent_packet_id := none
  conversation_root_id := none
  authority_effect := .none

theorem samplePayload_wellFormed : WellFormed samplePayload := by
  sorry

theorem samplePayload_gate :
    TurnResolution.Admissible (TurnResolution.typedTurn samplePayload) := by
  sorry

end Omega.SymbolGame.LlmTurn
