/- Mode 13: Relational Normal Form Chase & Equality Saturation -/

def modeId : Nat := 13
def modeCluster : String := "Cluster III: Group & Cochain Structure"
def storageProfile : String := "sqlite_strict_text_set_v1"

inductive Role where
  | task
  | constraint
  | context
  | output
  | unresolved
deriving DecidableEq, Repr

def Role.all : List Role :=
  [Role.task, Role.constraint, Role.context, Role.output, Role.unresolved]

def Role.spanAllowed : Role → Bool
  | Role.task => true
  | Role.constraint => true
  | Role.context => true
  | Role.unresolved => true
  | Role.output => false

def Role.isResolved : Role → Bool
  | Role.unresolved => false
  | _ => true

structure PromptSpan where
  slot : String
  role : Role
  text : String
deriving DecidableEq, Repr

structure PromptSchema where
  spans : List PromptSpan
deriving Repr

inductive SlotNodup {α : Type} : List α → Prop
  | nil : SlotNodup []
  | cons {a : α} {as : List α} :
      a ∉ as → SlotNodup as → SlotNodup (a :: as)

def PromptSchema.slotList (s : PromptSchema) : List String :=
  s.spans.map (fun p => p.slot)

def SlotUnique (s : PromptSchema) : Prop :=
  SlotNodup s.slotList

def concatText : List String → String
  | [] => ""
  | s :: [] => s
  | s :: ss => s ++ concatText ss

def PromptSchema.reconstruct (s : PromptSchema) : String :=
  concatText (s.spans.map (fun p => p.text))

def PromptSchema.naturalJoin (s : PromptSchema) : String :=
  s.reconstruct

structure RNFProfile where
  original : String
  schema : PromptSchema
  slot_unique : SlotUnique schema
  roles_closed : ∀ p : PromptSpan, p ∈ schema.spans → p.role ∈ Role.all
  db_roles_allowed :
    ∀ p : PromptSpan, p ∈ schema.spans → Role.spanAllowed p.role = true
  lossless : schema.reconstruct = original

def RNFProfile.hasUnresolved (r : RNFProfile) : Prop :=
  ∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved

structure Payload where
  id : Nat
  text : String
deriving DecidableEq, Repr

structure Occurrence where
  slot : String
  payloadId : Nat
  role : Role
deriving DecidableEq, Repr

structure PromptStore where
  payloads : List Payload
  occurrences : List Occurrence
deriving Repr

def containsPayloadText (text : String) (ps : List Payload) : Bool :=
  ps.any (fun p => p.text == text)

def dedupPayloads : List Payload → List Payload
  | [] => []
  | p :: ps =>
      if containsPayloadText p.text ps then
        dedupPayloads ps
      else
        p :: dedupPayloads ps

def SharePayloadStep (before after : PromptStore) : Prop :=
  after.occurrences = before.occurrences ∧
  after.payloads = dedupPayloads before.payloads ∧
  (∀ p : Payload, p ∈ after.payloads →
    ∀ q : Payload, q ∈ after.payloads → p.text = q.text → p.id = q.id)

def canonicalizeRole (r : Role) : Role := r

def RoleCanonicalStep (before after : PromptStore) : Prop :=
  after.payloads = before.payloads ∧
  after.occurrences = before.occurrences.map
    (fun o => { o with role := canonicalizeRole o.role }) ∧
  (∀ o : Occurrence, o ∈ after.occurrences → o.role ∈ Role.all)

def IdentityCompactStep (before after : PromptStore) : Prop :=
  after.payloads = before.payloads ∧
  after.occurrences.map (fun o => (o.payloadId, o.role)) =
    before.occurrences.map (fun o => (o.payloadId, o.role))

def Mode13Step (before after : PromptStore) : Prop :=
  SharePayloadStep before after ∨
  RoleCanonicalStep before after ∨
  IdentityCompactStep before after

inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star r a a
  | step {a b c : α} : Star r a b → r b c → Star r a c

def Joinable {α : Type} (r : α → α → Prop) (a b : α) : Prop :=
  ∃ c : α, Star r a c ∧ Star r b c

def Confluent {α : Type} (r : α → α → Prop) : Prop :=
  ∀ a b c : α, r a b → r a c → Joinable r b c

def Irreducible {α : Type} (r : α → α → Prop) (a : α) : Prop :=
  ∀ b : α, ¬ r a b

inductive NormalFormLevel where
  | nf0
  | nf1
  | nf2
  | nf3
  | nf4
  | nf5
  | nf6
deriving DecidableEq, Repr

structure NormalFormResult where
  level : NormalFormLevel
  schema : PromptSchema
  irreducible : Prop

def maxIterations : Nat := 10
def maxNodes : Nat := 1024

structure BoundedChaseRun where
  iterations : Nat
  nodes : Nat
  iterations_bound : iterations ≤ maxIterations
  nodes_bound : nodes ≤ maxNodes

structure ChaseOutcome where
  initial : PromptStore
  final : PromptStore
  result : NormalFormResult
  reaches : Star Mode13Step initial final
  run : BoundedChaseRun

structure EqualitySaturationConfig where
  iterationBudget : Nat
  nodeBudget : Nat
  iterationBudget_eq : iterationBudget = maxIterations
  nodeBudget_eq : nodeBudget = maxNodes

structure Digest where
  sha256Hex : String
deriving DecidableEq, Repr

opaque digestLexLE : Digest → Digest → Prop

structure ExtractionCost where
  astSize : Nat
  wireBytes : Nat
  digest : Digest
deriving Repr

structure DeterministicExtraction where
  candidates : List ExtractionCost
  chosen : ExtractionCost
  member_chosen : chosen ∈ candidates
  minimal_ast : ∀ c : ExtractionCost, c ∈ candidates → chosen.astSize ≤ c.astSize
  minimal_wire :
    ∀ c : ExtractionCost, c ∈ candidates →
      c.astSize = chosen.astSize → chosen.wireBytes ≤ c.wireBytes
  tie_break_digest :
    ∀ c : ExtractionCost, c ∈ candidates →
      c.astSize = chosen.astSize →
      c.wireBytes = chosen.wireBytes →
      digestLexLE chosen.digest c.digest

structure EgglogRewriteReceipt where
  before : PromptStore
  after : PromptStore
  derivation : Star Mode13Step before after
  sourceBytesBefore : List UInt8
  sourceBytesAfter : List UInt8
  sourceBytesPreserved : sourceBytesAfter = sourceBytesBefore
  occurrenceMultiplicityPreserved :
    after.occurrences.length = before.occurrences.length

theorem rnf_profile_slot_unique (r : RNFProfile) :
    SlotUnique r.schema :=
  r.slot_unique

theorem rnf_profile_roles_closed (r : RNFProfile) :
    ∀ p : PromptSpan, p ∈ r.schema.spans → p.role ∈ Role.all :=
  r.roles_closed

theorem rnf_profile_db_roles_allowed (r : RNFProfile) :
    ∀ p : PromptSpan, p ∈ r.schema.spans → Role.spanAllowed p.role = true :=
  r.db_roles_allowed

theorem rnf_profile_lossless (r : RNFProfile) :
    r.schema.reconstruct = r.original :=
  r.lossless

theorem rnf_profile_natural_join_lossless (r : RNFProfile) :
    r.schema.naturalJoin = r.original := by
  simpa [PromptSchema.naturalJoin] using r.lossless

theorem unresolved_spans_are_explicit (r : RNFProfile) :
    (∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved) →
    ∃ p : PromptSpan, p ∈ r.schema.spans ∧ p.role = Role.unresolved := by
  intro h
  exact h

theorem share_payload_preserves_occurrences
    {before after : PromptStore} (h : SharePayloadStep before after) :
    after.occurrences = before.occurrences :=
  h.1

theorem share_payload_dedups_payloads
    {before after : PromptStore} (h : SharePayloadStep before after) :
    after.payloads = dedupPayloads before.payloads :=
  h.2.1

theorem share_payload_unifies_identical_text
    {before after : PromptStore} (h : SharePayloadStep before after) :
    ∀ p : Payload, p ∈ after.payloads →
      ∀ q : Payload, q ∈ after.payloads → p.text = q.text → p.id = q.id :=
  h.2.2

theorem role_canonical_closed
    {before after : PromptStore} (h : RoleCanonicalStep before after) :
    ∀ o : Occurrence, o ∈ after.occurrences → o.role ∈ Role.all :=
  h.2.2

theorem identity_compact_preserves_payload_ids
    {before after : PromptStore} (h : IdentityCompactStep before after) :
    after.occurrences.map (fun o => (o.payloadId, o.role)) =
      before.occurrences.map (fun o => (o.payloadId, o.role)) :=
  h.2

theorem mode13_chase_confluent :
    Confluent Mode13Step := by
  sorry

theorem mode13_normalizes_to_irreducible_normal_form
    (initial : PromptStore) :
    ∃ final : PromptStore,
      Star Mode13Step initial final ∧ Irreducible Mode13Step final := by
  sorry

theorem normal_form_level_within_six (n : NormalFormLevel) :
    n = NormalFormLevel.nf0 ∨
    n = NormalFormLevel.nf1 ∨
    n = NormalFormLevel.nf2 ∨
    n = NormalFormLevel.nf3 ∨
    n = NormalFormLevel.nf4 ∨
    n = NormalFormLevel.nf5 ∨
    n = NormalFormLevel.nf6 := by
  cases n <;> simp

theorem chase_outcome_reaches (o : ChaseOutcome) :
    Star Mode13Step o.initial o.final :=
  o.reaches

theorem bounded_chase_iterations (r : BoundedChaseRun) :
    r.iterations ≤ 10 := by
  simpa [maxIterations] using r.iterations_bound

theorem bounded_chase_nodes (r : BoundedChaseRun) :
    r.nodes ≤ 1024 := by
  simpa [maxNodes] using r.nodes_bound

theorem chase_outcome_within_budget (o : ChaseOutcome) :
    o.run.iterations ≤ maxIterations ∧ o.run.nodes ≤ maxNodes :=
  ⟨o.run.iterations_bound, o.run.nodes_bound⟩

theorem equality_saturation_config_bounded (c : EqualitySaturationConfig) :
    c.iterationBudget = 10 ∧ c.nodeBudget = 1024 := by
  constructor
  · simpa [maxIterations] using c.iterationBudget_eq
  · simpa [maxNodes] using c.nodeBudget_eq

theorem deterministic_extraction_ast_minimal
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates → e.chosen.astSize ≤ c.astSize :=
  e.minimal_ast

theorem deterministic_extraction_wire_minimal
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates →
      c.astSize = e.chosen.astSize → e.chosen.wireBytes ≤ c.wireBytes :=
  e.minimal_wire

theorem deterministic_extraction_tie_break
    (e : DeterministicExtraction) :
    ∀ c : ExtractionCost, c ∈ e.candidates →
      c.astSize = e.chosen.astSize →
      c.wireBytes = e.chosen.wireBytes →
      digestLexLE e.chosen.digest c.digest :=
  e.tie_break_digest

theorem rewrite_receipt_derivation (r : EgglogRewriteReceipt) :
    Star Mode13Step r.before r.after :=
  r.derivation

theorem rewrite_receipt_zero_loss (r : EgglogRewriteReceipt) :
    r.sourceBytesAfter = r.sourceBytesBefore ∧
    r.after.occurrences.length = r.before.occurrences.length :=
  ⟨r.sourceBytesPreserved, r.occurrenceMultiplicityPreserved⟩
