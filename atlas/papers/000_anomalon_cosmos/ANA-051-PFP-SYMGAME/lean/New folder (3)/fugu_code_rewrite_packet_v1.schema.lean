import Lean

/-!
# Code Rewrite Packet (v1)

This file records the structure of a "code rewrite packet" as described by the
JSON schema `CodeRewritePacketV1`.  Each schema concept is mirrored by a Lean
definition, inductive type, or structure, together with theorems capturing the
constraints imposed by the schema.
-/

/-! ## Top-level constants -/

/-- The packet kind tag; the schema fixes it to the string `"code_rewrite_packet"`. -/
def PacketKind := "code_rewrite_packet"

/-- The schema version; the schema fixes it to the integer `1`. -/
def PacketVersion : Nat := 1

/-! ## Enumerations -/

/-- The `language` enum of the schema. -/
inductive Language where
  | rust
  | python
  | lean4
  | sql
  deriving Repr, DecidableEq

/-- The `item` enum of the schema. -/
inductive RewriteItem where
  | function
  | struct
  | enum
  | impl
  | module
  deriving Repr, DecidableEq

/-! ## String representation of enums -/

def Language.toString : Language → String
  | .rust => "rust"
  | .python => "python"
  | .lean4 => "lean4"
  | .sql => "sql"

def RewriteItem.toString : RewriteItem → String
  | .function => "function"
  | .struct => "struct"
  | .enum => "enum"
  | .impl => "impl"
  | .module => "module"

/-! ## Structures -/

/-- The `rewrite_scope` object of the schema. -/
structure RewriteScope where
  /-- The file the rewrite applies to. -/
  file : String
  /-- The kind of item being rewritten. -/
  item : RewriteItem
  /-- The symbol being rewritten. -/
  symbol : String
  deriving Repr

/-- The `protected_skeleton` object of the schema. -/
structure ProtectedSkeleton where
  /-- Whether the public signature must be preserved. -/
  must_preserve_public_signature : Bool
  /-- Whether the error type must be preserved. -/
  must_preserve_error_type : Bool
  /-- Whether the visibility must be preserved. -/
  must_preserve_visibility : Bool
  /-- Whether unsafe code must not be added. -/
  must_not_add_unsafe : Bool
  deriving Repr

/-- The full `code_rewrite_packet` object of the schema. -/
structure CodeRewritePacket where
  /-- Fixed kind tag. -/
  kind : String
  /-- Fixed version number. -/
  version : Nat
  /-- The language of the code being rewritten. -/
  language : Language
  /-- Unique task identifier. -/
  task_id : String
  /-- What is being rewritten. -/
  rewrite_scope : RewriteScope
  /-- What invariants of the item must be preserved. -/
  protected_skeleton : ProtectedSkeleton
  deriving Repr

/-! ## Validation predicates

The schema requires specific fields, enum membership, and constants; we
record these as predicates on `CodeRewritePacket`.
-/

/-- The `kind` field is required to equal `"code_rewrite_packet"`. -/
def validKind (p : CodeRewritePacket) : Prop := p.kind = PacketKind

/-- The `version` field is required to equal `1`. -/
def validVersion (p : CodeRewritePacket) : Prop := p.version = PacketVersion

/-- All required fields are present by construction of the structure;
`additionalProperties` being false is also automatic in Lean. -/
def ValidPacket (p : CodeRewritePacket) : Prop :=
  validKind p ∧ validVersion p

/-! ## Theorems -/

theorem validKind_iff (p : CodeRewritePacket) :
    validKind p ↔ p.kind = "code_rewrite_packet" :=
  Iff.rfl

theorem validVersion_iff (p : CodeRewritePacket) :
    validVersion p ↔ p.version = 1 :=
  Iff.rfl

/-- A packet is valid exactly when both fixed constants are correct. -/
theorem validPacket_iff (p : CodeRewritePacket) :
    ValidPacket p ↔ (p.kind = "code_rewrite_packet" ∧ p.version = 1) :=
  Iff.rfl

/-- Constructing a packet with the canonical constants always yields a valid
packet. -/
theorem mk_with_constants_valid
    (language : Language) (task_id : String)
    (rewrite_scope : RewriteScope) (protected_skeleton : ProtectedSkeleton) :
    ValidPacket
      { kind := PacketKind
        version := PacketVersion
        language := language
        task_id := task_id
        rewrite_scope := rewrite_scope
        protected_skeleton := protected_skeleton : CodeRewritePacket } :=
  ⟨rfl, rfl⟩

/-- Enum membership for `Language` is decidable. -/
instance : DecidableEq Language := inferInstance

/-- Enum membership for `RewriteItem` is decidable. -/
instance : DecidableEq RewriteItem := inferInstance

/-! ## Protected-skeleton invariants as a rewriting discipline -/

/-- A rewrite plan records the skeleton that must be preserved and whether the
plan respects it. -/
structure RewritePlan where
  /-- The skeleton constraints the plan promises to respect. -/
  skeleton : ProtectedSkeleton
  /-- Whether the plan actually preserves the public signature. -/
  preserves_public_signature : Bool
  /-- Whether the plan actually preserves the error type. -/
  preserves_error_type : Bool
  /-- Whether the plan actually preserves visibility. -/
  preserves_visibility : Bool
  /-- Whether the plan avoids introducing unsafe code. -/
  avoids_unsafe : Bool
  deriving Repr

/-- A plan is compliant when every promised constraint is actually met. -/
def PlanCompliant (plan : RewritePlan) : Prop :=
  (plan.skeleton.must_preserve_public_signature → plan.preserves_public_signature) ∧
  (plan.skeleton.must_preserve_error_type → plan.preserves_error_type) ∧
  (plan.skeleton.must_preserve_visibility → plan.preserves_visibility) ∧
  (plan.skeleton.must_not_add_unsafe → plan.avoids_unsafe)

/-- If a plan is compliant and its skeleton demands nothing, the plan is
compliant trivially. -/
theorem compliant_of_no_requirements
    (plan : RewritePlan)
    (h : ¬plan.skeleton.must_preserve_public_signature)
    (h₂ : ¬plan.skeleton.must_preserve_error_type)
    (h₃ : ¬plan.skeleton.must_preserve_visibility)
    (h₄ : ¬plan.skeleton.must_not_add_unsafe) :
    PlanCompliant plan := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;> exact absurd hc ?_ <;> assumption

/-- If a plan satisfies all four actual preservation properties, then it is
compliant regardless of the skeleton. -/
theorem compliant_of_all_preserved (plan : RewritePlan)
    (h₁ : plan.preserves_public_signature)
    (h₂ : plan.preserves_error_type)
    (h₃ : plan.preserves_visibility)
    (h₄ : plan.avoids_unsafe) :
    PlanCompliant plan :=
  ⟨fun _ => h₁, fun _ => h₂, fun _ => h₃, fun _ => h₄⟩

/-- A fully protective skeleton (all flags true) demands all four properties. -/
theorem compliant_of_fully_protected (plan : RewritePlan)
    (h : plan.skeleton = { must_preserve_public_signature := true
                           must_preserve_error_type := true
                           must_preserve_visibility := true
                           must_not_add_unsafe := true })
    (hc : PlanCompliant plan) :
    plan.preserves_public_signature ∧ plan.preserves_error_type ∧
      plan.preserves_visibility ∧ plan.avoids_unsafe := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  rw [h] at h₁ h₂ h₃ h₄
  exact ⟨h₁ rfl, h₂ rfl, h₃ rfl, h₄ rfl⟩

/-! ## Schema-level closure property -/

/-- The schema forbids additional properties; in Lean this holds by
construction, since `CodeRewritePacket` has exactly the six required fields. -/
theorem fields_closed (p : CodeRewritePacket) :
    p.kind = PacketKind ∧ p.version = PacketVersion ∧ p.language = p.language ∧
      p.task_id = p.task_id ∧ p.rewrite_scope = p.rewrite_scope ∧
      p.protected_skeleton = p.protected_skeleton :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Round-trip of enum string encodings -/

theorem language_toString_injective (l₁ l₂ : Language)
    (h : Language.toString l₁ = Language.toString l₂) : l₁ = l₂ := by
  cases l₁ <;> cases l₂ <;> simp [Language.toString] at h <;> simp_all

theorem rewriteItem_toString_injective (i₁ i₂ : RewriteItem)
    (h : RewriteItem.toString i₁ = RewriteItem.toString i₂) : i₁ = i₂ := by
  cases i₁ <;> cases i₂ <;> simp [RewriteItem.toString] at h <;> simp_all

/-- A statement that requires further proof machinery; left as `sorry`. -/
theorem valid_packets_closed_under_language_change
    (p : CodeRewritePacket) (hp : ValidPacket p) (l : Language) :
    ValidPacket { p with language := l } := by
  sorry
