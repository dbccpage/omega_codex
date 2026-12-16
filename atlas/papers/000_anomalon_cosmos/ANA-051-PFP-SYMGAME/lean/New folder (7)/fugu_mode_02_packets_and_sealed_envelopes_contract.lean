/-
  Mode 02: Packets & Sealed Envelopes
  Cluster I: Carrier & Representation
  AuthorityEffect: None

  Formalization of the content-addressed envelope lifecycle:
  Problem → Candidate → Contract → Receipt, with SHA-256 commitments,
  a fail-closed verifier, and explicit failure modes.
-/

namespace Mode02

/-! ## Cryptographic commitments -/

/-- A SHA-256 Merkle digest, modeled as a byte string. -/
structure Digest where
  bytes : List UInt8
deriving DecidableEq, Repr

/-- JSON/YAML wire payload bytes. -/
abbrev Payload := List UInt8

/-- The four-object packet lifecycle. -/
inductive PacketKind where
  | problem
  | candidate
  | contract
  | receipt
deriving DecidableEq, Repr

namespace PacketKind

/-- Strict ordering of lifecycle stages. -/
def rank : PacketKind → Nat
  | problem => 0
  | candidate => 1
  | contract => 2
  | receipt => 3

/-- The permitted successor of each stage. -/
def next : PacketKind → Option PacketKind
  | problem => some candidate
  | candidate => some contract
  | contract => some receipt
  | receipt => none

end PacketKind

/-- Envelope metadata: schema identity, issuer, and Merkle parent link. -/
structure EnvelopeMetadata where
  schemaId : String
  issuer : String
  parent : Option Digest
deriving DecidableEq, Repr

/-- The content that is committed to by an envelope digest. -/
structure Content where
  kind : PacketKind
  metadata : EnvelopeMetadata
  payload : Payload
deriving DecidableEq, Repr

/-- Abstract SHA-256 Merkle commitment over envelope content. -/
opaque sha256 : Content → Digest

/-- Collision resistance of the commitment. This is the cryptographic
    assumption required for content addressing to detect tampering. -/
axiom sha256_collision_resistant :
  ∀ {c₁ c₂ : Content}, sha256 c₁ = sha256 c₂ → c₁ = c₂

/-- A sealed, content-addressed envelope. Its digest is determined by its
    content, so it is immutable by construction. -/
structure Envelope where
  content : Content
deriving DecidableEq, Repr

namespace Envelope

/-- Mint a sealed envelope from content. -/
def mint (c : Content) : Envelope :=
  { content := c }

/-- The envelope's content-addressed SHA-256 digest. -/
def digest (e : Envelope) : Digest :=
  sha256 e.content

@[simp] theorem digest_mint (c : Content) :
    (mint c).digest = sha256 c := rfl

/-- Equal digests imply equal content, by collision resistance. -/
theorem digest_injective {e₁ e₂ : Envelope} (h : e₁.digest = e₂.digest) :
    e₁.content = e₂.content := by
  apply sha256_collision_resistant
  simpa [Envelope.digest] using h

end Envelope

/-- Any payload modification requires minting a new envelope whose digest
    differs from the original. -/
theorem modified_payload_requires_new_digest
    {c₁ c₂ : Content} (h : c₁ ≠ c₂) :
    (Envelope.mint c₁).digest ≠ (Envelope.mint c₂).digest := by
  intro hd
  have hd' : sha256 c₁ = sha256 c₂ := by
    simpa [Envelope.mint, Envelope.digest] using hd
  exact h (sha256_collision_resistant hd')

/-- A modified payload must be carried by a distinct sealed envelope. -/
theorem modified_payload_requires_new_envelope
    {c₁ c₂ : Content} (h : c₁ ≠ c₂) :
    Envelope.mint c₁ ≠ Envelope.mint c₂ := by
  intro he
  apply h
  simpa [Envelope.m
