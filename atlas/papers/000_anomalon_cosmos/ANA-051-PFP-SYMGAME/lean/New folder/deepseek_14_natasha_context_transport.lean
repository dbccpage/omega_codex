structure GateMetadata where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : Option String
  version : String

def gateIdValue : String := "PFP-14-NATASHA"
def gateNameValue : String := "Natasha Fast-Path Context Transport (Preservation Guardian)"
def characterValue : String := "Natasha"
def roleValue : String := "Fast-Path Context Transport & Escalation Operator"
def authorityEffectValue : Option String := none
def versionValue : String := "0.2.0"

def doctrineText : String :=
  "Soaring above bureaucratic inertia. Swift delivery without loss.\nContext across boundaries must preserve topological invariants."

def objectiveText : String :=
  "Transport execution context, state snapshots, and emergency escalations across subsystem boundaries without semantic attenuation or dropped coordinates."

def fencesList : List String := [
  "Lossless Context Handoff: State snapshots must retain exact 1-cochain digests across process boundaries.",
  "No Truncation: Hand-offs must not drop unclosed obligations or active obstruction records.",
  "Checksum Verification: Ingress payloads must verify checksum parity against origin before allocation."
]

def inputSchemaFields : List (String × String) := [
  ("snapshot_id", "string"),
  ("payload_checksum", "string"),
  ("retained_coordinates", "list[string]"),
  ("dropped_coordinates", "list[string]")
]

def expectedBehaviorText : String :=
  "Audits context handoff packets. If dropped coordinates are non-empty or checksums mismatch, halts with RefusalCode.CONTEXT_TRANSPORT_CORRUPTED."

def narrowestDefensibleClaimText : String :=
  "Verifying snapshot digests during context handoff detects data loss before downstream stage evaluation."

def nextTestNeededText : String :=
  "Simulate truncated state handoff and verify immediate context transport refusal."

def gateMetadata : GateMetadata := {
  gateId := gateIdValue,
  name := gateNameValue,
  character := characterValue,
  role := roleValue,
  authorityEffect := authorityEffectValue,
  version := versionValue
}

structure SnapshotPacket where
  snapshotId : String
  payloadChecksum : String
  retainedCoordinates : List String
  droppedCoordinates : List String

def checksumParity (payloadChecksum originChecksum : String) : Bool :=
  payloadChecksum == originChecksum

def NoTruncation (p : SnapshotPacket) : Prop :=
  p.droppedCoordinates = []

def ChecksumVerification (p : SnapshotPacket) (originChecksum : String) : Prop :=
  p.payloadChecksum = originChecksum

def LosslessContextHandoff (p : SnapshotPacket) (originChecksum : String) : Prop :=
  NoTruncation p ∧ ChecksumVerification p originChecksum

inductive RefusalCode where
  | CONTEXT_TRANSPORT_CORRUPTED

inductive ContextTransportResult where
  | accepted (packet : SnapshotPacket)
  | refused (code : RefusalCode)

def auditPacket (p : SnapshotPacket) (originChecksum : String) : ContextTransportResult :=
  if p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum then
    ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED
  else
    ContextTransportResult.accepted p

theorem audit_refuses_corrupted
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED := by
  unfold auditPacket
  exact if_pos h

theorem valid_handoff_accepted
    (p : SnapshotPacket) (originChecksum : String)
    (h : LosslessContextHandoff p originChecksum) :
    auditPacket p originChecksum = ContextTransportResult.accepted p := by
  unfold auditPacket
  have hnot : ¬ (p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) := by
    intro hc
    cases hc with
    | inl hd => exact hd h.1
    | inr hm => exact hm h.2
  exact if_neg hnot

theorem accepted_implies_valid
    (p : SnapshotPacket) (originChecksum : String)
    (h : auditPacket p originChecksum = ContextTransportResult.accepted p) :
    LosslessContextHandoff p originChecksum := by
  sorry

theorem truncated_handoff_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ []) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inl h)

theorem checksum_mismatch_refused
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum (Or.inr h)

theorem digest_verification_detects_loss
    (p : SnapshotPacket) (originChecksum : String)
    (h : p.droppedCoordinates ≠ [] ∨ p.payloadChecksum ≠ originChecksum) :
    auditPacket p originChecksum =
      ContextTransportResult.refused RefusalCode.CONTEXT_TRANSPORT_CORRUPTED :=
  audit_refuses_corrupted p originChecksum h
