import Mathlib

namespace PFP13Woland

def gateId : String := "PFP-13-WOLAND"
def gateName : String := "Woland Master Reality Gatekeeper"
def gateRole : String := "Master Reality Gatekeeper & Irrevocable Status Arbiter"
def authorityEffect : String := "None"
def gateVersion : String := "0.2.0"

abbrev CochainValue := Rat

inductive TerminalStatus where
  | Exact
  | StabilizedSurvivor
  | OpenObstruction
  | Refused
  deriving DecidableEq, Repr

def TerminalStatus.tag : TerminalStatus → String
  | .Exact => "Exact"
  | .StabilizedSurvivor => "StabilizedSurvivor"
  | .OpenObstruction => "OpenObstruction"
  | .Refused => "Refused"

inductive RefusalCause where
  | typedRefusal
  | missingBoundaryMap
  | absentCoboundaryWitness
  | absentDualCertificate
  | absentObstructionCertificate
  | gatePolicyBreach
  deriving DecidableEq, Repr

inductive CochainClass where
  | zeroZero
  | positiveZero
  | positiveGamma2
  | other
  deriving DecidableEq, Repr

inductive DiagnosticKind where
  | verificationGap
  | closureDefect
  deriving DecidableEq, Repr

def missingDualDiagnostic : DiagnosticKind := .verificationGap

theorem missing_dual_is_verification_gap :
    missingDualDiagnostic = .verificationGap := rfl

structure InputPacket where
  packetId : String
  phi1 : CochainValue
  gamma2 : CochainValue
  isRefused : Bool
  refusalCode : Option String
  deriving Repr

structure CoboundaryWitness where
  verified : Bool
  deriving Repr

structure DualCertificate where
  verified : Bool
  deriving Repr

structure ObstructionCertificate where
  checked : Bool
  deriving Repr

structure GateContext where
  coboundary : Option CoboundaryWitness
  dual : Option DualCertificate
  obstruction : Option ObstructionCertificate
  boundaryMapPresent : Bool
  policyOk : Bool
  deriving Repr

def verifiedCoboundary (ctx : GateContext) : Bool :=
  match ctx.coboundary with
  | some w => w.verified
  | none => false

def verifiedDual (ctx : GateContext) : Bool :=
  match ctx.dual with
  | some w => w.verified
  | none => false

def obstructionChecked (ctx : GateContext) : Bool :=
  match ctx.obstruction with
  | some w => w.checked
  | none => false

def admissible (p : InputPacket) : Prop :=
  0 ≤ p.phi1 ∧ 0 ≤ p.gamma2

def computedClass (p : InputPacket) : CochainClass :=
  if p.gamma2 > 0 then
    .positiveGamma2
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      .zeroZero
    else if p.phi1 > 0 then
      .positiveZero
    else
      .other
  else
    .other

def refusalCause? (p : InputPacket) (ctx : GateContext) : Option RefusalCause :=
  if p.isRefused then
    some .typedRefusal
  else if !ctx.boundaryMapPresent then
    some .missingBoundaryMap
  else if !ctx.policyOk then
    some .gatePolicyBreach
  else if p.gamma2 > 0 then
    if obstructionChecked ctx then
      none
    else
      some .absentObstructionCertificate
  else if p.gamma2 = 0 then
    if p.phi1 = 0 then
      if verifiedCoboundary ctx then
        none
      else
        some .absentCoboundaryWitness
    else if p.phi1 > 0 then
      if verifiedDual ctx then
        none
      else
        some .absentDualCertificate
    else
      some .gatePolicyBreach
  else
    some .gatePolicyBreach

def classify (p : InputPacket) (ctx : GateContext) : TerminalStatus :=
  match refusalCause? p ctx with
  | some _ => .Refused
  | none =>
      if p.gamma2 > 0 then
        .OpenObstruction
      else if p.gamma2 = 0 ∧ p.phi1 = 0 then
        .Exact
      else if p.gamma2 = 0 ∧ p.phi1 > 0 then
        .StabilizedSurvivor
      else
        .Refused

structure ReceiptPayload where
  problemId : String
  candidateId : String
  verifierVersion : String
  packet : InputPacket
  context : GateContext
  computedClass : CochainClass
  status : TerminalStatus
  refusalCause : Option RefusalCause
  deriving Repr

def mkPayload
    (problemId candidateId verifierVersion : String)
    (p : InputPacket) (ctx : GateContext) : ReceiptPayload :=
  { problemId := problemId
    candidateId := candidateId
    verifierVersion := verifierVersion
    packet := p
    context := ctx
    computedClass := computedClass p
    status := classify p ctx
    refusalCause := refusalCause? p ctx }

def payloadDigest (payload : ReceiptPayload) : String :=
  payload.problemId ++ "|" ++
  payload.candidateId ++ "|" ++
  payload.verifierVersion ++ "|" ++
  payload.packet.packetId ++ "|" ++
  payload.status.tag

structure Digest where
  sha256 : String
  deriving Repr

structure SealedReceipt where
  payload : ReceiptPayload
  digest : Digest
  deriving Repr

def sealReceipt (payload : ReceiptPayload) : Option SealedReceipt :=
  if payload.status = .Refused then
    none
  else
    some { payload := payload, digest := { sha256 := payloadDigest payload } }

def DigestBindsContent (d : Digest) (payload : ReceiptPayload) : Prop :=
  d.sha256 = payloadDigest payload

def DigestEstablishesAuthenticity (_d : Digest) : Prop :=
  False

theorem digest_does_not_establish_authenticity (d : Digest) :
    ¬ DigestEstablishesAuthenticity d := by
  simp [DigestEstablishesAuthenticity]

theorem exact_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .Exact) :
    p.phi1 = 0 ∧ p.gamma2 = 0 ∧ verifiedCoboundary ctx = true := by
  sorry

theorem stabilized_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .StabilizedSurvivor) :
    p.phi1 > 0 ∧ p.gamma2 = 0 ∧ verifiedDual ctx = true := by
  sorry

theorem open_requires (p : InputPacket) (ctx : GateContext)
    (h : classify p ctx = .OpenObstruction) :
    p.gamma2 > 0 ∧ obstructionChecked ctx = true := by
  sorry

theorem refused_on_typed_refusal (p : InputPacket) (ctx : GateContext)
    (h : p.isRefused = true) :
    classify p ctx = .Refused := by
  sorry

theorem terminal_status_exhaustive (s : TerminalStatus) :
    s = .Exact ∨ s = .StabilizedSurvivor ∨
    s = .OpenObstruction ∨ s = .Refused := by
  cases s <;> simp

theorem terminal_status_partition
    (p : InputPacket) (ctx : GateContext) (h : admissible p) :
    (classify p ctx = .Exact) ∨
    (classify p ctx = .StabilizedSurvivor) ∨
    (classify p ctx = .OpenObstruction) ∨
    (classify p ctx = .Refused) := by
  exact terminal_status_exhaustive (classify p ctx)

theorem terminal_status_disjoint :
    (TerminalStatus.Exact ≠ .StabilizedSurvivor) ∧
    (TerminalStatus.Exact ≠ .OpenObstruction) ∧
    (TerminalStatus.Exact ≠ .Refused) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .OpenObstruction) ∧
    (TerminalStatus.StabilizedSurvivor ≠ .Refused) ∧
    (TerminalStatus.OpenObstruction ≠ .Refused) := by
  simp

theorem seal_only_after_checks
    (payload : ReceiptPayload) (r : SealedReceipt)
    (h : sealReceipt payload = some r) :
    payload.status ≠ .Refused := by
  sorry

theorem classify_deterministic
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    classify p ctx = classify q ctx' := by
  cases hp
  cases hc
  rfl

theorem identical_inputs_identical_receipt
    (problemId candidateId verifierVersion : String)
    (p q : InputPacket) (ctx ctx' : GateContext)
    (hp : p = q) (hc : ctx = ctx') :
    mkPayload problemId candidateId verifierVersion p ctx =
    mkPayload problemId candidateId verifierVersion q ctx' := by
  cases hp
  cases hc
  rfl

end PFP13Woland
