namespace PrimeTriadPacket

inductive Phase where
  | candidateIntake
  | admittedDeclaration
  | adapterDescent
  | continuationControl
  deriving Repr, BEq, DecidableEq

structure Candidate where
  proposalId : String
  untrustedPayload : String
  declaredClaims : List String
  deriving Repr

structure AdmissionGate where
  isAdmitted : Bool
  rejectionReason : Option String
  admissionTimestamp : String
  deriving Repr

structure BudgetTracker where
  totalBudget : Nat
  controlCost : Nat
  maxOperations : Nat
  operationsConsumed : Nat
  canContinue : Bool
  deriving Repr

structure LossLedger where
  lostDistinctions : List String
  isSound : Bool
  digest : String
  deriving Repr

structure AdapterDescent where
  sourceRepresentation : String
  targetRepresentation : String
  lossLedger : LossLedger
  deriving Repr

structure Packet where
  packetId : String
  phase : Phase
  candidate : Candidate
  admissionGate : AdmissionGate
  budgetTracker : BudgetTracker
  adapterDescent : Option AdapterDescent
  deriving Repr

inductive RefusalCode where
  | unadmittedPacket
  | budgetExhausted
  | unsoundAdapterDescent
  | stopRequested
  deriving Repr, BEq, DecidableEq

inductive MeasurementResult (α : Type) where
  | accepted : α → MeasurementResult α
  | refused : RefusalCode → MeasurementResult α
  deriving Repr

def measurementAllowed (p : Packet) : Bool :=
  p.admissionGate.isAdmitted

def phi1 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket

def gamma2 (p : Packet) : MeasurementResult Nat :=
  if measurementAllowed p then
    MeasurementResult.accepted 0
  else
    MeasurementResult.refused RefusalCode.unadmittedPacket

theorem admission_precedes_measurement_phi1
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [phi1, measurementAllowed, h]

theorem admission_precedes_measurement_gamma2
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  simp [gamma2, measurementAllowed, h]

theorem phi1_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 := by
  simp [phi1, measurementAllowed, h]

theorem gamma2_admitted_accepts
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    gamma2 p = MeasurementResult.accepted 0 := by
  simp [gamma2, measurementAllowed, h]

theorem admission_gate_required_for_measurement
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    phi1 p = MeasurementResult.refused RefusalCode.unadmittedPacket ∧
    gamma2 p = MeasurementResult.refused RefusalCode.unadmittedPacket := by
  exact ⟨admission_precedes_measurement_phi1 p h,
         admission_precedes_measurement_gamma2 p h⟩

theorem admitted_can_measure
    (p : Packet) (h : p.admissionGate.isAdmitted = true) :
    phi1 p = MeasurementResult.accepted 0 ∧
    gamma2 p = MeasurementResult.accepted 0 := by
  exact ⟨phi1_admitted_accepts p h, gamma2_admitted_accepts p h⟩

theorem bounded_operational_termination
    (bt : BudgetTracker)
    (hmax : bt.maxOperations = bt.totalBudget / bt.controlCost)
    (hcons : bt.operationsConsumed ≤ bt.maxOperations) :
    bt.operationsConsumed ≤ bt.totalBudget / bt.controlCost := by
  simpa [hmax] using hcons

structure CanContinueNine (p : Packet) : Prop where
  structuralWellFormed : p.packetId ≠ ""
  candidatePresent : p.candidate.proposalId ≠ ""
  phaseConsistent : p.phase ≠ Phase.candidateIntake
  budgetPositive : 0 < p.budgetTracker.totalBudget
  controlCostPositive : 0 < p.budgetTracker.controlCost
  operationsWithinMax : p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStopSignal : p.budgetTracker.canContinue = true
  adapterSound : ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  lossLedgerDigestPresent : ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""

structure CanContinueSummary (p : Packet) : Prop where
  structural :
    p.packetId ≠ "" ∧
    p.candidate.proposalId ≠ "" ∧
    p.phase ≠ Phase.candidateIntake
  budget :
    0 < p.budgetTracker.totalBudget ∧
    0 < p.budgetTracker.controlCost ∧
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.maxOperations
  noStop :
    p.budgetTracker.canContinue = true ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true) ∧
    (∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ "")

theorem continuation_conjunction_reduction
    (p : Packet) (h : CanContinueNine p) :
    CanContinueSummary p := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨h.structuralWellFormed, h.candidatePresent, h.phaseConsistent⟩
  · exact ⟨h.budgetPositive, h.controlCostPositive, h.operationsWithinMax⟩
  · exact ⟨h.noStopSignal, h.adapterSound, h.lossLedgerDigestPresent⟩

def canContinueN (p : Packet) : Prop :=
  CanContinueNine p

theorem canContinueN_implies_summary
    (p : Packet) (h : canContinueN p) :
    CanContinueSummary p :=
  continuation_conjunction_reduction p h

def adapterSoundBool (p : Packet) : Bool :=
  match p.adapterDescent with
  | none => true
  | some a => a.lossLedger.isSound

def canContinue (p : Packet) : Bool :=
  p.admissionGate.isAdmitted &&
  p.budgetTracker.canContinue &&
  adapterSoundBool p

theorem canContinue_false_if_unadmitted
    (p : Packet) (h : p.admissionGate.isAdmitted = false) :
    canContinue p = false := by
  simp [canContinue, h]

theorem canContinue_false_if_budget_false
    (p : Packet) (h : p.budgetTracker.canContinue = false) :
    canContinue p = false := by
  simp [canContinue, h]

theorem canContinue_false_if_unsound_adapter
    (p : Packet) (a : AdapterDescent)
    (ha : p.adapterDescent = some a)
    (hs : a.lossLedger.isSound = false) :
    canContinue p = false := by
  simp [canContinue, adapterSoundBool, ha, hs]

def descentSound (p : Packet) : Prop :=
  ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true

structure SixAntiCheatHaltingLaws (p : Packet) : Prop where
  noUnadmittedContinuation :
    p.admissionGate.isAdmitted = false → p.budgetTracker.canContinue = false
  noUnsoundAdapterDescent :
    ∀ a, p.adapterDescent = some a → a.lossLedger.isSound = true
  noBudgetOverrun :
    p.budgetTracker.operationsConsumed ≤ p.budgetTracker.totalBudget / p.budgetTracker.controlCost
  noUnrecordedStop :
    p.budgetTracker.canContinue = false →
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations
  noDigestOmission :
    ∀ a, p.adapterDescent = some a → a.lossLedger.digest ≠ ""
  noPhaseSkip :
    p.admissionGate.isAdmitted = true → p.phase ≠ Phase.candidateIntake

theorem six_laws_no_unadmitted_continuation
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hnot : p.admissionGate.isAdmitted = false) :
    p.budgetTracker.canContinue = false :=
  h.noUnadmittedContinuation hnot

theorem six_laws_no_unsound_adapter
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.isSound = true :=
  h.noUnsoundAdapterDescent a ha

theorem six_laws_no_budget_overrun
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    p.budgetTracker.operationsConsumed ≤
      p.budgetTracker.totalBudget / p.budgetTracker.controlCost :=
  h.noBudgetOverrun

theorem six_laws_no_unrecorded_stop
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hstop : p.budgetTracker.canContinue = false) :
    p.budgetTracker.operationsConsumed = p.budgetTracker.maxOperations :=
  h.noUnrecordedStop hstop

theorem six_laws_no_digest_omission
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (a : AdapterDescent) (ha : p.adapterDescent = some a) :
    a.lossLedger.digest ≠ "" :=
  h.noDigestOmission a ha

theorem six_laws_no_phase_skip
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hadm : p.admissionGate.isAdmitted = true) :
    p.phase ≠ Phase.candidateIntake :=
  h.noPhaseSkip hadm

theorem six_laws_imply_descentSound
    (p : Packet) (h : SixAntiCheatHaltingLaws p) :
    descentSound p := by
  intro a ha
  exact h.noUnsoundAdapterDescent a ha

theorem six_laws_canContinue_requires_admitted
    (p : Packet) (h : SixAntiCheatHaltingLaws p)
    (hcont : p.budgetTracker.canContinue = true) :
    p.admissionGate.isAdmitted = true := by
  cases hb : p.admissionGate.isAdmitted
  · exact hb
  · have hstop := h.noUnadmittedContinuation hb
    rw [hstop] at hcont
    contradiction

end PrimeTriadPacket
