import Aleph.«0.8.2.0.0.PassageCertificates»
import Aleph.«0.8.2.1.3.ReportedLifts»

/-!
# Interpreting residual and lift records on the executed passage

The primary classifier measures the selected ordered pair. The secondary
readout is the supplied constant zero. Each admitted repair map is the
transition of the specified operation, authorized at the specified source.
The distinguished endpoint in its witness is the actual target. A new
carrier claim in the older lift record still needs its own evidence.
-/

namespace Aleph.MeasuredRepairs

open PrimitivePassage PassageCertificates ObstructionCore
open PrimitiveAdmissibleRepair PrimitiveLiftCertificate

def measured (pair : Nat × Nat) : ObstructionClassifier PState where
  Phi s := if obstP s pair.1 pair.2 then 1 else 0
  Gamma _ := 0

theorem exact_iff_inactive (pair : Nat × Nat) (s : PState) :
    (measured pair).IsExactRepair s ↔ obstP s pair.1 pair.2 = false := by
  cases eq : obstP s pair.1 pair.2 <;> simp [measured, ObstructionClassifier.IsExactRepair, eq]

theorem measured_discharge {h s op t pair cost policy} (cert : Certificate h s op t pair cost policy) :
    ¬ (measured pair).IsExactRepair s ∧ (measured pair).IsExactRepair t := by
  refine ⟨?_, (exact_iff_inactive pair t).mpr cert.discharged⟩
  intro exactSource
  have inactive := (exact_iff_inactive pair s).mp exactSource
  rw [cert.active] at inactive
  contradiction

def operationSystem (s : PState) (op : Operation) : AdmissibleRepairSystem PState where
  admissible r := op.authorized s = true ∧ r = fun u => step u op.event

def admissibleWitness {h s op t pair cost policy} (cert : Certificate h s op t pair cost policy) :
    AdmissibleRepairWitness (operationSystem s op) t s where
  repair u := step u op.event
  admissible_repair := ⟨cert.authorized, rfl⟩
  repairs_to_zero := cert.executed.symm

/-- A successful passage starts with an active error. The legacy certificate
requires an exact classifier at the source of the map itself. -/
theorem active_source_excludes_legacy_certificate {h s op t pair cost policy}
    (cert : Certificate h s op t pair cost policy) :
    ¬ PrimitiveRepairCertificate.HasRepairCertificate (measured pair) (operationSystem s op) t s :=
  fun old => (measured_discharge cert).1
    (PrimitiveRepairCertificate.hasCertificate_implies_exact _ _ _ _ old)

theorem target_packet_reports_discharge {h s op t pair cost policy}
    (cert : Certificate h s op t pair cost policy) :
    let packet := PrimitiveTerminalPacket.packetFor (measured pair) t .repaired true
    packet.status = .exactRepair ∧ PrimitiveTerminalPacket.ReportedRepaired packet := by
  constructor
  · apply (PrimitiveTerminalPacket.packet_exact_iff _ _ _).mpr
    exact (measured_discharge cert).2
  · exact ⟨rfl, rfl⟩

/-- The admitted map acts as the represented step on every input.
Two distinct reachable halted states rule out every constant map. -/
theorem no_constant_collapse (s : PState) (op : Operation) (target : PState) :
    NoTrivialRepairCollapse (operationSystem s op) target := by
  intro allowed
  have eq := allowed.2
  let frozen := replayP [.halt] genesisP
  let funded := replayP [.setBudget 1, .halt] genesisP
  have left : target = frozen := (congrFun eq frozen).trans (step_halted _ _ rfl)
  have right : target = funded := (congrFun eq funded).trans (step_halted _ _ rfl)
  have impossible : (0 : Nat) = 1 := congrArg PState.budget (left.symm.trans right)
  contradiction

theorem inactive_classifier_without_repair (op : Operation) :
    (measured (0, 1)).IsExactRepair genesisP ∧
    ∀ h t cost policy, ¬ Certificate h genesisP op t (0, 1) cost policy := by
  refine ⟨rfl, ?_⟩
  intro h t cost policy cert
  exact Bool.noConfusion cert.active

/-- Fix four propositions in the legacy lift record by the replay. Carry the
separate, caller-specified carrier claim explicitly. -/
def liftClaims (h : List PEvent) (s : PState) (op : Operation) (t : PState) (pair : Nat × Nat)
    (policy : Preservation) (carrierClaim : Prop) : LiftEvidence where
  sourceObstruction := obstP s pair.1 pair.2 = true
  newCarrierDeclared := carrierClaim
  replayAvailable := s = replayP h genesisP ∧ t = step s op.event
  residualReduced := obstP t pair.1 pair.2 = false
  closurePreserved := Preserves policy s t

theorem checked_lift_iff_carrier {h s op t pair cost policy} (cert : Certificate h s op t pair cost policy)
    (carrierClaim : Prop) :
    HasLiftCertificate (liftClaims h s op t pair policy carrierClaim) ↔ carrierClaim := by
  rw [hasLift_iff_fields]
  constructor
  · exact fun fields => fields.2.1
  · intro fresh
    exact ⟨cert.active, fresh, ⟨cert.replayed, cert.executed⟩, cert.discharged, cert.preserved⟩

/-- The older gate dispatch, supplied packet flag, and zero-assignment can all
report success on the same unfunded proposal whose executed residual stays one. -/
theorem reported_success_without_execution :
    let history := PassageReports.forwardHistory
    let s := replayP history genesisP
    let op := Operation.extend [0]
    let t := step s op.event
    PrimitiveRepairBoundary.reportedDecision ⟨true, true, true, true⟩ = .repaired ∧
    PrimitiveTerminalPacket.ReportedRepaired (PrimitiveTerminalPacket.packetFor
      (measured (0, 1)) s .repaired true) ∧
    (PrimitiveLiftCandidate.assignedZeroResult 1 1).phi_after = 0 ∧
    (measured (0, 1)).Phi t = 1 ∧ t = s ∧
    check history s op t (0, 1) 1 .projectOldReport = false := by
  refine ⟨rfl, ⟨rfl, rfl⟩, rfl, by decide, by decide, by decide⟩

/-- The same authorized, funded execution separates its first requested pair
and leaves the second active. Acceptance depends on the requested pair. -/
theorem executed_extension_leaves_other_demand :
    let history := PassageReports.forwardHistory ++
      [.admitOcc 2, .assertWit 0 2, .admitWit 0 2, .protect 0 2, .setBudget 1]
    let s := replayP history genesisP
    let op := Operation.extend [1]
    let t := step s op.event
    op.authorized s = true ∧ s ≠ t ∧
    check history s op t (0, 1) 1 .projectOldReport = true ∧
    obstP s 0 2 = true ∧ obstP t 0 2 = true ∧
    check history s op t (0, 2) 1 .projectOldReport = false := by decide

#print axioms measured_discharge
#print axioms admissibleWitness
#print axioms active_source_excludes_legacy_certificate
#print axioms target_packet_reports_discharge
#print axioms no_constant_collapse
#print axioms inactive_classifier_without_repair
#print axioms checked_lift_iff_carrier
#print axioms reported_success_without_execution
#print axioms executed_extension_leaves_other_demand

end Aleph.MeasuredRepairs
