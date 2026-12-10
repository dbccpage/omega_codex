import Aleph.«0.8.2.1.1.RepairWitnesses»

/-!
# Boundary and terminal reports

The boundary dispatch reads four supplied flags. A terminal packet records the
computed classifier status and the supplied boundary and certificate flag.
-/

namespace ObstructionCore
namespace PrimitiveRepairBoundary

universe u

variable {Q : Type u}

inductive RepairBoundaryStatus where
  | repaired
  | noRule
  | budgetUnknown
  | refused
  deriving DecidableEq, Repr

structure RepairBoundaryInput where
  hasRule : Bool
  withinBudget : Bool
  policyAllowed : Bool
  hasAdmissibleWitness : Bool

def reportedDecision :
    RepairBoundaryInput → RepairBoundaryStatus :=
  fun input =>
    if input.policyAllowed = false then
      RepairBoundaryStatus.refused
    else if input.hasRule = false then
      RepairBoundaryStatus.noRule
    else if input.withinBudget = false then
      RepairBoundaryStatus.budgetUnknown
    else if input.hasAdmissibleWitness = true then
      RepairBoundaryStatus.repaired
    else
      RepairBoundaryStatus.noRule

theorem policy_failure_routes_refused
    (input : RepairBoundaryInput)
    (hPolicy : input.policyAllowed = false) :
    reportedDecision input = RepairBoundaryStatus.refused := by
  cases input
  simp_all [reportedDecision]

theorem missing_rule_routes_noRule
    (input : RepairBoundaryInput)
    (hPolicy : input.policyAllowed = true)
    (hRule : input.hasRule = false) :
    reportedDecision input = RepairBoundaryStatus.noRule := by
  cases input
  simp_all [reportedDecision]

theorem budget_failure_routes_budgetUnknown
    (input : RepairBoundaryInput)
    (hPolicy : input.policyAllowed = true)
    (hRule : input.hasRule = true)
    (hBudget : input.withinBudget = false) :
    reportedDecision input = RepairBoundaryStatus.budgetUnknown := by
  cases input
  simp_all [reportedDecision]

theorem admissible_witness_routes_repaired
    (input : RepairBoundaryInput)
    (hPolicy : input.policyAllowed = true)
    (hRule : input.hasRule = true)
    (hBudget : input.withinBudget = true)
    (hWitness : input.hasAdmissibleWitness = true) :
    reportedDecision input = RepairBoundaryStatus.repaired := by
  cases input
  simp_all [reportedDecision]

theorem repaired_requires_policy_rule_budget_and_witness
    (input : RepairBoundaryInput)
    (hRepaired :
      reportedDecision input = RepairBoundaryStatus.repaired) :
    input.policyAllowed = true ∧
      input.hasRule = true ∧
      input.withinBudget = true ∧
      input.hasAdmissibleWitness = true := by
  cases input with
  | mk hasRule withinBudget policyAllowed hasAdmissibleWitness =>
    cases policyAllowed <;> cases hasRule <;> cases withinBudget <;> cases hasAdmissibleWitness <;> simp_all [reportedDecision]

theorem repairBoundary_repaired_iff
    (input : RepairBoundaryInput) :
    reportedDecision input = RepairBoundaryStatus.repaired ↔
      input.policyAllowed = true ∧
      input.hasRule = true ∧
      input.withinBudget = true ∧
      input.hasAdmissibleWitness = true := by
  constructor
  · exact repaired_requires_policy_rule_budget_and_witness input
  · intro h
    exact admissible_witness_routes_repaired
      input h.1 h.2.1 h.2.2.1 h.2.2.2

theorem repairBoundary_refused_iff
    (input : RepairBoundaryInput) :
    reportedDecision input = RepairBoundaryStatus.refused ↔
      input.policyAllowed = false := by
  cases input with
  | mk hasRule withinBudget policyAllowed hasAdmissibleWitness =>
    cases policyAllowed <;> cases hasRule <;> cases withinBudget <;> cases hasAdmissibleWitness <;> decide

theorem repairBoundary_budgetUnknown_iff
    (input : RepairBoundaryInput) :
    reportedDecision input = RepairBoundaryStatus.budgetUnknown ↔
      input.policyAllowed = true ∧
      input.hasRule = true ∧
      input.withinBudget = false := by
  cases input with
  | mk hasRule withinBudget policyAllowed hasAdmissibleWitness =>
    cases policyAllowed <;> cases hasRule <;> cases withinBudget <;> cases hasAdmissibleWitness <;> decide

theorem repairBoundary_noRule_iff
    (input : RepairBoundaryInput) :
    reportedDecision input = RepairBoundaryStatus.noRule ↔
      (input.policyAllowed = true ∧ input.hasRule = false) ∨
      (input.policyAllowed = true ∧
        input.hasRule = true ∧
        input.withinBudget = true ∧
        input.hasAdmissibleWitness = false) := by
  cases input with
  | mk hasRule withinBudget policyAllowed hasAdmissibleWitness =>
    cases policyAllowed <;> cases hasRule <;> cases withinBudget <;> cases hasAdmissibleWitness <;> decide

theorem refused_not_repaired :
    RepairBoundaryStatus.refused ≠ RepairBoundaryStatus.repaired := by
  decide

theorem noRule_not_repaired :
    RepairBoundaryStatus.noRule ≠ RepairBoundaryStatus.repaired := by
  decide

theorem budgetUnknown_not_repaired :
    RepairBoundaryStatus.budgetUnknown ≠ RepairBoundaryStatus.repaired := by
  decide

def ExactStatusNoCertificate
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) : Prop :=
  C.IsExactRepair q ∧
    ¬ PrimitiveRepairCertificate.HasRepairCertificate C S zeroClass q

theorem exactStatusNoCertificate_implies_exact
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) :
    ExactStatusNoCertificate C S zeroClass q → C.IsExactRepair q :=
  fun h => h.1

theorem exactStatusNoCertificate_implies_no_certificate
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q) :
    ExactStatusNoCertificate C S zeroClass q →
      ¬ PrimitiveRepairCertificate.HasRepairCertificate C S zeroClass q :=
  fun h => h.2

theorem certificate_excludes_exactStatusNoCertificate
    (C : ObstructionClassifier Q)
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q)
    (zeroClass : Q) (q : Q)
    (cert : PrimitiveRepairCertificate.RepairCertificate C S zeroClass q) :
    ¬ ExactStatusNoCertificate C S zeroClass q := by
  intro h
  exact h.2 ⟨cert⟩

theorem exact_status_without_certificate_under_empty_system
    (C : ObstructionClassifier Q) (zeroClass : Q) (q : Q)
    (hExact : C.IsExactRepair q) :
    ExactStatusNoCertificate C (PrimitiveRepairCertificate.certificateEmptyRepairSystem Q) zeroClass q :=
  ⟨hExact, PrimitiveRepairCertificate.no_certificate_under_certificate_empty_system C zeroClass q⟩

end PrimitiveRepairBoundary
end ObstructionCore

namespace ObstructionCore
namespace PrimitiveTerminalPacket

universe u

variable {Q : Type u}

open PrimitiveRepairBoundary

structure TerminalPacket (C : ObstructionClassifier Q) (q : Q) where
  status : ObstructionStatus
  status_eq : status = C.terminalize q
  boundary : RepairBoundaryStatus
  hasCertificate : Bool

abbrev PrimitiveTerminalPacket
    {Q : Type u} (C : ObstructionClassifier Q) (q : Q) :=
  TerminalPacket C q

def packetFor
    (C : ObstructionClassifier Q) (q : Q)
    (boundary : RepairBoundaryStatus := RepairBoundaryStatus.noRule)
    (hasCertificate : Bool := false) :
    TerminalPacket C q where
  status := C.terminalize q
  status_eq := rfl
  boundary := boundary
  hasCertificate := hasCertificate

def PacketTerminal
    {C : ObstructionClassifier Q} {q : Q}
    (_packet : TerminalPacket C q) : Prop :=
  True

def ReportedRepaired
    {C : ObstructionClassifier Q} {q : Q}
    (packet : TerminalPacket C q) : Prop :=
  packet.boundary = RepairBoundaryStatus.repaired ∧
    packet.hasCertificate = true

def PacketBlocked
    {C : ObstructionClassifier Q} {q : Q}
    (packet : TerminalPacket C q) : Prop :=
  packet.boundary ≠ RepairBoundaryStatus.repaired

def PacketReady
    {C : ObstructionClassifier Q} {q : Q}
    (packet : TerminalPacket C q) : Prop :=
  ReportedRepaired packet ∨ PacketBlocked packet

theorem packet_status_matches_terminalize
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    packet.status = C.terminalize q :=
  packet.status_eq

theorem packet_exact_iff
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    packet.status = ObstructionStatus.exactRepair ↔ C.IsExactRepair q := by
  rw [packet.status_eq]
  exact ObstructionClassifier.terminalize_exactRepair_iff C q

theorem packet_stabilized_iff
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    packet.status = ObstructionStatus.stabilizedSurvivor ↔
      C.IsStabilizedSurvivor q := by
  rw [packet.status_eq]
  exact ObstructionClassifier.terminalize_stabilizedSurvivor_iff C q

theorem packet_open_iff
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    packet.status = ObstructionStatus.openObstruction ↔
      C.IsOpenObstruction q := by
  rw [packet.status_eq]
  exact ObstructionClassifier.terminalize_openObstruction_iff C q

theorem packet_classifier_total
    (C : ObstructionClassifier Q) (q : Q)
    (_packet : TerminalPacket C q) :
    C.IsExactRepair q ∨ C.IsStabilizedSurvivor q ∨ C.IsOpenObstruction q :=
  ObstructionClassifier.classifier_total C q

theorem packet_repaired_if_boundary_repaired_and_certificate
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q)
    (hBoundary : packet.boundary = RepairBoundaryStatus.repaired)
    (hCertificate : packet.hasCertificate = true) :
    ReportedRepaired packet :=
  ⟨hBoundary, hCertificate⟩

theorem packet_exact_without_certificate_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q)
    (_hExact : C.IsExactRepair q)
    (hCertificate : packet.hasCertificate = false) :
    ¬ ReportedRepaired packet := by
  intro hRepaired
  unfold ReportedRepaired at hRepaired
  rw [hCertificate] at hRepaired
  cases hRepaired.2

theorem packet_noRule_terminal_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q)
    (_hTerminal : PacketTerminal packet)
    (hBoundary : packet.boundary = RepairBoundaryStatus.noRule) :
    ¬ ReportedRepaired packet := by
  intro hRepaired
  exact PrimitiveRepairBoundary.noRule_not_repaired
    (hBoundary.symm.trans hRepaired.1)

theorem packet_budgetUnknown_terminal_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q)
    (_hTerminal : PacketTerminal packet)
    (hBoundary : packet.boundary = RepairBoundaryStatus.budgetUnknown) :
    ¬ ReportedRepaired packet := by
  intro hRepaired
  exact PrimitiveRepairBoundary.budgetUnknown_not_repaired
    (hBoundary.symm.trans hRepaired.1)

theorem packet_refused_terminal_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q)
    (_hTerminal : PacketTerminal packet)
    (hBoundary : packet.boundary = RepairBoundaryStatus.refused) :
    ¬ ReportedRepaired packet := by
  intro hRepaired
  exact PrimitiveRepairBoundary.refused_not_repaired
    (hBoundary.symm.trans hRepaired.1)

theorem packet_blocked_iff_boundary_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    PacketBlocked packet ↔
      packet.boundary ≠ RepairBoundaryStatus.repaired :=
  Iff.rfl

theorem packet_ready_iff_blocked_or_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    PacketReady packet ↔ PacketBlocked packet ∨ ReportedRepaired packet :=
  Or.comm

theorem packet_not_ready_iff_repaired_boundary_without_certificate
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    ¬ PacketReady packet ↔
      packet.boundary = RepairBoundaryStatus.repaired ∧
      packet.hasCertificate = false := by
  cases b : packet.boundary <;> cases flag : packet.hasCertificate <;>
    simp [PacketReady, PacketBlocked, ReportedRepaired, b, flag]

theorem packet_repaired_not_blocked
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    ReportedRepaired packet → ¬ PacketBlocked packet := by
  intro hRepaired hBlocked
  exact hBlocked hRepaired.1

theorem packet_blocked_not_repaired
    (C : ObstructionClassifier Q) (q : Q)
    (packet : TerminalPacket C q) :
    PacketBlocked packet → ¬ ReportedRepaired packet := by
  intro hBlocked hRepaired
  exact hBlocked hRepaired.1

end PrimitiveTerminalPacket
end ObstructionCore
