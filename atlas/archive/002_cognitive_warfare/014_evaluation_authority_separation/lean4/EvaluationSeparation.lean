/-!
# EvaluationSeparation (Paper 014, 2026-11-15)

Finite separation of a reported evaluation, an independently evaluated finding,
and an authorization to act. Salience and confidence are stored beside the packet
and are not parameters of either gate. The qualia example is a report that an
exchange felt hostile, with no governing standard and no admissible evidence.

Implements the shape of owed obligation SRC-e2197507111a929d without editing the
DAG node. Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace EvaluationSeparation

structure Packet where
  hasReporter : Bool
  hasContent : Bool
  hasStandard : Bool
  evidenceAdmissible : Bool
  hasIssuer : Bool
  hasMandate : Bool
  inScope : Bool
  deriving DecidableEq, Repr

structure SituatedPacket where
  packet : Packet
  salience : Nat
  confidence : Nat
  deriving DecidableEq, Repr

def reported (p : Packet) : Bool :=
  p.hasReporter && p.hasContent

def finding (p : Packet) : Bool :=
  reported p && p.hasStandard && p.evidenceAdmissible

def authorized (p : Packet) : Bool :=
  finding p && p.hasIssuer && p.hasMandate && p.inScope

def hostileReport : Packet := ⟨true, true, false, false, false, false, false⟩

def checkedFinding : Packet := ⟨true, true, true, true, false, false, false⟩

def outOfScope : Packet := ⟨true, true, true, true, true, true, false⟩

def mandated : Packet := ⟨true, true, true, true, true, true, true⟩

def inadmissible : Packet := ⟨true, true, true, false, true, true, true⟩

def loudHostile : SituatedPacket := ⟨hostileReport, 9, 9⟩

def loudFinding : SituatedPacket := ⟨checkedFinding, 9, 9⟩

theorem reported_does_not_entail_finding :
    reported hostileReport = true ∧ finding hostileReport = false := by
  decide

theorem finding_does_not_entail_authorization :
    finding checkedFinding = true ∧ authorized checkedFinding = false := by
  decide

theorem full_mandate_authorizes :
    authorized mandated = true := by
  decide

theorem no_standard_no_finding (p : Packet) (h : p.hasStandard = false) :
    finding p = false := by
  simp [finding, reported, h]

theorem inadmissible_evidence_no_finding (p : Packet) (h : p.evidenceAdmissible = false) :
    finding p = false := by
  simp [finding, h]

theorem no_mandate_no_authorization (p : Packet) (h : p.hasMandate = false) :
    authorized p = false := by
  simp [authorized, h]

theorem out_of_scope_no_authorization :
    finding outOfScope = true ∧ authorized outOfScope = false := by
  decide

theorem felt_hostile_is_not_a_misconduct_finding :
    reported hostileReport = true ∧
    finding hostileReport = false ∧
    authorized hostileReport = false := by
  decide

theorem high_salience_does_not_create_finding :
    loudHostile.salience = 9 ∧ finding loudHostile.packet = false := by
  decide

theorem high_confidence_does_not_create_authorization :
    loudFinding.confidence = 9 ∧
    finding loudFinding.packet = true ∧
    authorized loudFinding.packet = false := by
  decide

theorem salience_is_not_a_finding_parameter
    (a b : SituatedPacket) (h : a.packet = b.packet) :
    finding a.packet = finding b.packet := by
  rw [h]

theorem confidence_is_not_an_authorization_parameter
    (a b : SituatedPacket) (h : a.packet = b.packet) :
    authorized a.packet = authorized b.packet := by
  rw [h]

#print axioms reported_does_not_entail_finding
#print axioms finding_does_not_entail_authorization
#print axioms full_mandate_authorizes
#print axioms no_standard_no_finding
#print axioms inadmissible_evidence_no_finding
#print axioms no_mandate_no_authorization
#print axioms out_of_scope_no_authorization
#print axioms felt_hostile_is_not_a_misconduct_finding
#print axioms high_salience_does_not_create_finding
#print axioms high_confidence_does_not_create_authorization
#print axioms salience_is_not_a_finding_parameter
#print axioms confidence_is_not_an_authorization_parameter

end EvaluationSeparation
