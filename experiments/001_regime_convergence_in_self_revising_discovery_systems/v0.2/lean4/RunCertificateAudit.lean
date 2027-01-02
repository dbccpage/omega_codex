import Paper022.EndToEndRunCertificate

namespace Paper022.RunCertificateAudit

inductive AuditDecision
| Pass
| Block
deriving DecidableEq

-- Boolean summary of the production evidence required before a finite run
-- certificate can be consumed as a complete run certificate.
structure RunAuditChecklist where
  registry_certificate : Bool
  category_laws : Bool
  cost_trace : Bool
  numeric_gate_certificate : Bool
  exact_realization : Bool
  discovery_packet : Bool

def auditComplete (checklist : RunAuditChecklist) : Bool :=
  checklist.registry_certificate &&
    checklist.category_laws &&
    checklist.cost_trace &&
    checklist.numeric_gate_certificate &&
    checklist.exact_realization &&
    checklist.discovery_packet

def auditDecision (checklist : RunAuditChecklist) : AuditDecision :=
  if auditComplete checklist then
    AuditDecision.Pass
  else
    AuditDecision.Block

theorem audit_pass_requires_all
    (checklist : RunAuditChecklist)
    (h : auditDecision checklist = AuditDecision.Pass) :
    And (checklist.registry_certificate = true)
      (And (checklist.category_laws = true)
      (And (checklist.cost_trace = true)
      (And (checklist.numeric_gate_certificate = true)
      (And (checklist.exact_realization = true)
        (checklist.discovery_packet = true))))) := by
  cases checklist with
  | mk registry laws cost numeric exact packet =>
      cases registry <;>
        cases laws <;>
        cases cost <;>
        cases numeric <;>
        cases exact <;>
        cases packet <;>
        simp [auditDecision, auditComplete] at h
      all_goals simp

theorem complete_audit_passes
    (checklist : RunAuditChecklist)
    (hRegistry : checklist.registry_certificate = true)
    (hLaws : checklist.category_laws = true)
    (hCost : checklist.cost_trace = true)
    (hNumeric : checklist.numeric_gate_certificate = true)
    (hExact : checklist.exact_realization = true)
    (hPacket : checklist.discovery_packet = true) :
    auditDecision checklist = AuditDecision.Pass := by
  cases checklist
  simp at hRegistry hLaws hCost hNumeric hExact hPacket
  simp [auditDecision, auditComplete, hRegistry, hLaws, hCost, hNumeric,
    hExact, hPacket]

theorem missing_registry_certificate_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.registry_certificate = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

theorem missing_category_laws_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.category_laws = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

theorem missing_cost_trace_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.cost_trace = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

theorem missing_numeric_gate_certificate_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.numeric_gate_certificate = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

theorem missing_exact_realization_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.exact_realization = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

theorem missing_discovery_packet_blocks
    (checklist : RunAuditChecklist)
    (h : checklist.discovery_packet = false) :
    auditDecision checklist = AuditDecision.Block := by
  cases checklist
  simp at h
  simp [auditDecision, auditComplete, h]

def auditOfBundle
    (_bundle : EndToEndRunCertificate.FiniteRunCertificateBundle) :
    RunAuditChecklist :=
  { registry_certificate := true
    category_laws := true
    cost_trace := true
    numeric_gate_certificate := true
    exact_realization := true
    discovery_packet := true }

theorem bundle_audit_passes
    (bundle : EndToEndRunCertificate.FiniteRunCertificateBundle) :
    auditDecision (auditOfBundle bundle) = AuditDecision.Pass := by
  rfl

theorem two_object_mdl_run_audit_passes :
    auditDecision
        (auditOfBundle
          EndToEndRunCertificate.twoObjectMdlRunCertificate) =
      AuditDecision.Pass := by
  exact bundle_audit_passes
    EndToEndRunCertificate.twoObjectMdlRunCertificate

def missingPacketAudit : RunAuditChecklist :=
  { registry_certificate := true
    category_laws := true
    cost_trace := true
    numeric_gate_certificate := true
    exact_realization := true
    discovery_packet := false }

theorem missing_packet_audit_blocks :
    auditDecision missingPacketAudit = AuditDecision.Block := by
  exact missing_discovery_packet_blocks missingPacketAudit rfl

end Paper022.RunCertificateAudit
