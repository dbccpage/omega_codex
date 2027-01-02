import Paper022.RunCertificateAudit
import Paper022.NumericGateProvenanceCertificate

namespace Paper022.ProductionRunManifest

inductive ManifestDecision
| Present
| Missing
deriving DecidableEq

-- Boolean preflight for the external files/hashes a production run must carry.
-- The separate ProductionRunManifest below turns each true bit into a concrete
-- nonempty-string witness.
structure ProductionManifestChecklist where
  run_id : Bool
  registry_hash : Bool
  category_law_hash : Bool
  cost_trace_hash : Bool
  numeric_gate_hash : Bool
  exact_realization_hash : Bool
  discovery_packet_hash : Bool
  replay_bundle_hash : Bool
  terminal_authority_hash : Bool

def manifestComplete (checklist : ProductionManifestChecklist) : Bool :=
  checklist.run_id &&
    checklist.registry_hash &&
    checklist.category_law_hash &&
    checklist.cost_trace_hash &&
    checklist.numeric_gate_hash &&
    checklist.exact_realization_hash &&
    checklist.discovery_packet_hash &&
    checklist.replay_bundle_hash &&
    checklist.terminal_authority_hash

def manifestDecision (checklist : ProductionManifestChecklist) :
    ManifestDecision :=
  if manifestComplete checklist then
    ManifestDecision.Present
  else
    ManifestDecision.Missing

theorem manifest_present_requires_all
    (checklist : ProductionManifestChecklist)
    (h : manifestDecision checklist = ManifestDecision.Present) :
    And (checklist.run_id = true)
      (And (checklist.registry_hash = true)
      (And (checklist.category_law_hash = true)
      (And (checklist.cost_trace_hash = true)
      (And (checklist.numeric_gate_hash = true)
      (And (checklist.exact_realization_hash = true)
      (And (checklist.discovery_packet_hash = true)
      (And (checklist.replay_bundle_hash = true)
        (checklist.terminal_authority_hash = true)))))))) := by
  cases checklist with
  | mk run registry laws cost numeric exact packet replay authority =>
      cases run <;>
        cases registry <;>
        cases laws <;>
        cases cost <;>
        cases numeric <;>
        cases exact <;>
        cases packet <;>
        cases replay <;>
        cases authority <;>
        simp [manifestDecision, manifestComplete] at h
      all_goals simp

theorem complete_manifest_present
    (checklist : ProductionManifestChecklist)
    (hRun : checklist.run_id = true)
    (hRegistry : checklist.registry_hash = true)
    (hLaws : checklist.category_law_hash = true)
    (hCost : checklist.cost_trace_hash = true)
    (hNumeric : checklist.numeric_gate_hash = true)
    (hExact : checklist.exact_realization_hash = true)
    (hPacket : checklist.discovery_packet_hash = true)
    (hReplay : checklist.replay_bundle_hash = true)
    (hAuthority : checklist.terminal_authority_hash = true) :
    manifestDecision checklist = ManifestDecision.Present := by
  cases checklist
  simp at hRun hRegistry hLaws hCost hNumeric hExact hPacket hReplay hAuthority
  simp [manifestDecision, manifestComplete, hRun, hRegistry, hLaws, hCost,
    hNumeric, hExact, hPacket, hReplay, hAuthority]

theorem missing_run_id_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.run_id = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_registry_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.registry_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_category_law_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.category_law_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_cost_trace_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.cost_trace_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_numeric_gate_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.numeric_gate_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_exact_realization_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.exact_realization_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_discovery_packet_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.discovery_packet_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_replay_bundle_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.replay_bundle_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

theorem missing_terminal_authority_hash_blocks
    (checklist : ProductionManifestChecklist)
    (h : checklist.terminal_authority_hash = false) :
    manifestDecision checklist = ManifestDecision.Missing := by
  cases checklist
  simp at h
  simp [manifestDecision, manifestComplete, h]

-- Production-facing manifest: a real runner must supply nonempty labels/hashes
-- for every component the finite run certificate consumes.
structure RunManifest where
  run_id : String
  registry_hash : String
  category_law_hash : String
  cost_trace_hash : String
  numeric_gate_hash : String
  exact_realization_hash : String
  discovery_packet_hash : String
  replay_bundle_hash : String
  terminal_authority_hash : String
  run_id_present : Not (run_id = "")
  registry_hash_present : Not (registry_hash = "")
  category_law_hash_present : Not (category_law_hash = "")
  cost_trace_hash_present : Not (cost_trace_hash = "")
  numeric_gate_hash_present : Not (numeric_gate_hash = "")
  exact_realization_hash_present : Not (exact_realization_hash = "")
  discovery_packet_hash_present : Not (discovery_packet_hash = "")
  replay_bundle_hash_present : Not (replay_bundle_hash = "")
  terminal_authority_hash_present : Not (terminal_authority_hash = "")

theorem manifest_has_run_id (manifest : RunManifest) :
    Not (manifest.run_id = "") :=
  manifest.run_id_present

theorem manifest_has_registry_hash (manifest : RunManifest) :
    Not (manifest.registry_hash = "") :=
  manifest.registry_hash_present

theorem manifest_has_category_law_hash (manifest : RunManifest) :
    Not (manifest.category_law_hash = "") :=
  manifest.category_law_hash_present

theorem manifest_has_cost_trace_hash (manifest : RunManifest) :
    Not (manifest.cost_trace_hash = "") :=
  manifest.cost_trace_hash_present

theorem manifest_has_numeric_gate_hash (manifest : RunManifest) :
    Not (manifest.numeric_gate_hash = "") :=
  manifest.numeric_gate_hash_present

theorem manifest_has_exact_realization_hash
    (manifest : RunManifest) :
    Not (manifest.exact_realization_hash = "") :=
  manifest.exact_realization_hash_present

theorem manifest_has_discovery_packet_hash
    (manifest : RunManifest) :
    Not (manifest.discovery_packet_hash = "") :=
  manifest.discovery_packet_hash_present

theorem manifest_has_replay_bundle_hash
    (manifest : RunManifest) :
    Not (manifest.replay_bundle_hash = "") :=
  manifest.replay_bundle_hash_present

theorem manifest_has_terminal_authority_hash
    (manifest : RunManifest) :
    Not (manifest.terminal_authority_hash = "") :=
  manifest.terminal_authority_hash_present

def checklistOfManifest (_manifest : RunManifest) :
    ProductionManifestChecklist :=
  { run_id := true
    registry_hash := true
    category_law_hash := true
    cost_trace_hash := true
    numeric_gate_hash := true
    exact_realization_hash := true
    discovery_packet_hash := true
    replay_bundle_hash := true
    terminal_authority_hash := true }

theorem manifest_checklist_present
    (manifest : RunManifest) :
    manifestDecision (checklistOfManifest manifest) =
      ManifestDecision.Present := by
  rfl

def runAuditChecklistOfManifest
    (_manifest : RunManifest) :
    RunCertificateAudit.RunAuditChecklist :=
  { registry_certificate := true
    category_laws := true
    cost_trace := true
    numeric_gate_certificate := true
    exact_realization := true
    discovery_packet := true }

theorem manifest_yields_run_audit_pass
    (manifest : RunManifest) :
    RunCertificateAudit.auditDecision
        (runAuditChecklistOfManifest manifest) =
      RunCertificateAudit.AuditDecision.Pass := by
  rfl

-- A production-certified run couples the finite run certificate with the
-- external manifest and the production-facing numeric provenance certificate.
structure ProductionCertifiedRun where
  bundle : EndToEndRunCertificate.FiniteRunCertificateBundle
  manifest : RunManifest
  numeric_provenance :
    NumericGateProvenanceCertificate.NumericGateProvenanceCertificate
  numeric_provenance_verified :
    NumericGateCertificates.certificateVerified
      (NumericGateProvenanceCertificate.toNumericGateCertificate
        numeric_provenance) =
      true
  numeric_gate_kind_matches :
    numeric_provenance.gate_kind = bundle.gate_kind

theorem production_run_manifest_present
    (run : ProductionCertifiedRun) :
    manifestDecision (checklistOfManifest run.manifest) =
      ManifestDecision.Present := by
  exact manifest_checklist_present run.manifest

theorem production_run_audit_passes
    (run : ProductionCertifiedRun) :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle run.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact RunCertificateAudit.bundle_audit_passes run.bundle

theorem production_run_numeric_provenance_verified
    (run : ProductionCertifiedRun) :
    NumericGateCertificates.certificateVerified
      (NumericGateProvenanceCertificate.toNumericGateCertificate
        run.numeric_provenance) =
      true :=
  run.numeric_provenance_verified

theorem production_run_numeric_gate_kind_matches
    (run : ProductionCertifiedRun) :
    run.numeric_provenance.gate_kind = run.bundle.gate_kind :=
  run.numeric_gate_kind_matches

theorem production_run_has_replay_bundle_hash
    (run : ProductionCertifiedRun) :
    Not (run.manifest.replay_bundle_hash = "") :=
  manifest_has_replay_bundle_hash run.manifest

theorem production_run_has_terminal_authority_hash
    (run : ProductionCertifiedRun) :
    Not (run.manifest.terminal_authority_hash = "") :=
  manifest_has_terminal_authority_hash run.manifest

theorem production_run_packet_promotes
    (run : ProductionCertifiedRun) :
    DiscoveryCertificatePacket.packetDecision run.bundle.packet =
      TerminalizedPromotion.PromotionDecision.Promote :=
  EndToEndRunCertificate.bundle_packet_promotes run.bundle

def demoProductionManifest : RunManifest :=
  { run_id := "run:two-object-mdl-demo"
    registry_hash := "registry:two-object-demo"
    category_law_hash := "category-laws:two-object-demo"
    cost_trace_hash := "cost-trace:three-operation-demo"
    numeric_gate_hash := "numeric-gate:mdl-demo"
    exact_realization_hash := "exact-realization:two-coord-id"
    discovery_packet_hash := "packet:numeric-mdl-demo"
    replay_bundle_hash := "replay-bundle:two-object-mdl-demo"
    terminal_authority_hash := "authority:two-object-mdl-demo"
    run_id_present := by decide
    registry_hash_present := by decide
    category_law_hash_present := by decide
    cost_trace_hash_present := by decide
    numeric_gate_hash_present := by decide
    exact_realization_hash_present := by decide
    discovery_packet_hash_present := by decide
    replay_bundle_hash_present := by decide
    terminal_authority_hash_present := by decide }

theorem demo_manifest_checklist_present :
    manifestDecision (checklistOfManifest demoProductionManifest) =
      ManifestDecision.Present := by
  exact manifest_checklist_present demoProductionManifest

def demoProductionCertifiedRun : ProductionCertifiedRun :=
  { bundle := EndToEndRunCertificate.twoObjectMdlRunCertificate
    manifest := demoProductionManifest
    numeric_provenance :=
      NumericGateProvenanceCertificate.demoMdlProvenanceCertificate
    numeric_provenance_verified :=
      NumericGateProvenanceCertificate.demo_mdl_provenance_verifies_numeric_gate
    numeric_gate_kind_matches := rfl }

theorem demo_production_run_audit_passes :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle
          demoProductionCertifiedRun.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact production_run_audit_passes demoProductionCertifiedRun

theorem demo_production_run_packet_promotes :
    DiscoveryCertificatePacket.packetDecision
        demoProductionCertifiedRun.bundle.packet =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact production_run_packet_promotes demoProductionCertifiedRun

theorem demo_production_run_has_replay_bundle_hash :
    Not (demoProductionCertifiedRun.manifest.replay_bundle_hash = "") := by
  exact production_run_has_replay_bundle_hash demoProductionCertifiedRun

theorem demo_production_run_has_terminal_authority_hash :
    Not
      (demoProductionCertifiedRun.manifest.terminal_authority_hash =
        "") := by
  exact production_run_has_terminal_authority_hash
    demoProductionCertifiedRun

def missingReplayBundleChecklist : ProductionManifestChecklist :=
  { run_id := true
    registry_hash := true
    category_law_hash := true
    cost_trace_hash := true
    numeric_gate_hash := true
    exact_realization_hash := true
    discovery_packet_hash := true
    replay_bundle_hash := false
    terminal_authority_hash := true }

theorem missing_replay_bundle_manifest_blocks :
    manifestDecision missingReplayBundleChecklist =
      ManifestDecision.Missing := by
  exact missing_replay_bundle_hash_blocks missingReplayBundleChecklist rfl

def missingTerminalAuthorityChecklist : ProductionManifestChecklist :=
  { run_id := true
    registry_hash := true
    category_law_hash := true
    cost_trace_hash := true
    numeric_gate_hash := true
    exact_realization_hash := true
    discovery_packet_hash := true
    replay_bundle_hash := true
    terminal_authority_hash := false }

theorem missing_terminal_authority_manifest_blocks :
    manifestDecision missingTerminalAuthorityChecklist =
      ManifestDecision.Missing := by
  exact missing_terminal_authority_hash_blocks
    missingTerminalAuthorityChecklist rfl

end Paper022.ProductionRunManifest
