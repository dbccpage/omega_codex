import Paper022.ProductionRunManifest
import Paper022.AuthorityBoundRunCertificate

namespace Paper022.ProductionAuthorityRunCertificate

-- A production-authority run is the final local bundle boundary: the same
-- finite run is both production-certified and bound to replayed terminal
-- authority before its promotion decision is consumed.
structure ProductionAuthorityRun where
  production : ProductionRunManifest.ProductionCertifiedRun
  authority_run : AuthorityBoundRunCertificate.AuthorityBoundRun
  same_bundle : authority_run.bundle = production.bundle
  authority_hash_matches :
    production.manifest.terminal_authority_hash =
      authority_run.authority.authority_hash

theorem production_authority_run_manifest_present
    (run : ProductionAuthorityRun) :
    ProductionRunManifest.manifestDecision
        (ProductionRunManifest.checklistOfManifest
          run.production.manifest) =
      ProductionRunManifest.ManifestDecision.Present := by
  exact ProductionRunManifest.production_run_manifest_present run.production

theorem production_authority_run_audit_passes
    (run : ProductionAuthorityRun) :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle run.production.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact ProductionRunManifest.production_run_audit_passes run.production

theorem production_authority_run_numeric_provenance_verified
    (run : ProductionAuthorityRun) :
    NumericGateCertificates.certificateVerified
      (NumericGateProvenanceCertificate.toNumericGateCertificate
        run.production.numeric_provenance) =
      true := by
  exact ProductionRunManifest.production_run_numeric_provenance_verified
    run.production

theorem production_authority_run_numeric_gate_kind_matches
    (run : ProductionAuthorityRun) :
    run.production.numeric_provenance.gate_kind =
      run.production.bundle.gate_kind := by
  exact ProductionRunManifest.production_run_numeric_gate_kind_matches
    run.production

theorem production_authority_run_has_replay_bundle_hash
    (run : ProductionAuthorityRun) :
    Not (run.production.manifest.replay_bundle_hash = "") := by
  exact ProductionRunManifest.production_run_has_replay_bundle_hash
    run.production

theorem production_authority_run_has_manifest_authority_hash
    (run : ProductionAuthorityRun) :
    Not (run.production.manifest.terminal_authority_hash = "") := by
  exact ProductionRunManifest.production_run_has_terminal_authority_hash
    run.production

theorem production_authority_run_has_authority_hash
    (run : ProductionAuthorityRun) :
    Not (run.authority_run.authority.authority_hash = "") := by
  exact TerminalAuthorityFirewall.certificate_has_authority_hash
    run.authority_run.authority

theorem production_authority_run_authority_hash_matches
    (run : ProductionAuthorityRun) :
    run.production.manifest.terminal_authority_hash =
      run.authority_run.authority.authority_hash :=
  run.authority_hash_matches

theorem production_authority_run_has_replayed_authority
    (run : ProductionAuthorityRun) :
    run.authority_run.authority.replay_checked = true := by
  exact AuthorityBoundRunCertificate.authority_bound_run_has_replayed_authority
    run.authority_run

theorem production_authority_run_authority_status_matches
    (run : ProductionAuthorityRun) :
    run.production.bundle.packet.terminal_status =
      some run.authority_run.authority.status := by
  simpa [run.same_bundle] using
    AuthorityBoundRunCertificate.authority_bound_run_status_matches
      run.authority_run

theorem production_authority_run_raw_packet_promotes
    (run : ProductionAuthorityRun) :
    DiscoveryCertificatePacket.packetDecision run.production.bundle.packet =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ProductionRunManifest.production_run_packet_promotes run.production

theorem production_authority_run_authority_promotes
    (run : ProductionAuthorityRun) :
    TerminalAuthorityFirewall.authorityBoundDecision
        run.production.bundle.packet
        (some run.authority_run.authority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  simpa [run.same_bundle] using
    AuthorityBoundRunCertificate.authority_bound_run_packet_promotes
      run.authority_run

theorem production_authority_run_requires_authorized_status
    (run : ProductionAuthorityRun) :
    Exists fun cert =>
      And (some run.authority_run.authority = some cert)
      (And (cert.replay_checked = true)
      (And (run.production.bundle.packet.terminal_status = some cert.status)
      (And
        (DomainTerminalizerPolicies.terminalizeDomain
          cert.domain cert.evidence = cert.status)
        (TerminalizedPromotion.isCertifying cert.status = true)))) := by
  have hAuth :=
    AuthorityBoundRunCertificate.authority_bound_run_requires_authorized_status
      run.authority_run
  cases hAuth with
  | intro cert hRest =>
      cases hRest with
      | intro hSome hRest =>
          cases hRest with
          | intro hReplay hRest =>
              cases hRest with
              | intro hStatus hRest =>
                  cases hRest with
                  | intro hRouted hCertifying =>
                      exact Exists.intro cert
                        (And.intro hSome
                        (And.intro hReplay
                        (And.intro
                          (by simpa [run.same_bundle] using hStatus)
                        (And.intro hRouted hCertifying))))

theorem production_authority_run_without_authority_blocks
    (run : ProductionAuthorityRun) :
    TerminalAuthorityFirewall.authorityBoundDecision
        run.production.bundle.packet
        none =
      TerminalizedPromotion.PromotionDecision.Block := by
  simpa [run.same_bundle] using
    AuthorityBoundRunCertificate.authority_bound_run_without_authority_blocks
      run.authority_run

def demoProductionAuthorityRun : ProductionAuthorityRun :=
  { production := ProductionRunManifest.demoProductionCertifiedRun
    authority_run :=
      AuthorityBoundRunCertificate.twoObjectMdlAuthorityBoundRun
    same_bundle := rfl
    authority_hash_matches := rfl }

theorem demo_production_authority_run_manifest_present :
    ProductionRunManifest.manifestDecision
        (ProductionRunManifest.checklistOfManifest
          demoProductionAuthorityRun.production.manifest) =
      ProductionRunManifest.ManifestDecision.Present := by
  exact production_authority_run_manifest_present demoProductionAuthorityRun

theorem demo_production_authority_run_audit_passes :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle
          demoProductionAuthorityRun.production.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact production_authority_run_audit_passes demoProductionAuthorityRun

theorem demo_production_authority_run_numeric_provenance_verified :
    NumericGateCertificates.certificateVerified
      (NumericGateProvenanceCertificate.toNumericGateCertificate
        demoProductionAuthorityRun.production.numeric_provenance) =
      true := by
  exact production_authority_run_numeric_provenance_verified
    demoProductionAuthorityRun

theorem demo_production_authority_run_authority_promotes :
    TerminalAuthorityFirewall.authorityBoundDecision
        demoProductionAuthorityRun.production.bundle.packet
        (some demoProductionAuthorityRun.authority_run.authority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact production_authority_run_authority_promotes
    demoProductionAuthorityRun

theorem demo_production_authority_run_without_authority_blocks :
    TerminalAuthorityFirewall.authorityBoundDecision
        demoProductionAuthorityRun.production.bundle.packet
        none =
      TerminalizedPromotion.PromotionDecision.Block := by
  exact production_authority_run_without_authority_blocks
    demoProductionAuthorityRun

theorem demo_production_authority_run_has_replay_bundle_hash :
    Not
      (demoProductionAuthorityRun.production.manifest.replay_bundle_hash =
        "") := by
  exact production_authority_run_has_replay_bundle_hash
    demoProductionAuthorityRun

theorem demo_production_authority_run_authority_hash_matches :
    demoProductionAuthorityRun.production.manifest.terminal_authority_hash =
      demoProductionAuthorityRun.authority_run.authority.authority_hash := by
  exact production_authority_run_authority_hash_matches
    demoProductionAuthorityRun

end Paper022.ProductionAuthorityRunCertificate
