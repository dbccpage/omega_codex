import Paper022.EndToEndRunCertificate
import Paper022.TerminalAuthorityFirewall
import Paper022.RunCertificateAudit
import Paper022.ConcreteTerminalizerPolicyExamples

namespace Paper022.AuthorityBoundRunCertificate

-- A run is authority-bound when the packet terminal status is backed by a
-- replayed terminal authority certificate and the firewall decision promotes.
structure AuthorityBoundRun where
  bundle : EndToEndRunCertificate.FiniteRunCertificateBundle
  authority : TerminalAuthorityFirewall.TerminalAuthorityCertificate
  authority_replayed : authority.replay_checked = true
  authority_status_matches :
    bundle.packet.terminal_status = some authority.status
  authority_packet_promotes :
    TerminalAuthorityFirewall.authorityBoundDecision
        bundle.packet
        (some authority) =
      TerminalizedPromotion.PromotionDecision.Promote

theorem authority_bound_run_packet_promotes
    (run : AuthorityBoundRun) :
    TerminalAuthorityFirewall.authorityBoundDecision
        run.bundle.packet
        (some run.authority) =
      TerminalizedPromotion.PromotionDecision.Promote :=
  run.authority_packet_promotes

theorem authority_bound_run_has_replayed_authority
    (run : AuthorityBoundRun) :
    run.authority.replay_checked = true :=
  run.authority_replayed

theorem authority_bound_run_status_matches
    (run : AuthorityBoundRun) :
    run.bundle.packet.terminal_status = some run.authority.status :=
  run.authority_status_matches

theorem authority_bound_run_requires_authorized_status
    (run : AuthorityBoundRun) :
    Exists fun cert =>
      And (some run.authority = some cert)
      (And (cert.replay_checked = true)
      (And (run.bundle.packet.terminal_status = some cert.status)
      (And
        (DomainTerminalizerPolicies.terminalizeDomain
          cert.domain cert.evidence = cert.status)
        (TerminalizedPromotion.isCertifying cert.status = true)))) := by
  exact TerminalAuthorityFirewall.authority_bound_promote_requires_authorized_status
    run.bundle.packet
    (some run.authority)
    run.authority_packet_promotes

theorem authority_bound_run_raw_packet_promotes
    (run : AuthorityBoundRun) :
    DiscoveryCertificatePacket.packetDecision run.bundle.packet =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact EndToEndRunCertificate.bundle_packet_promotes run.bundle

theorem authority_bound_run_audit_passes
    (run : AuthorityBoundRun) :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle run.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact RunCertificateAudit.bundle_audit_passes run.bundle

theorem authority_bound_run_without_authority_blocks
    (run : AuthorityBoundRun) :
    TerminalAuthorityFirewall.authorityBoundDecision
        run.bundle.packet
        none =
      TerminalizedPromotion.PromotionDecision.Block := by
  exact TerminalAuthorityFirewall.missing_authority_blocks run.bundle.packet

def twoObjectMdlAuthority :
    TerminalAuthorityFirewall.TerminalAuthorityCertificate :=
  { authority_hash := "authority:two-object-mdl-demo"
    domain := DomainTerminalizerPolicies.ArtifactDomain.Numerical
    evidence :=
      NumericGateCertificates.toDomainEvidence
        (ConcreteTerminalizerPolicyExamples.verifiedNumericCertificate
          NumericGateCertificates.NumericGateKind.MDL)
    status := TerminalizedPromotion.TerminalStatus.ExactRepair
    replay_checked := true
    authority_hash_present := by decide
    routed_status :=
      ConcreteTerminalizerPolicyExamples.verified_numeric_certificate_exact_repair
        NumericGateCertificates.NumericGateKind.MDL }

theorem two_object_mdl_authority_status_matches :
    EndToEndRunCertificate.twoObjectMdlRunCertificate.packet.terminal_status =
      some twoObjectMdlAuthority.status := by
  simp [EndToEndRunCertificate.twoObjectMdlRunCertificate,
    ConcreteDiscoveryPacketExample.numericDiscoveryPacket,
    ConcreteDiscoveryPacketExample.numericTerminalStatus,
    twoObjectMdlAuthority]
  exact ConcreteTerminalizerPolicyExamples.verified_numeric_certificate_exact_repair
    NumericGateCertificates.NumericGateKind.MDL

theorem two_object_mdl_authority_packet_promotes :
    TerminalAuthorityFirewall.authorityBoundDecision
        EndToEndRunCertificate.twoObjectMdlRunCertificate.packet
        (some twoObjectMdlAuthority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact TerminalAuthorityFirewall.authorized_packet_promotes
    EndToEndRunCertificate.twoObjectMdlRunCertificate.packet
    twoObjectMdlAuthority
    (DiscoveryCertificatePacket.packet_promotion_requires_ready_realization
      EndToEndRunCertificate.twoObjectMdlRunCertificate.packet
      EndToEndRunCertificate.twoObjectMdlRunCertificate.packet_promotes)
    (DiscoveryCertificatePacket.packet_promotion_requires_replay
      EndToEndRunCertificate.twoObjectMdlRunCertificate.packet
      EndToEndRunCertificate.twoObjectMdlRunCertificate.packet_promotes)
    two_object_mdl_authority_status_matches
    rfl
    rfl
    rfl

def twoObjectMdlAuthorityBoundRun :
    AuthorityBoundRun :=
  { bundle := EndToEndRunCertificate.twoObjectMdlRunCertificate
    authority := twoObjectMdlAuthority
    authority_replayed := rfl
    authority_status_matches := two_object_mdl_authority_status_matches
    authority_packet_promotes := two_object_mdl_authority_packet_promotes }

theorem two_object_mdl_authority_bound_run_promotes :
    TerminalAuthorityFirewall.authorityBoundDecision
        twoObjectMdlAuthorityBoundRun.bundle.packet
        (some twoObjectMdlAuthorityBoundRun.authority) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact authority_bound_run_packet_promotes twoObjectMdlAuthorityBoundRun

theorem two_object_mdl_authority_bound_run_audit_passes :
    RunCertificateAudit.auditDecision
        (RunCertificateAudit.auditOfBundle
          twoObjectMdlAuthorityBoundRun.bundle) =
      RunCertificateAudit.AuditDecision.Pass := by
  exact authority_bound_run_audit_passes twoObjectMdlAuthorityBoundRun

theorem two_object_mdl_authority_bound_run_without_authority_blocks :
    TerminalAuthorityFirewall.authorityBoundDecision
        twoObjectMdlAuthorityBoundRun.bundle.packet
        none =
      TerminalizedPromotion.PromotionDecision.Block := by
  exact authority_bound_run_without_authority_blocks
    twoObjectMdlAuthorityBoundRun

end Paper022.AuthorityBoundRunCertificate
