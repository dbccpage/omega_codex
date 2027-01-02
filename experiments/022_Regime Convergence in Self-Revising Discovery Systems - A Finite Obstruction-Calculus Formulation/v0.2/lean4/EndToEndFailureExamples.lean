import Paper022.ConcreteDiscoveryPacketExample
import Paper022.NumericGateCertificates

namespace Paper022.EndToEndFailureExamples

abbrev NumericGateKind := NumericGateCertificates.NumericGateKind
abbrev DiscoveryCertificatePacket :=
  DiscoveryCertificatePacket.DiscoveryCertificatePacket

def acceptedUnterminalizedPacket : DiscoveryCertificatePacket :=
  { gate := { accepted := true }
    residual := { has_residual := true }
    realization := ConcreteDiscoveryPacketExample.readyRealizationPayload
    terminal_status := none
    replay_checked := true }

theorem accepted_unterminalized_packet_blocks :
    DiscoveryCertificatePacket.packetDecision acceptedUnterminalizedPacket =
      TerminalizedPromotion.PromotionDecision.Block := by
  rfl

theorem accepted_unterminalized_packet_not_ready :
    DiscoveryCertificatePacket.packetReady acceptedUnterminalizedPacket =
      false := by
  rfl

theorem accepted_unterminalized_packet_has_ready_realization :
    DiscoveryCertificatePacket.realizationReady
        acceptedUnterminalizedPacket.realization =
      true := by
  rfl

theorem accepted_unterminalized_packet_has_replay :
    acceptedUnterminalizedPacket.replay_checked = true := by
  rfl

def refusedTerminalizedPacket : DiscoveryCertificatePacket :=
  { gate := { accepted := true }
    residual := { has_residual := true }
    realization := ConcreteDiscoveryPacketExample.readyRealizationPayload
    terminal_status := some TerminalizedPromotion.TerminalStatus.Refused
    replay_checked := true }

theorem refused_terminalized_packet_blocks :
    DiscoveryCertificatePacket.packetDecision refusedTerminalizedPacket =
      TerminalizedPromotion.PromotionDecision.Block := by
  rfl

theorem refused_terminalized_packet_not_ready :
    DiscoveryCertificatePacket.packetReady refusedTerminalizedPacket =
      false := by
  rfl

def policyViolationNumericCertificate
    (kind : NumericGateKind) :
    NumericGateCertificates.NumericGateCertificate :=
  { gate_kind := kind
    finite_score_before := true
    finite_score_after := true
    rational_error_bound := true
    dataset_hash_present := true
    solver_replayable := true
    score_improved := true
    policy_violation := true }

theorem policy_violation_numeric_certificate_unverified
    (kind : NumericGateKind) :
    NumericGateCertificates.certificateVerified
        (policyViolationNumericCertificate kind) =
      false := by
  rfl

theorem policy_violation_numeric_certificate_refused
    (kind : NumericGateKind) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (policyViolationNumericCertificate kind)) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact NumericGateCertificates.policy_violation_numeric_gate_refused
    (policyViolationNumericCertificate kind)
    rfl

theorem missing_numeric_certificate_keeps_real_output_unknown
    {Score : Type}
    (out : RealValuedShield.RealValuedOutput Score) :
    RealValuedShield.promote_real_output out
        NumericGateCertificates.noNumericGateCertificate =
      RealValuedShield.Status.Unknown := by
  exact NumericGateCertificates.missing_numeric_gate_certificate_unknown out

end Paper022.EndToEndFailureExamples
