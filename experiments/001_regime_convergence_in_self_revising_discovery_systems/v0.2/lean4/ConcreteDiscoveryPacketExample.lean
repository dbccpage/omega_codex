import Paper022.DiscoveryCertificatePacket
import Paper022.ConcreteTerminalizerPolicyExamples

namespace Paper022.ConcreteDiscoveryPacketExample

abbrev NumericGateKind := NumericGateCertificates.NumericGateKind
abbrev DiscoveryCertificatePacket :=
  DiscoveryCertificatePacket.DiscoveryCertificatePacket
abbrev RealizationPayload := RealizationFunctorPayload.RealizationPayload

def readyRealizationPayload : RealizationPayload :=
  { exact_on_quotients := true
    image_matches := true
    replayable := true }

theorem ready_realization_payload_ready :
    RealizationFunctorPayload.ready readyRealizationPayload = true := by
  rfl

def numericTerminalStatus
    (kind : NumericGateKind) :
    TerminalizedPromotion.TerminalStatus :=
  DomainTerminalizerPolicies.terminalizeDomain
    DomainTerminalizerPolicies.ArtifactDomain.Numerical
    (NumericGateCertificates.toDomainEvidence
      (ConcreteTerminalizerPolicyExamples.verifiedNumericCertificate kind))

theorem numeric_terminal_status_exact_repair
    (kind : NumericGateKind) :
    numericTerminalStatus kind =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact ConcreteTerminalizerPolicyExamples.verified_numeric_certificate_exact_repair
    kind

theorem numeric_terminal_status_certifying
    (kind : NumericGateKind) :
    TerminalizedPromotion.isCertifying (numericTerminalStatus kind) = true := by
  rw [numeric_terminal_status_exact_repair kind]
  rfl

def numericDiscoveryPacket
    (kind : NumericGateKind) :
    DiscoveryCertificatePacket :=
  { gate := { accepted := true }
    residual := { has_residual := true }
    realization := readyRealizationPayload
    terminal_status := some (numericTerminalStatus kind)
    replay_checked := true }

theorem numeric_packet_decision_promotes
    (kind : NumericGateKind) :
    DiscoveryCertificatePacket.packetDecision
        (numericDiscoveryPacket kind) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact DiscoveryCertificatePacket.ready_packet_promotes
    (numericDiscoveryPacket kind)
    (by rfl)
    (by rfl)
    (numericTerminalStatus kind)
    (by rfl)
    (numeric_terminal_status_certifying kind)
    (by rfl)

theorem numeric_packet_ready
    (kind : NumericGateKind) :
    DiscoveryCertificatePacket.packetReady
        (numericDiscoveryPacket kind) =
      true := by
  exact (DiscoveryCertificatePacket.packet_ready_iff_decision_promotes
    (numericDiscoveryPacket kind)).mpr
    (numeric_packet_decision_promotes kind)

theorem numeric_packet_promotion_requires_ready_realization
    (kind : NumericGateKind) :
    DiscoveryCertificatePacket.realizationReady
        (numericDiscoveryPacket kind).realization =
      true := by
  exact DiscoveryCertificatePacket.packet_promotion_requires_ready_realization
    (numericDiscoveryPacket kind)
    (numeric_packet_decision_promotes kind)

theorem numeric_packet_promotion_requires_replay
    (kind : NumericGateKind) :
    (numericDiscoveryPacket kind).replay_checked = true := by
  exact DiscoveryCertificatePacket.packet_promotion_requires_replay
    (numericDiscoveryPacket kind)
    (numeric_packet_decision_promotes kind)

theorem numeric_packet_promotion_requires_terminal_status
    (kind : NumericGateKind) :
    And ((numericDiscoveryPacket kind).gate.accepted = true)
      (Exists fun status =>
        And ((numericDiscoveryPacket kind).terminal_status = some status)
          (TerminalizedPromotion.isCertifying status = true)) := by
  exact DiscoveryCertificatePacket.packet_promotion_requires_terminal_status
    (numericDiscoveryPacket kind)
    (numeric_packet_decision_promotes kind)

end Paper022.ConcreteDiscoveryPacketExample
