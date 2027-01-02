import Paper022.TwoObjectRegistryExample
import Paper022.ConcreteExactRealizationExamples
import Paper022.CostTraceCertificates
import Paper022.ConcreteDiscoveryPacketExample

namespace Paper022.EndToEndRunCertificate

open Paper022.FiniteArtifactCategory
open Paper022.FiniteCategoryLaws

abbrev TwoCoord := ConcreteExactRealizationExamples.TwoCoord

-- A finite run certificate bundles the independent certificates that the paper
-- keeps type-separated: registry closure, category laws, metered cost, numeric
-- gate evidence, exact realization, and packet-level promotion readiness.
structure FiniteRunCertificateBundle where
  carrier : FiniteArtifactCarrier
  registry_certificate : RegistryCertificate carrier
  category_laws : CategoryLawCertificate carrier
  cost_trace : CostTraceCertificates.CostTraceCertificate
  gate_kind : NumericGateCertificates.NumericGateKind
  numeric_certificate : NumericGateCertificates.NumericGateCertificate
  numeric_certificate_verified :
    NumericGateCertificates.certificateVerified numeric_certificate = true
  exact_realization :
    ExactRealizationCertificate.LinearRealizationCertificate
      (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)
      (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)
  packet : DiscoveryCertificatePacket.DiscoveryCertificatePacket
  packet_ready : DiscoveryCertificatePacket.packetReady packet = true
  packet_promotes :
    DiscoveryCertificatePacket.packetDecision packet =
      TerminalizedPromotion.PromotionDecision.Promote

theorem bundle_registry_has_no_duplicate_objects
    (bundle : FiniteRunCertificateBundle) :
    bundle.carrier.objects.Nodup := by
  exact certified_registry_has_no_duplicate_objects
    bundle.carrier bundle.registry_certificate

theorem bundle_registry_has_no_duplicate_morphisms
    (bundle : FiniteRunCertificateBundle) :
    bundle.carrier.morphisms.Nodup := by
  exact certified_registry_has_no_duplicate_morphisms
    bundle.carrier bundle.registry_certificate

theorem bundle_cost_operations_bounded
    (bundle : FiniteRunCertificateBundle) :
    bundle.cost_trace.observed_ops <=
      OperationCostModel.maxOperations
        bundle.cost_trace.model
        bundle.cost_trace.budget := by
  exact CostTraceCertificates.trace_operations_bounded bundle.cost_trace

theorem bundle_numeric_certificate_verified
    (bundle : FiniteRunCertificateBundle) :
    NumericGateCertificates.certificateVerified
        bundle.numeric_certificate =
      true :=
  bundle.numeric_certificate_verified

theorem bundle_numeric_certificate_has_replay
    (bundle : FiniteRunCertificateBundle) :
    bundle.numeric_certificate.solver_replayable = true := by
  exact NumericGateCertificates.verified_certificate_has_solver_replay
    bundle.numeric_certificate
    bundle.numeric_certificate_verified

theorem bundle_exact_realization_has_replay
    (bundle : FiniteRunCertificateBundle) :
    bundle.exact_realization.payload.replayable = true := by
  exact ExactRealizationCertificate.certificate_has_replay
    bundle.exact_realization

theorem bundle_exact_realization_yields_bridge
    (bundle : FiniteRunCertificateBundle) :
    (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) =
      (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) := by
  exact ExactRealizationCertificate.certificate_yields_quotient_bridge
    bundle.exact_realization

theorem bundle_packet_ready
    (bundle : FiniteRunCertificateBundle) :
    DiscoveryCertificatePacket.packetReady bundle.packet = true :=
  bundle.packet_ready

theorem bundle_packet_promotes
    (bundle : FiniteRunCertificateBundle) :
    DiscoveryCertificatePacket.packetDecision bundle.packet =
      TerminalizedPromotion.PromotionDecision.Promote :=
  bundle.packet_promotes

def twoObjectMdlRunCertificate : FiniteRunCertificateBundle :=
  { carrier := TwoObjectRegistryExample.twoObjectCarrier
    registry_certificate :=
      TwoObjectRegistryExample.twoObjectRegistryCertificate
    category_laws :=
      TwoObjectRegistryExample.twoObjectCategoryLawCertificate
    cost_trace := CostTraceCertificates.threeOperationTrace
    gate_kind := NumericGateCertificates.NumericGateKind.MDL
    numeric_certificate :=
      ConcreteTerminalizerPolicyExamples.verifiedNumericCertificate
        NumericGateCertificates.NumericGateKind.MDL
    numeric_certificate_verified :=
      ConcreteTerminalizerPolicyExamples.verified_numeric_certificate_is_verified
        NumericGateCertificates.NumericGateKind.MDL
    exact_realization :=
      ConcreteExactRealizationExamples.twoCoordIdentityCertificate
    packet :=
      ConcreteDiscoveryPacketExample.numericDiscoveryPacket
        NumericGateCertificates.NumericGateKind.MDL
    packet_ready :=
      ConcreteDiscoveryPacketExample.numeric_packet_ready
        NumericGateCertificates.NumericGateKind.MDL
    packet_promotes :=
      ConcreteDiscoveryPacketExample.numeric_packet_decision_promotes
        NumericGateCertificates.NumericGateKind.MDL }

theorem two_object_mdl_run_promotes :
    DiscoveryCertificatePacket.packetDecision
        twoObjectMdlRunCertificate.packet =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact bundle_packet_promotes twoObjectMdlRunCertificate

theorem two_object_mdl_run_cost_bounded :
    twoObjectMdlRunCertificate.cost_trace.observed_ops <=
      OperationCostModel.maxOperations
        twoObjectMdlRunCertificate.cost_trace.model
        twoObjectMdlRunCertificate.cost_trace.budget := by
  exact bundle_cost_operations_bounded twoObjectMdlRunCertificate

theorem two_object_mdl_run_registry_objects_nodup :
    twoObjectMdlRunCertificate.carrier.objects.Nodup := by
  exact bundle_registry_has_no_duplicate_objects twoObjectMdlRunCertificate

theorem two_object_mdl_run_exact_realization_bridge :
    (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) =
      (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) := by
  exact bundle_exact_realization_yields_bridge twoObjectMdlRunCertificate

end Paper022.EndToEndRunCertificate
