import Paper022.ExactRealizationCertificate

namespace Paper022.ConcreteExactRealizationExamples

abbrev TwoCoord := ℚ × ℚ

def twoCoordIdentityCertificate :
    ExactRealizationCertificate.LinearRealizationCertificate
      (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)
      (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord) :=
  { payload := ExactRealizationCertificate.identityPayload
    payload_ready := ExactRealizationCertificate.identity_payload_ready
    image_match := rfl }

theorem two_coord_certificate_has_exact_on_quotients :
    twoCoordIdentityCertificate.payload.exact_on_quotients = true := by
  exact ExactRealizationCertificate.certificate_has_exact_on_quotients
    twoCoordIdentityCertificate

theorem two_coord_certificate_has_image_matching_payload :
    twoCoordIdentityCertificate.payload.image_matches = true := by
  exact ExactRealizationCertificate.certificate_has_image_matching_payload
    twoCoordIdentityCertificate

theorem two_coord_certificate_has_replay :
    twoCoordIdentityCertificate.payload.replayable = true := by
  exact ExactRealizationCertificate.certificate_has_replay
    twoCoordIdentityCertificate

theorem two_coord_certificate_has_image_match :
    LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord) =
      LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord) := by
  exact ExactRealizationCertificate.certificate_has_image_match
    twoCoordIdentityCertificate

theorem two_coord_certificate_yields_bridge :
    (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) =
      (TwoCoord ⧸ LinearMap.range (LinearMap.id : TwoCoord →ₗ[ℚ] TwoCoord)) := by
  exact ExactRealizationCertificate.certificate_yields_quotient_bridge
    twoCoordIdentityCertificate

end Paper022.ConcreteExactRealizationExamples
