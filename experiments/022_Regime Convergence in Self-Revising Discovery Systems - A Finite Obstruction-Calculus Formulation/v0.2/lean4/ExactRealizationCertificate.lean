import Paper022.RealizationCompatibility
import Paper022.RealizationFunctorPayload

namespace Paper022.ExactRealizationCertificate

open Paper022.RealizationFunctorPayload

variable {V W X : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
variable [Module ℚ V] [Module ℚ W] [Module ℚ X]

-- Certificate interface for the finite-linear realization bridge used by
-- Paper 022 Theorem 2.  This packages the payload checks together with the
-- image equality consumed by the quotient bridge.
structure LinearRealizationCertificate
    (rho : V →ₗ[ℚ] W)
    (d0 : X →ₗ[ℚ] W) where
  payload : RealizationPayload
  payload_ready : ready payload = true
  image_match : LinearMap.range rho = LinearMap.range d0

theorem certificate_has_exact_on_quotients
    {rho : V →ₗ[ℚ] W}
    {d0 : X →ₗ[ℚ] W}
    (cert : LinearRealizationCertificate rho d0) :
    cert.payload.exact_on_quotients = true := by
  exact ready_payload_has_exact_on_quotients cert.payload cert.payload_ready

theorem certificate_has_image_matching_payload
    {rho : V →ₗ[ℚ] W}
    {d0 : X →ₗ[ℚ] W}
    (cert : LinearRealizationCertificate rho d0) :
    cert.payload.image_matches = true := by
  exact ready_payload_has_image_matching cert.payload cert.payload_ready

theorem certificate_has_replay
    {rho : V →ₗ[ℚ] W}
    {d0 : X →ₗ[ℚ] W}
    (cert : LinearRealizationCertificate rho d0) :
    cert.payload.replayable = true := by
  exact ready_payload_has_replay cert.payload cert.payload_ready

theorem certificate_has_image_match
    {rho : V →ₗ[ℚ] W}
    {d0 : X →ₗ[ℚ] W}
    (cert : LinearRealizationCertificate rho d0) :
    LinearMap.range rho = LinearMap.range d0 := by
  exact cert.image_match

theorem certificate_yields_quotient_bridge
    {rho : V →ₗ[ℚ] W}
    {d0 : X →ₗ[ℚ] W}
    (cert : LinearRealizationCertificate rho d0) :
    (W ⧸ LinearMap.range rho) = (W ⧸ LinearMap.range d0) := by
  exact coker_to_quotient_bridge rho d0 cert.image_match

def identityPayload : RealizationPayload :=
  { exact_on_quotients := true
    image_matches := true
    replayable := true }

theorem identity_payload_ready :
    ready identityPayload = true := by
  rfl

def identityLinearCertificate :
    LinearRealizationCertificate
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) :=
  { payload := identityPayload
    payload_ready := identity_payload_ready
    image_match := rfl }

theorem identity_certificate_yields_bridge :
    (ℚ ⧸ LinearMap.range (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) =
      (ℚ ⧸ LinearMap.range (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) := by
  exact certificate_yields_quotient_bridge identityLinearCertificate

end Paper022.ExactRealizationCertificate
