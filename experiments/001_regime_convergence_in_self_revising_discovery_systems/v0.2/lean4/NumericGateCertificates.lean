import Paper022.RealValuedShield
import Paper022.DomainTerminalizerPolicies

namespace Paper022.NumericGateCertificates

universe u

inductive NumericGateKind
| MDL
| AIC
| BIC
| Benchmark
deriving DecidableEq

-- Finite certificate interface for score gates such as MDL, AIC, BIC, and
-- benchmark gates. This records the replay and finite-error evidence needed
-- before a numerical gate can be consumed by the terminalizer.
structure NumericGateCertificate where
  gate_kind : NumericGateKind
  finite_score_before : Bool
  finite_score_after : Bool
  rational_error_bound : Bool
  dataset_hash_present : Bool
  solver_replayable : Bool
  score_improved : Bool
  policy_violation : Bool

def certificateVerified (cert : NumericGateCertificate) : Bool :=
  cert.finite_score_before &&
    cert.finite_score_after &&
    cert.rational_error_bound &&
    cert.dataset_hash_present &&
    cert.solver_replayable &&
    cert.score_improved &&
    !cert.policy_violation

theorem verified_certificate_fields
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    And (cert.finite_score_before = true)
      (And (cert.finite_score_after = true)
      (And (cert.rational_error_bound = true)
      (And (cert.dataset_hash_present = true)
      (And (cert.solver_replayable = true)
      (And (cert.score_improved = true)
        (cert.policy_violation = false)))))) := by
  cases cert with
  | mk gateKind finiteBefore finiteAfter rationalBound datasetHash replayable improved policyViolation =>
      cases finiteBefore <;>
        cases finiteAfter <;>
        cases rationalBound <;>
        cases datasetHash <;>
        cases replayable <;>
        cases improved <;>
        cases policyViolation <;>
        simp [certificateVerified] at h
        <;> simp

theorem verified_certificate_has_finite_score_before
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.finite_score_before = true :=
  (verified_certificate_fields cert h).left

theorem verified_certificate_has_finite_score_after
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.finite_score_after = true :=
  (verified_certificate_fields cert h).right.left

theorem verified_certificate_has_rational_error_bound
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.rational_error_bound = true :=
  (verified_certificate_fields cert h).right.right.left

theorem verified_certificate_has_dataset_hash
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.dataset_hash_present = true :=
  (verified_certificate_fields cert h).right.right.right.left

theorem verified_certificate_has_solver_replay
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.solver_replayable = true :=
  (verified_certificate_fields cert h).right.right.right.right.left

theorem verified_certificate_has_score_improvement
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.score_improved = true :=
  (verified_certificate_fields cert h).right.right.right.right.right.left

theorem verified_certificate_has_no_policy_violation
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    cert.policy_violation = false :=
  (verified_certificate_fields cert h).right.right.right.right.right.right

def toFiniteCertificate
    (cert : NumericGateCertificate) :
    Option RealValuedShield.FiniteCertificate :=
  if certificateVerified cert then
    some { rational_bound := "numeric-gate-rational-bound", is_verified := true }
  else
    none

theorem verified_certificate_to_finite_certificate
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    toFiniteCertificate cert =
      some { rational_bound := "numeric-gate-rational-bound", is_verified := true } := by
  simp [toFiniteCertificate, h]

theorem unverified_certificate_to_none
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = false) :
    toFiniteCertificate cert = none := by
  simp [toFiniteCertificate, h]

def shieldForCertificate
    {Score : Type u}
    (cert : NumericGateCertificate)
    (_out : RealValuedShield.RealValuedOutput Score) :
    Option RealValuedShield.FiniteCertificate :=
  toFiniteCertificate cert

def noNumericGateCertificate
    {Score : Type u}
    (_out : RealValuedShield.RealValuedOutput Score) :
    Option RealValuedShield.FiniteCertificate :=
  none

theorem verified_numeric_gate_promotes_real_output
    {Score : Type u}
    (out : RealValuedShield.RealValuedOutput Score)
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    RealValuedShield.promote_real_output out (shieldForCertificate cert) =
      RealValuedShield.Status.Promoted := by
  simp [RealValuedShield.promote_real_output, shieldForCertificate,
    toFiniteCertificate, h]

theorem missing_numeric_gate_certificate_unknown
    {Score : Type u}
    (out : RealValuedShield.RealValuedOutput Score) :
    RealValuedShield.promote_real_output out noNumericGateCertificate =
      RealValuedShield.Status.Unknown := by
  exact RealValuedShield.no_certificate_yields_unknown
    out noNumericGateCertificate rfl

def toDomainEvidence
    (cert : NumericGateCertificate) :
    DomainTerminalizerPolicies.DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := cert.policy_violation
    finite_certificate := certificateVerified cert
    certificate_verified := certificateVerified cert
    checker_declared := false
    checker_accepts := false
    replication_protocol := false
    replicated := false }

theorem verified_numeric_gate_exact_repair
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact DomainTerminalizerPolicies.numerical_verified_certificate_exact_repair
    (toDomainEvidence cert)
    (by
      simp [toDomainEvidence, verified_certificate_has_no_policy_violation cert h])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence, h])
    (by simp [toDomainEvidence, h])

theorem policy_violation_numeric_gate_refused
    (cert : NumericGateCertificate)
    (h : cert.policy_violation = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.policy_violation_refuses
    DomainTerminalizerPolicies.ArtifactDomain.Numerical
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, h])

theorem unverified_numeric_gate_refused_when_policy_allows
    (cert : NumericGateCertificate)
    (hPolicy : cert.policy_violation = false)
    (h : certificateVerified cert = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  simp [DomainTerminalizerPolicies.terminalizeDomain,
    DomainTerminalizerPolicies.boundaryStatus,
    DomainTerminalizerPolicies.numericalPolicy,
    toDomainEvidence, hPolicy, h]

theorem verified_numeric_gate_terminal_status_is_certifying
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    TerminalizedPromotion.isCertifying
        (DomainTerminalizerPolicies.terminalizeDomain
          DomainTerminalizerPolicies.ArtifactDomain.Numerical
          (toDomainEvidence cert)) =
      true := by
  rw [verified_numeric_gate_exact_repair cert h]
  rfl

theorem verified_numeric_gate_promotes_after_terminalization
    (cert : NumericGateCertificate)
    (h : certificateVerified cert = true) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (toDomainEvidence cert))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact TerminalizedPromotion.certifying_status_promotes
    (DomainTerminalizerPolicies.terminalizeDomain
      DomainTerminalizerPolicies.ArtifactDomain.Numerical
      (toDomainEvidence cert))
    (verified_numeric_gate_terminal_status_is_certifying cert h)

end Paper022.NumericGateCertificates
