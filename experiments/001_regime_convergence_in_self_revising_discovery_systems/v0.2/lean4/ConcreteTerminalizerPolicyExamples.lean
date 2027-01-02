import Paper022.NumericGateCertificates

namespace Paper022.ConcreteTerminalizerPolicyExamples

universe u

abbrev NumericGateKind := NumericGateCertificates.NumericGateKind
abbrev NumericGateCertificate := NumericGateCertificates.NumericGateCertificate
abbrev DomainEvidence := DomainTerminalizerPolicies.DomainEvidence

-- A reusable concrete certificate shape for MDL/AIC/BIC/benchmark gates.
def verifiedNumericCertificate
    (kind : NumericGateKind) :
    NumericGateCertificate :=
  { gate_kind := kind
    finite_score_before := true
    finite_score_after := true
    rational_error_bound := true
    dataset_hash_present := true
    solver_replayable := true
    score_improved := true
    policy_violation := false }

theorem verified_numeric_certificate_is_verified
    (kind : NumericGateKind) :
    NumericGateCertificates.certificateVerified
      (verifiedNumericCertificate kind) =
    true := by
  rfl

theorem verified_numeric_certificate_has_rational_error_bound
    (kind : NumericGateKind) :
    (verifiedNumericCertificate kind).rational_error_bound = true := by
  exact NumericGateCertificates.verified_certificate_has_rational_error_bound
    (verifiedNumericCertificate kind)
    (verified_numeric_certificate_is_verified kind)

theorem verified_numeric_certificate_has_replay
    (kind : NumericGateKind) :
    (verifiedNumericCertificate kind).solver_replayable = true := by
  exact NumericGateCertificates.verified_certificate_has_solver_replay
    (verifiedNumericCertificate kind)
    (verified_numeric_certificate_is_verified kind)

theorem verified_numeric_certificate_exact_repair
    (kind : NumericGateKind) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (verifiedNumericCertificate kind)) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact NumericGateCertificates.verified_numeric_gate_exact_repair
    (verifiedNumericCertificate kind)
    (verified_numeric_certificate_is_verified kind)

theorem verified_numeric_certificate_promotes_after_terminalization
    (kind : NumericGateKind) :
    TerminalizedPromotion.promote { accepted := true }
        (some
            (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (NumericGateCertificates.toDomainEvidence
              (verifiedNumericCertificate kind)))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact NumericGateCertificates.verified_numeric_gate_promotes_after_terminalization
    (verifiedNumericCertificate kind)
    (verified_numeric_certificate_is_verified kind)

theorem verified_numeric_certificate_promotes_real_output
    {Score : Type u}
    (out : RealValuedShield.RealValuedOutput Score)
    (kind : NumericGateKind) :
    RealValuedShield.promote_real_output out
        (NumericGateCertificates.shieldForCertificate
          (verifiedNumericCertificate kind)) =
      RealValuedShield.Status.Promoted := by
  exact NumericGateCertificates.verified_numeric_gate_promotes_real_output
    out
    (verifiedNumericCertificate kind)
    (verified_numeric_certificate_is_verified kind)

def proofCarryingAcceptedEvidence : DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := false
    finite_certificate := false
    certificate_verified := false
    checker_declared := true
    checker_accepts := true
    replication_protocol := false
    replicated := false }

theorem proof_carrying_example_exact_repair :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        proofCarryingAcceptedEvidence =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact DomainTerminalizerPolicies.proof_checker_accepts_exact_repair
    proofCarryingAcceptedEvidence rfl rfl rfl rfl rfl

def experimentalReplicatedEvidence : DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := false
    finite_certificate := false
    certificate_verified := false
    checker_declared := false
    checker_accepts := false
    replication_protocol := true
    replicated := true }

theorem experimental_example_stabilized_survivor :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        experimentalReplicatedEvidence =
      TerminalizedPromotion.TerminalStatus.StabilizedSurvivor := by
  exact DomainTerminalizerPolicies.experimental_replicated_stabilized
    experimentalReplicatedEvidence rfl rfl rfl rfl rfl

def genericLicensedEvidence : DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := false
    finite_certificate := true
    certificate_verified := true
    checker_declared := false
    checker_accepts := false
    replication_protocol := false
    replicated := false }

theorem generic_example_licensed_lift :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        genericLicensedEvidence =
      TerminalizedPromotion.TerminalStatus.LicensedLift := by
  exact DomainTerminalizerPolicies.generic_certificate_licensed_lift
    genericLicensedEvidence rfl rfl rfl rfl

def policyViolationEvidence : DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := true
    finite_certificate := true
    certificate_verified := true
    checker_declared := true
    checker_accepts := true
    replication_protocol := true
    replicated := true }

theorem policy_violation_example_refused
    (domain : DomainTerminalizerPolicies.ArtifactDomain) :
    DomainTerminalizerPolicies.terminalizeDomain
        domain
        policyViolationEvidence =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.policy_violation_refuses
    domain policyViolationEvidence rfl

end Paper022.ConcreteTerminalizerPolicyExamples
