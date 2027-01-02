import Paper022.NumericGateCertificates

namespace Paper022.NumericGateProvenanceCertificate

abbrev NumericGateKind := NumericGateCertificates.NumericGateKind
abbrev NumericGateCertificate :=
  NumericGateCertificates.NumericGateCertificate

-- A production-facing provenance shape for numeric gates. The fields are still
-- abstract strings in Lean, but the certificate carries explicit nonempty
-- witnesses for the hashes and finite-score/error-bound labels that a real
-- runner must supply.
structure NumericGateProvenanceCertificate where
  gate_kind : NumericGateKind
  dataset_hash : String
  solver_hash : String
  replay_hash : String
  rational_bound_label : String
  score_before_label : String
  score_after_label : String
  score_improved : Bool
  policy_violation : Bool
  dataset_hash_present : Not (dataset_hash = "")
  solver_hash_present : Not (solver_hash = "")
  replay_hash_present : Not (replay_hash = "")
  rational_bound_present : Not (rational_bound_label = "")
  score_before_present : Not (score_before_label = "")
  score_after_present : Not (score_after_label = "")

theorem provenance_has_dataset_hash
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.dataset_hash = "") :=
  cert.dataset_hash_present

theorem provenance_has_solver_hash
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.solver_hash = "") :=
  cert.solver_hash_present

theorem provenance_has_replay_hash
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.replay_hash = "") :=
  cert.replay_hash_present

theorem provenance_has_rational_bound
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.rational_bound_label = "") :=
  cert.rational_bound_present

theorem provenance_has_score_before_label
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.score_before_label = "") :=
  cert.score_before_present

theorem provenance_has_score_after_label
    (cert : NumericGateProvenanceCertificate) :
    Not (cert.score_after_label = "") :=
  cert.score_after_present

def toNumericGateCertificate
    (cert : NumericGateProvenanceCertificate) :
    NumericGateCertificate :=
  { gate_kind := cert.gate_kind
    finite_score_before := true
    finite_score_after := true
    rational_error_bound := true
    dataset_hash_present := true
    solver_replayable := true
    score_improved := cert.score_improved
    policy_violation := cert.policy_violation }

theorem clean_improved_provenance_verifies_numeric_gate
    (cert : NumericGateProvenanceCertificate)
    (hImproved : cert.score_improved = true)
    (hPolicy : cert.policy_violation = false) :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      true := by
  simp [NumericGateCertificates.certificateVerified,
    toNumericGateCertificate, hImproved, hPolicy]

theorem policy_violation_provenance_rejected
    (cert : NumericGateProvenanceCertificate)
    (hPolicy : cert.policy_violation = true) :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      false := by
  simp [NumericGateCertificates.certificateVerified,
    toNumericGateCertificate, hPolicy]

theorem verified_provenance_has_score_improvement
    (cert : NumericGateProvenanceCertificate)
    (h :
      NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      true) :
    cert.score_improved = true := by
  exact
    NumericGateCertificates.verified_certificate_has_score_improvement
      (toNumericGateCertificate cert) h

theorem verified_provenance_has_no_policy_violation
    (cert : NumericGateProvenanceCertificate)
    (h :
      NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      true) :
    cert.policy_violation = false := by
  exact
    NumericGateCertificates.verified_certificate_has_no_policy_violation
      (toNumericGateCertificate cert) h

def demoMdlProvenanceCertificate :
    NumericGateProvenanceCertificate :=
  { gate_kind := NumericGateCertificates.NumericGateKind.MDL
    dataset_hash := "dataset:demo"
    solver_hash := "solver:exact-rational"
    replay_hash := "replay:demo"
    rational_bound_label := "bound:1/1000"
    score_before_label := "score-before:42"
    score_after_label := "score-after:21"
    score_improved := true
    policy_violation := false
    dataset_hash_present := by decide
    solver_hash_present := by decide
    replay_hash_present := by decide
    rational_bound_present := by decide
    score_before_present := by decide
    score_after_present := by decide }

theorem demo_mdl_provenance_verifies_numeric_gate :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate demoMdlProvenanceCertificate) =
      true := by
  exact clean_improved_provenance_verifies_numeric_gate
    demoMdlProvenanceCertificate rfl rfl

theorem demo_mdl_provenance_exact_repair :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate demoMdlProvenanceCertificate)) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact NumericGateCertificates.verified_numeric_gate_exact_repair
    (toNumericGateCertificate demoMdlProvenanceCertificate)
    demo_mdl_provenance_verifies_numeric_gate

theorem demo_mdl_provenance_promotes_after_terminalization :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (NumericGateCertificates.toDomainEvidence
              (toNumericGateCertificate demoMdlProvenanceCertificate)))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact NumericGateCertificates.verified_numeric_gate_promotes_after_terminalization
    (toNumericGateCertificate demoMdlProvenanceCertificate)
    demo_mdl_provenance_verifies_numeric_gate

end Paper022.NumericGateProvenanceCertificate
