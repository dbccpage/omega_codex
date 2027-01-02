import Paper022.NumericGateCertificates

namespace Paper022.ApproximateSolverBoundary

inductive SolverMode
| ExactRational
| FloatingHeuristic
| BenchmarkOnly
deriving DecidableEq

-- Boundary certificate for solver outputs. Floating or benchmark-only outputs
-- may be useful proposals, but they do not supply exact replay on their own.
structure SolverRunCertificate where
  gate_kind : NumericGateCertificates.NumericGateKind
  mode : SolverMode
  finite_score_before : Bool
  finite_score_after : Bool
  rational_error_bound : Bool
  dataset_hash_present : Bool
  exact_replay_certificate : Bool
  score_improved : Bool
  policy_violation : Bool

def exactReplayReady (cert : SolverRunCertificate) : Bool :=
  match cert.mode with
  | SolverMode.ExactRational => cert.exact_replay_certificate
  | SolverMode.FloatingHeuristic => false
  | SolverMode.BenchmarkOnly => false

def toNumericGateCertificate
    (cert : SolverRunCertificate) :
    NumericGateCertificates.NumericGateCertificate :=
  { gate_kind := cert.gate_kind
    finite_score_before := cert.finite_score_before
    finite_score_after := cert.finite_score_after
    rational_error_bound := cert.rational_error_bound
    dataset_hash_present := cert.dataset_hash_present
    solver_replayable := exactReplayReady cert
    score_improved := cert.score_improved
    policy_violation := cert.policy_violation }

theorem floating_heuristic_has_no_exact_replay
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.FloatingHeuristic) :
    exactReplayReady cert = false := by
  cases cert with
  | mk gate mode before after bound dataset replay improved policy =>
      cases mode <;> simp [exactReplayReady] at *

theorem benchmark_only_has_no_exact_replay
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.BenchmarkOnly) :
    exactReplayReady cert = false := by
  cases cert with
  | mk gate mode before after bound dataset replay improved policy =>
      cases mode <;> simp [exactReplayReady] at *

theorem missing_exact_replay_unverified
    (cert : SolverRunCertificate)
    (hReplay : exactReplayReady cert = false) :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      false := by
  cases cert with
  | mk gate mode before after bound dataset replay improved policy =>
      cases mode <;>
        cases replay <;>
        simp [exactReplayReady, toNumericGateCertificate,
          NumericGateCertificates.certificateVerified] at *

theorem missing_rational_bound_unverified
    (cert : SolverRunCertificate)
    (hBound : cert.rational_error_bound = false) :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      false := by
  cases cert with
  | mk gate mode before after bound dataset replay improved policy =>
      cases mode <;>
        cases bound <;>
        simp [exactReplayReady, toNumericGateCertificate,
          NumericGateCertificates.certificateVerified] at *

theorem missing_exact_replay_refused_when_policy_allows
    (cert : SolverRunCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReplay : exactReplayReady cert = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate cert)) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact
    NumericGateCertificates.unverified_numeric_gate_refused_when_policy_allows
      (toNumericGateCertificate cert)
      (by simp [toNumericGateCertificate, hPolicy])
      (missing_exact_replay_unverified cert hReplay)

theorem floating_heuristic_refused_when_policy_allows
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.FloatingHeuristic)
    (hPolicy : cert.policy_violation = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate cert)) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact missing_exact_replay_refused_when_policy_allows cert hPolicy
    (floating_heuristic_has_no_exact_replay cert hMode)

theorem benchmark_only_refused_when_policy_allows
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.BenchmarkOnly)
    (hPolicy : cert.policy_violation = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate cert)) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact missing_exact_replay_refused_when_policy_allows cert hPolicy
    (benchmark_only_has_no_exact_replay cert hMode)

theorem exact_replay_certificate_verifies
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.ExactRational)
    (hBefore : cert.finite_score_before = true)
    (hAfter : cert.finite_score_after = true)
    (hBound : cert.rational_error_bound = true)
    (hDataset : cert.dataset_hash_present = true)
    (hReplay : cert.exact_replay_certificate = true)
    (hImproved : cert.score_improved = true)
    (hPolicy : cert.policy_violation = false) :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate cert) =
      true := by
  cases cert with
  | mk gate mode before after bound dataset replay improved policy =>
      cases mode
      case ExactRational =>
        simp at hBefore hAfter hBound hDataset hReplay hImproved hPolicy
        simp [exactReplayReady, toNumericGateCertificate,
          NumericGateCertificates.certificateVerified, hBefore, hAfter,
          hBound, hDataset, hReplay, hImproved, hPolicy]
      case FloatingHeuristic =>
        simp at hMode
      case BenchmarkOnly =>
        simp at hMode

theorem exact_replay_certificate_exact_repair
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.ExactRational)
    (hBefore : cert.finite_score_before = true)
    (hAfter : cert.finite_score_after = true)
    (hBound : cert.rational_error_bound = true)
    (hDataset : cert.dataset_hash_present = true)
    (hReplay : cert.exact_replay_certificate = true)
    (hImproved : cert.score_improved = true)
    (hPolicy : cert.policy_violation = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate cert)) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact NumericGateCertificates.verified_numeric_gate_exact_repair
    (toNumericGateCertificate cert)
    (exact_replay_certificate_verifies cert hMode hBefore hAfter hBound
      hDataset hReplay hImproved hPolicy)

theorem floating_heuristic_blocks_promotion
    (cert : SolverRunCertificate)
    (hMode : cert.mode = SolverMode.FloatingHeuristic)
    (hPolicy : cert.policy_violation = false) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Numerical
            (NumericGateCertificates.toDomainEvidence
              (toNumericGateCertificate cert)))) =
      TerminalizedPromotion.PromotionDecision.Block := by
  rw [floating_heuristic_refused_when_policy_allows cert hMode hPolicy]
  rfl

def floatingHeuristicDemo : SolverRunCertificate :=
  { gate_kind := NumericGateCertificates.NumericGateKind.MDL
    mode := SolverMode.FloatingHeuristic
    finite_score_before := true
    finite_score_after := true
    rational_error_bound := true
    dataset_hash_present := true
    exact_replay_certificate := false
    score_improved := true
    policy_violation := false }

theorem floating_demo_unverified :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate floatingHeuristicDemo) =
      false := by
  exact missing_exact_replay_unverified floatingHeuristicDemo rfl

theorem floating_demo_refused :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate floatingHeuristicDemo)) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact floating_heuristic_refused_when_policy_allows
    floatingHeuristicDemo rfl rfl

def exactRationalDemo : SolverRunCertificate :=
  { gate_kind := NumericGateCertificates.NumericGateKind.MDL
    mode := SolverMode.ExactRational
    finite_score_before := true
    finite_score_after := true
    rational_error_bound := true
    dataset_hash_present := true
    exact_replay_certificate := true
    score_improved := true
    policy_violation := false }

theorem exact_rational_demo_verifies :
    NumericGateCertificates.certificateVerified
        (toNumericGateCertificate exactRationalDemo) =
      true := by
  exact exact_replay_certificate_verifies exactRationalDemo
    rfl rfl rfl rfl rfl rfl rfl rfl

theorem exact_rational_demo_exact_repair :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Numerical
        (NumericGateCertificates.toDomainEvidence
          (toNumericGateCertificate exactRationalDemo)) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact exact_replay_certificate_exact_repair exactRationalDemo
    rfl rfl rfl rfl rfl rfl rfl rfl

end Paper022.ApproximateSolverBoundary
