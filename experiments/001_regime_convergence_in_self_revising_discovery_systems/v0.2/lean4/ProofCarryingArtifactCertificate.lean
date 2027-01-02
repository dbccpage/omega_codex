import Paper022.DomainTerminalizerPolicies

namespace Paper022.ProofCarryingArtifactCertificate

inductive ProofArtifactDecision
| Present
| Missing
deriving DecidableEq

-- Boolean preflight for proof-carrying artifacts. A proof label without a
-- checker and replay path is not a certificate.
structure ProofArtifactChecklist where
  proof_object_hash : Bool
  checker_hash : Bool
  replay_hash : Bool
  theorem_label : Bool
  checker_declared : Bool
  checker_accepts : Bool

def proofChecklistComplete (checklist : ProofArtifactChecklist) : Bool :=
  checklist.proof_object_hash &&
    checklist.checker_hash &&
    checklist.replay_hash &&
    checklist.theorem_label &&
    checklist.checker_declared &&
    checklist.checker_accepts

def proofChecklistDecision (checklist : ProofArtifactChecklist) :
    ProofArtifactDecision :=
  if proofChecklistComplete checklist then
    ProofArtifactDecision.Present
  else
    ProofArtifactDecision.Missing

theorem proof_checklist_present_requires_all
    (checklist : ProofArtifactChecklist)
    (h : proofChecklistDecision checklist = ProofArtifactDecision.Present) :
    And (checklist.proof_object_hash = true)
      (And (checklist.checker_hash = true)
      (And (checklist.replay_hash = true)
      (And (checklist.theorem_label = true)
      (And (checklist.checker_declared = true)
        (checklist.checker_accepts = true))))) := by
  cases checklist with
  | mk proof checker replay label declared accepts =>
      cases proof <;>
        cases checker <;>
        cases replay <;>
        cases label <;>
        cases declared <;>
        cases accepts <;>
        simp [proofChecklistDecision, proofChecklistComplete] at *

theorem complete_proof_checklist_present
    (checklist : ProofArtifactChecklist)
    (hProof : checklist.proof_object_hash = true)
    (hChecker : checklist.checker_hash = true)
    (hReplay : checklist.replay_hash = true)
    (hTheorem : checklist.theorem_label = true)
    (hDeclared : checklist.checker_declared = true)
    (hAccepts : checklist.checker_accepts = true) :
    proofChecklistDecision checklist = ProofArtifactDecision.Present := by
  cases checklist
  simp at hProof hChecker hReplay hTheorem hDeclared hAccepts
  simp [proofChecklistDecision, proofChecklistComplete, hProof, hChecker,
    hReplay, hTheorem, hDeclared, hAccepts]

theorem missing_proof_object_blocks
    (checklist : ProofArtifactChecklist)
    (h : checklist.proof_object_hash = false) :
    proofChecklistDecision checklist = ProofArtifactDecision.Missing := by
  cases checklist
  simp at h
  simp [proofChecklistDecision, proofChecklistComplete, h]

theorem missing_checker_hash_blocks
    (checklist : ProofArtifactChecklist)
    (h : checklist.checker_hash = false) :
    proofChecklistDecision checklist = ProofArtifactDecision.Missing := by
  cases checklist
  simp at h
  simp [proofChecklistDecision, proofChecklistComplete, h]

theorem missing_replay_hash_blocks
    (checklist : ProofArtifactChecklist)
    (h : checklist.replay_hash = false) :
    proofChecklistDecision checklist = ProofArtifactDecision.Missing := by
  cases checklist
  simp at h
  simp [proofChecklistDecision, proofChecklistComplete, h]

theorem missing_checker_acceptance_blocks
    (checklist : ProofArtifactChecklist)
    (h : checklist.checker_accepts = false) :
    proofChecklistDecision checklist = ProofArtifactDecision.Missing := by
  cases checklist
  simp at h
  simp [proofChecklistDecision, proofChecklistComplete, h]

-- Production-facing proof artifact certificate. Lean treats hashes as abstract
-- strings, but requires explicit nonempty witnesses for every external handle.
structure ProofArtifactCertificate where
  theorem_label : String
  proof_object_hash : String
  checker_hash : String
  replay_hash : String
  checker_declared : Bool
  checker_accepts : Bool
  policy_violation : Bool
  theorem_label_present : Not (theorem_label = "")
  proof_object_hash_present : Not (proof_object_hash = "")
  checker_hash_present : Not (checker_hash = "")
  replay_hash_present : Not (replay_hash = "")

theorem certificate_has_theorem_label
    (cert : ProofArtifactCertificate) :
    Not (cert.theorem_label = "") :=
  cert.theorem_label_present

theorem certificate_has_proof_object_hash
    (cert : ProofArtifactCertificate) :
    Not (cert.proof_object_hash = "") :=
  cert.proof_object_hash_present

theorem certificate_has_checker_hash
    (cert : ProofArtifactCertificate) :
    Not (cert.checker_hash = "") :=
  cert.checker_hash_present

theorem certificate_has_replay_hash
    (cert : ProofArtifactCertificate) :
    Not (cert.replay_hash = "") :=
  cert.replay_hash_present

def checklistOfCertificate
    (cert : ProofArtifactCertificate) :
    ProofArtifactChecklist :=
  { proof_object_hash := true
    checker_hash := true
    replay_hash := true
    theorem_label := true
    checker_declared := cert.checker_declared
    checker_accepts := cert.checker_accepts }

theorem accepted_certificate_checklist_present
    (cert : ProofArtifactCertificate)
    (hDeclared : cert.checker_declared = true)
    (hAccepts : cert.checker_accepts = true) :
    proofChecklistDecision (checklistOfCertificate cert) =
      ProofArtifactDecision.Present := by
  simp [proofChecklistDecision, proofChecklistComplete, checklistOfCertificate,
    hDeclared, hAccepts]

def toDomainEvidence
    (cert : ProofArtifactCertificate) :
    DomainTerminalizerPolicies.DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := cert.policy_violation
    finite_certificate := true
    certificate_verified := true
    checker_declared := cert.checker_declared
    checker_accepts := cert.checker_accepts
    replication_protocol := false
    replicated := false }

theorem accepted_proof_certificate_exact_repair
    (cert : ProofArtifactCertificate)
    (hPolicy : cert.policy_violation = false)
    (hDeclared : cert.checker_declared = true)
    (hAccepts : cert.checker_accepts = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact DomainTerminalizerPolicies.proof_checker_accepts_exact_repair
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence, hDeclared])
    (by simp [toDomainEvidence, hAccepts])

theorem policy_violation_proof_certificate_refused
    (cert : ProofArtifactCertificate)
    (hPolicy : cert.policy_violation = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.policy_violation_refuses
    DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])

theorem missing_checker_decl_refused
    (cert : ProofArtifactCertificate)
    (hPolicy : cert.policy_violation = false)
    (hDeclared : cert.checker_declared = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.proof_missing_checker_refused
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence, hDeclared])

theorem checker_rejects_refused
    (cert : ProofArtifactCertificate)
    (hPolicy : cert.policy_violation = false)
    (hDeclared : cert.checker_declared = true)
    (hAccepts : cert.checker_accepts = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  simp [DomainTerminalizerPolicies.terminalizeDomain,
    DomainTerminalizerPolicies.boundaryStatus,
    DomainTerminalizerPolicies.proofCarryingPolicy,
    toDomainEvidence, hPolicy, hDeclared, hAccepts]

theorem accepted_proof_certificate_promotes
    (cert : ProofArtifactCertificate)
    (hPolicy : cert.policy_violation = false)
    (hDeclared : cert.checker_declared = true)
    (hAccepts : cert.checker_accepts = true) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
            (toDomainEvidence cert))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  rw [accepted_proof_certificate_exact_repair cert hPolicy hDeclared hAccepts]
  rfl

def demoProofArtifactCertificate : ProofArtifactCertificate :=
  { theorem_label := "theorem:demo"
    proof_object_hash := "proof-object:demo"
    checker_hash := "checker:lean4-demo"
    replay_hash := "replay:proof-demo"
    checker_declared := true
    checker_accepts := true
    policy_violation := false
    theorem_label_present := by decide
    proof_object_hash_present := by decide
    checker_hash_present := by decide
    replay_hash_present := by decide }

theorem demo_proof_certificate_checklist_present :
    proofChecklistDecision
        (checklistOfCertificate demoProofArtifactCertificate) =
      ProofArtifactDecision.Present := by
  exact accepted_certificate_checklist_present
    demoProofArtifactCertificate rfl rfl

theorem demo_proof_certificate_exact_repair :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
        (toDomainEvidence demoProofArtifactCertificate) =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  exact accepted_proof_certificate_exact_repair
    demoProofArtifactCertificate rfl rfl rfl

theorem demo_proof_certificate_promotes :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.ProofCarrying
            (toDomainEvidence demoProofArtifactCertificate))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact accepted_proof_certificate_promotes
    demoProofArtifactCertificate rfl rfl rfl

def missingCheckerProofChecklist : ProofArtifactChecklist :=
  { proof_object_hash := true
    checker_hash := true
    replay_hash := true
    theorem_label := true
    checker_declared := true
    checker_accepts := false }

theorem missing_checker_acceptance_checklist_blocks :
    proofChecklistDecision missingCheckerProofChecklist =
      ProofArtifactDecision.Missing := by
  exact missing_checker_acceptance_blocks missingCheckerProofChecklist rfl

end Paper022.ProofCarryingArtifactCertificate
