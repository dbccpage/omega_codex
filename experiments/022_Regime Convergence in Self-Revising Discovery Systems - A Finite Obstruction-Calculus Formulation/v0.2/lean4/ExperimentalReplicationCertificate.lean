import Paper022.DomainTerminalizerPolicies

namespace Paper022.ExperimentalReplicationCertificate

inductive ExperimentalEvidenceDecision
| Present
| Missing
deriving DecidableEq

-- Boolean preflight for experimental evidence. An experimental result needs a
-- declared protocol, data, replay, and an actual replicated result before it
-- can be consumed as a stabilized survivor.
structure ExperimentalEvidenceChecklist where
  experiment_id : Bool
  protocol_hash : Bool
  dataset_hash : Bool
  replay_hash : Bool
  result_hash : Bool
  replication_protocol : Bool
  replicated : Bool

def experimentalChecklistComplete
    (checklist : ExperimentalEvidenceChecklist) : Bool :=
  checklist.experiment_id &&
    checklist.protocol_hash &&
    checklist.dataset_hash &&
    checklist.replay_hash &&
    checklist.result_hash &&
    checklist.replication_protocol &&
    checklist.replicated

def experimentalChecklistDecision
    (checklist : ExperimentalEvidenceChecklist) :
    ExperimentalEvidenceDecision :=
  if experimentalChecklistComplete checklist then
    ExperimentalEvidenceDecision.Present
  else
    ExperimentalEvidenceDecision.Missing

theorem experimental_checklist_present_requires_all
    (checklist : ExperimentalEvidenceChecklist)
    (h :
      experimentalChecklistDecision checklist =
        ExperimentalEvidenceDecision.Present) :
    And (checklist.experiment_id = true)
      (And (checklist.protocol_hash = true)
      (And (checklist.dataset_hash = true)
      (And (checklist.replay_hash = true)
      (And (checklist.result_hash = true)
      (And (checklist.replication_protocol = true)
        (checklist.replicated = true)))))) := by
  cases checklist with
  | mk experiment protocol dataset replay result hasProtocol replicated =>
      cases experiment <;>
        cases protocol <;>
        cases dataset <;>
        cases replay <;>
        cases result <;>
        cases hasProtocol <;>
        cases replicated <;>
        simp [experimentalChecklistDecision,
          experimentalChecklistComplete] at *

theorem complete_experimental_checklist_present
    (checklist : ExperimentalEvidenceChecklist)
    (hExperiment : checklist.experiment_id = true)
    (hProtocolHash : checklist.protocol_hash = true)
    (hDataset : checklist.dataset_hash = true)
    (hReplay : checklist.replay_hash = true)
    (hResult : checklist.result_hash = true)
    (hProtocol : checklist.replication_protocol = true)
    (hReplicated : checklist.replicated = true) :
    experimentalChecklistDecision checklist =
      ExperimentalEvidenceDecision.Present := by
  cases checklist
  simp at hExperiment hProtocolHash hDataset hReplay hResult hProtocol hReplicated
  simp [experimentalChecklistDecision, experimentalChecklistComplete,
    hExperiment, hProtocolHash, hDataset, hReplay, hResult, hProtocol,
    hReplicated]

theorem missing_protocol_blocks_experimental_checklist
    (checklist : ExperimentalEvidenceChecklist)
    (h : checklist.replication_protocol = false) :
    experimentalChecklistDecision checklist =
      ExperimentalEvidenceDecision.Missing := by
  cases checklist
  simp at h
  simp [experimentalChecklistDecision, experimentalChecklistComplete, h]

theorem missing_replication_blocks_experimental_checklist
    (checklist : ExperimentalEvidenceChecklist)
    (h : checklist.replicated = false) :
    experimentalChecklistDecision checklist =
      ExperimentalEvidenceDecision.Missing := by
  cases checklist
  simp at h
  simp [experimentalChecklistDecision, experimentalChecklistComplete, h]

-- Production-facing experimental replication certificate. The hashes are
-- abstract strings in Lean, but each must be nonempty.
structure ExperimentalCertificate where
  experiment_id : String
  protocol_hash : String
  dataset_hash : String
  replay_hash : String
  result_hash : String
  replication_protocol : Bool
  replicated : Bool
  policy_violation : Bool
  experiment_id_present : Not (experiment_id = "")
  protocol_hash_present : Not (protocol_hash = "")
  dataset_hash_present : Not (dataset_hash = "")
  replay_hash_present : Not (replay_hash = "")
  result_hash_present : Not (result_hash = "")

theorem certificate_has_experiment_id
    (cert : ExperimentalCertificate) :
    Not (cert.experiment_id = "") :=
  cert.experiment_id_present

theorem certificate_has_protocol_hash
    (cert : ExperimentalCertificate) :
    Not (cert.protocol_hash = "") :=
  cert.protocol_hash_present

theorem certificate_has_dataset_hash
    (cert : ExperimentalCertificate) :
    Not (cert.dataset_hash = "") :=
  cert.dataset_hash_present

theorem certificate_has_replay_hash
    (cert : ExperimentalCertificate) :
    Not (cert.replay_hash = "") :=
  cert.replay_hash_present

theorem certificate_has_result_hash
    (cert : ExperimentalCertificate) :
    Not (cert.result_hash = "") :=
  cert.result_hash_present

def checklistOfCertificate
    (cert : ExperimentalCertificate) :
    ExperimentalEvidenceChecklist :=
  { experiment_id := true
    protocol_hash := true
    dataset_hash := true
    replay_hash := true
    result_hash := true
    replication_protocol := cert.replication_protocol
    replicated := cert.replicated }

theorem replicated_certificate_checklist_present
    (cert : ExperimentalCertificate)
    (hProtocol : cert.replication_protocol = true)
    (hReplicated : cert.replicated = true) :
    experimentalChecklistDecision (checklistOfCertificate cert) =
      ExperimentalEvidenceDecision.Present := by
  simp [experimentalChecklistDecision, experimentalChecklistComplete,
    checklistOfCertificate, hProtocol, hReplicated]

def toDomainEvidence
    (cert : ExperimentalCertificate) :
    DomainTerminalizerPolicies.DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := cert.policy_violation
    finite_certificate := true
    certificate_verified := true
    checker_declared := false
    checker_accepts := false
    replication_protocol := cert.replication_protocol
    replicated := cert.replicated }

theorem replicated_experimental_certificate_stabilized
    (cert : ExperimentalCertificate)
    (hPolicy : cert.policy_violation = false)
    (hProtocol : cert.replication_protocol = true)
    (hReplicated : cert.replicated = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.StabilizedSurvivor := by
  exact DomainTerminalizerPolicies.experimental_replicated_stabilized
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence, hProtocol])
    (by simp [toDomainEvidence, hReplicated])

theorem policy_violation_experimental_certificate_refused
    (cert : ExperimentalCertificate)
    (hPolicy : cert.policy_violation = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.policy_violation_refuses
    DomainTerminalizerPolicies.ArtifactDomain.Experimental
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])

theorem unreplicated_experimental_certificate_open
    (cert : ExperimentalCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReplicated : cert.replicated = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  exact DomainTerminalizerPolicies.experimental_unreplicated_open
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence, hReplicated])

theorem missing_protocol_experimental_certificate_open
    (cert : ExperimentalCertificate)
    (hPolicy : cert.policy_violation = false)
    (hProtocol : cert.replication_protocol = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  cases hReplicated : cert.replicated
  case false =>
    exact unreplicated_experimental_certificate_open cert hPolicy hReplicated
  case true =>
    simp [DomainTerminalizerPolicies.terminalizeDomain,
      DomainTerminalizerPolicies.boundaryStatus,
      DomainTerminalizerPolicies.experimentalPolicy,
      toDomainEvidence, hPolicy, hProtocol, hReplicated]

theorem replicated_experimental_certificate_promotes
    (cert : ExperimentalCertificate)
    (hPolicy : cert.policy_violation = false)
    (hProtocol : cert.replication_protocol = true)
    (hReplicated : cert.replicated = true) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Experimental
            (toDomainEvidence cert))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  rw [replicated_experimental_certificate_stabilized cert hPolicy hProtocol
    hReplicated]
  rfl

def demoExperimentalCertificate : ExperimentalCertificate :=
  { experiment_id := "experiment:demo"
    protocol_hash := "protocol:demo"
    dataset_hash := "dataset:experiment-demo"
    replay_hash := "replay:experiment-demo"
    result_hash := "result:experiment-demo"
    replication_protocol := true
    replicated := true
    policy_violation := false
    experiment_id_present := by decide
    protocol_hash_present := by decide
    dataset_hash_present := by decide
    replay_hash_present := by decide
    result_hash_present := by decide }

theorem demo_experimental_checklist_present :
    experimentalChecklistDecision
        (checklistOfCertificate demoExperimentalCertificate) =
      ExperimentalEvidenceDecision.Present := by
  exact replicated_certificate_checklist_present
    demoExperimentalCertificate rfl rfl

theorem demo_experimental_certificate_stabilized :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Experimental
        (toDomainEvidence demoExperimentalCertificate) =
      TerminalizedPromotion.TerminalStatus.StabilizedSurvivor := by
  exact replicated_experimental_certificate_stabilized
    demoExperimentalCertificate rfl rfl rfl

theorem demo_experimental_certificate_promotes :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Experimental
            (toDomainEvidence demoExperimentalCertificate))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact replicated_experimental_certificate_promotes
    demoExperimentalCertificate rfl rfl rfl

def missingReplicationChecklist : ExperimentalEvidenceChecklist :=
  { experiment_id := true
    protocol_hash := true
    dataset_hash := true
    replay_hash := true
    result_hash := true
    replication_protocol := true
    replicated := false }

theorem missing_replication_checklist_blocks :
    experimentalChecklistDecision missingReplicationChecklist =
      ExperimentalEvidenceDecision.Missing := by
  exact missing_replication_blocks_experimental_checklist
    missingReplicationChecklist rfl

end Paper022.ExperimentalReplicationCertificate
