import Paper022.DomainTerminalizerPolicies

namespace Paper022.LicensedLiftCertificate

inductive LiftEvidenceDecision
| Present
| Missing
deriving DecidableEq

-- Boolean preflight for a licensed lift. A proposed new operator/carrier needs
-- explicit provenance, replay, residual reduction, and closure preservation.
structure LiftEvidenceChecklist where
  source_residual_hash : Bool
  target_carrier_hash : Bool
  operator_hash : Bool
  replay_hash : Bool
  closure_check_hash : Bool
  residual_reduced : Bool
  closure_preserved : Bool

def liftChecklistComplete (checklist : LiftEvidenceChecklist) : Bool :=
  checklist.source_residual_hash &&
    checklist.target_carrier_hash &&
    checklist.operator_hash &&
    checklist.replay_hash &&
    checklist.closure_check_hash &&
    checklist.residual_reduced &&
    checklist.closure_preserved

def liftChecklistDecision (checklist : LiftEvidenceChecklist) :
    LiftEvidenceDecision :=
  if liftChecklistComplete checklist then
    LiftEvidenceDecision.Present
  else
    LiftEvidenceDecision.Missing

theorem lift_checklist_present_requires_all
    (checklist : LiftEvidenceChecklist)
    (h : liftChecklistDecision checklist = LiftEvidenceDecision.Present) :
    And (checklist.source_residual_hash = true)
      (And (checklist.target_carrier_hash = true)
      (And (checklist.operator_hash = true)
      (And (checklist.replay_hash = true)
      (And (checklist.closure_check_hash = true)
      (And (checklist.residual_reduced = true)
        (checklist.closure_preserved = true)))))) := by
  cases checklist with
  | mk source target operator replay closure reduced preserved =>
      cases source <;>
        cases target <;>
        cases operator <;>
        cases replay <;>
        cases closure <;>
        cases reduced <;>
        cases preserved <;>
        simp [liftChecklistDecision, liftChecklistComplete] at *

theorem complete_lift_checklist_present
    (checklist : LiftEvidenceChecklist)
    (hSource : checklist.source_residual_hash = true)
    (hTarget : checklist.target_carrier_hash = true)
    (hOperator : checklist.operator_hash = true)
    (hReplay : checklist.replay_hash = true)
    (hClosureHash : checklist.closure_check_hash = true)
    (hReduced : checklist.residual_reduced = true)
    (hPreserved : checklist.closure_preserved = true) :
    liftChecklistDecision checklist = LiftEvidenceDecision.Present := by
  cases checklist
  simp at hSource hTarget hOperator hReplay hClosureHash hReduced hPreserved
  simp [liftChecklistDecision, liftChecklistComplete, hSource, hTarget,
    hOperator, hReplay, hClosureHash, hReduced, hPreserved]

theorem missing_replay_blocks_lift_checklist
    (checklist : LiftEvidenceChecklist)
    (h : checklist.replay_hash = false) :
    liftChecklistDecision checklist = LiftEvidenceDecision.Missing := by
  cases checklist
  simp at h
  simp [liftChecklistDecision, liftChecklistComplete, h]

theorem missing_residual_reduction_blocks_lift_checklist
    (checklist : LiftEvidenceChecklist)
    (h : checklist.residual_reduced = false) :
    liftChecklistDecision checklist = LiftEvidenceDecision.Missing := by
  cases checklist
  simp at h
  simp [liftChecklistDecision, liftChecklistComplete, h]

theorem missing_closure_preservation_blocks_lift_checklist
    (checklist : LiftEvidenceChecklist)
    (h : checklist.closure_preserved = false) :
    liftChecklistDecision checklist = LiftEvidenceDecision.Missing := by
  cases checklist
  simp at h
  simp [liftChecklistDecision, liftChecklistComplete, h]

structure LiftCertificate where
  source_residual_hash : String
  target_carrier_hash : String
  operator_hash : String
  replay_hash : String
  closure_check_hash : String
  residual_reduced : Bool
  replay_checked : Bool
  closure_preserved : Bool
  policy_violation : Bool
  source_residual_hash_present : Not (source_residual_hash = "")
  target_carrier_hash_present : Not (target_carrier_hash = "")
  operator_hash_present : Not (operator_hash = "")
  replay_hash_present : Not (replay_hash = "")
  closure_check_hash_present : Not (closure_check_hash = "")

theorem certificate_has_source_residual_hash
    (cert : LiftCertificate) :
    Not (cert.source_residual_hash = "") :=
  cert.source_residual_hash_present

theorem certificate_has_target_carrier_hash
    (cert : LiftCertificate) :
    Not (cert.target_carrier_hash = "") :=
  cert.target_carrier_hash_present

theorem certificate_has_operator_hash
    (cert : LiftCertificate) :
    Not (cert.operator_hash = "") :=
  cert.operator_hash_present

theorem certificate_has_replay_hash
    (cert : LiftCertificate) :
    Not (cert.replay_hash = "") :=
  cert.replay_hash_present

theorem certificate_has_closure_check_hash
    (cert : LiftCertificate) :
    Not (cert.closure_check_hash = "") :=
  cert.closure_check_hash_present

def liftReady (cert : LiftCertificate) : Bool :=
  cert.residual_reduced && cert.replay_checked && cert.closure_preserved

theorem lift_ready_requires_all
    (cert : LiftCertificate)
    (h : liftReady cert = true) :
    And (cert.residual_reduced = true)
      (And (cert.replay_checked = true)
        (cert.closure_preserved = true)) := by
  cases cert with
  | mk source target operator replay closure reduced replayed preserved policy
      sourcePresent targetPresent operatorPresent replayPresent closurePresent =>
      cases reduced <;>
        cases replayed <;>
        cases preserved <;>
        simp [liftReady] at *

theorem lift_ready_when_reduced_replayed_preserved
    (cert : LiftCertificate)
    (hReduced : cert.residual_reduced = true)
    (hReplay : cert.replay_checked = true)
    (hClosure : cert.closure_preserved = true) :
    liftReady cert = true := by
  cases cert
  simp at hReduced hReplay hClosure
  simp [liftReady, hReduced, hReplay, hClosure]

def checklistOfCertificate (cert : LiftCertificate) :
    LiftEvidenceChecklist :=
  { source_residual_hash := true
    target_carrier_hash := true
    operator_hash := true
    replay_hash := true
    closure_check_hash := true
    residual_reduced := cert.residual_reduced
    closure_preserved := cert.closure_preserved && cert.replay_checked }

theorem ready_lift_checklist_present
    (cert : LiftCertificate)
    (hReduced : cert.residual_reduced = true)
    (hReplay : cert.replay_checked = true)
    (hClosure : cert.closure_preserved = true) :
    liftChecklistDecision (checklistOfCertificate cert) =
      LiftEvidenceDecision.Present := by
  simp [liftChecklistDecision, liftChecklistComplete, checklistOfCertificate,
    hReduced, hReplay, hClosure]

def toDomainEvidence
    (cert : LiftCertificate) :
    DomainTerminalizerPolicies.DomainEvidence :=
  { rule_exists := true
    budget_exhausted := false
    policy_violation := cert.policy_violation
    finite_certificate := liftReady cert
    certificate_verified := liftReady cert
    checker_declared := false
    checker_accepts := false
    replication_protocol := false
    replicated := false }

theorem ready_lift_certificate_licensed_lift
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReduced : cert.residual_reduced = true)
    (hReplay : cert.replay_checked = true)
    (hClosure : cert.closure_preserved = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.LicensedLift := by
  exact DomainTerminalizerPolicies.generic_certificate_licensed_lift
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])
    (by simp [toDomainEvidence])
    (by simp [toDomainEvidence])
    (by
      simp [toDomainEvidence, liftReady, hReduced, hReplay, hClosure])

theorem policy_violation_lift_certificate_refused
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = true) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.Refused := by
  exact DomainTerminalizerPolicies.policy_violation_refuses
    DomainTerminalizerPolicies.ArtifactDomain.Generic
    (toDomainEvidence cert)
    (by simp [toDomainEvidence, hPolicy])

theorem missing_replay_lift_certificate_open
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReplay : cert.replay_checked = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  cases hReduced : cert.residual_reduced <;>
    cases hClosure : cert.closure_preserved <;>
    simp [DomainTerminalizerPolicies.terminalizeDomain,
      DomainTerminalizerPolicies.boundaryStatus,
      DomainTerminalizerPolicies.genericPolicy,
      toDomainEvidence, liftReady, hPolicy, hReplay, hReduced, hClosure]

theorem missing_residual_reduction_lift_certificate_open
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReduced : cert.residual_reduced = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  cases hReplay : cert.replay_checked <;>
    cases hClosure : cert.closure_preserved <;>
    simp [DomainTerminalizerPolicies.terminalizeDomain,
      DomainTerminalizerPolicies.boundaryStatus,
      DomainTerminalizerPolicies.genericPolicy,
      toDomainEvidence, liftReady, hPolicy, hReplay, hReduced, hClosure]

theorem missing_closure_preservation_lift_certificate_open
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = false)
    (hClosure : cert.closure_preserved = false) :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence cert) =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  cases hReplay : cert.replay_checked <;>
    cases hReduced : cert.residual_reduced <;>
    simp [DomainTerminalizerPolicies.terminalizeDomain,
      DomainTerminalizerPolicies.boundaryStatus,
      DomainTerminalizerPolicies.genericPolicy,
      toDomainEvidence, liftReady, hPolicy, hReplay, hReduced, hClosure]

theorem ready_lift_certificate_promotes
    (cert : LiftCertificate)
    (hPolicy : cert.policy_violation = false)
    (hReduced : cert.residual_reduced = true)
    (hReplay : cert.replay_checked = true)
    (hClosure : cert.closure_preserved = true) :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Generic
            (toDomainEvidence cert))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  rw [ready_lift_certificate_licensed_lift cert hPolicy hReduced hReplay
    hClosure]
  rfl

def demoLiftCertificate : LiftCertificate :=
  { source_residual_hash := "residual:demo"
    target_carrier_hash := "carrier:demo"
    operator_hash := "operator:demo"
    replay_hash := "replay:lift-demo"
    closure_check_hash := "closure:demo"
    residual_reduced := true
    replay_checked := true
    closure_preserved := true
    policy_violation := false
    source_residual_hash_present := by decide
    target_carrier_hash_present := by decide
    operator_hash_present := by decide
    replay_hash_present := by decide
    closure_check_hash_present := by decide }

theorem demo_lift_checklist_present :
    liftChecklistDecision (checklistOfCertificate demoLiftCertificate) =
      LiftEvidenceDecision.Present := by
  exact ready_lift_checklist_present demoLiftCertificate rfl rfl rfl

theorem demo_lift_certificate_licensed_lift :
    DomainTerminalizerPolicies.terminalizeDomain
        DomainTerminalizerPolicies.ArtifactDomain.Generic
        (toDomainEvidence demoLiftCertificate) =
      TerminalizedPromotion.TerminalStatus.LicensedLift := by
  exact ready_lift_certificate_licensed_lift
    demoLiftCertificate rfl rfl rfl rfl

theorem demo_lift_certificate_promotes :
    TerminalizedPromotion.promote { accepted := true }
        (some
          (DomainTerminalizerPolicies.terminalizeDomain
            DomainTerminalizerPolicies.ArtifactDomain.Generic
            (toDomainEvidence demoLiftCertificate))) =
      TerminalizedPromotion.PromotionDecision.Promote := by
  exact ready_lift_certificate_promotes demoLiftCertificate rfl rfl rfl rfl

def missingReplayLiftChecklist : LiftEvidenceChecklist :=
  { source_residual_hash := true
    target_carrier_hash := true
    operator_hash := true
    replay_hash := false
    closure_check_hash := true
    residual_reduced := true
    closure_preserved := true }

theorem missing_replay_lift_checklist_blocks :
    liftChecklistDecision missingReplayLiftChecklist =
      LiftEvidenceDecision.Missing := by
  exact missing_replay_blocks_lift_checklist missingReplayLiftChecklist rfl

end Paper022.LicensedLiftCertificate
