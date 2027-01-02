import Paper022.TerminalizedPromotion

namespace Paper022.DomainTerminalizerPolicies

abbrev TerminalStatus := TerminalizedPromotion.TerminalStatus

inductive ArtifactDomain
| Numerical
| ProofCarrying
| Experimental
| Generic
deriving DecidableEq

-- Domain-specific evidence consumed by the terminalizer policy.
structure DomainEvidence where
  rule_exists : Bool
  budget_exhausted : Bool
  policy_violation : Bool
  finite_certificate : Bool
  certificate_verified : Bool
  checker_declared : Bool
  checker_accepts : Bool
  replication_protocol : Bool
  replicated : Bool

def boundaryStatus (evidence : DomainEvidence) : Option TerminalStatus :=
  if evidence.policy_violation then
    some TerminalizedPromotion.TerminalStatus.Refused
  else if evidence.rule_exists = false then
    some TerminalizedPromotion.TerminalStatus.NoRule
  else if evidence.budget_exhausted then
    some TerminalizedPromotion.TerminalStatus.BudgetUnknown
  else
    none

def numericalPolicy (evidence : DomainEvidence) : TerminalStatus :=
  if evidence.finite_certificate && evidence.certificate_verified then
    TerminalizedPromotion.TerminalStatus.ExactRepair
  else
    TerminalizedPromotion.TerminalStatus.Refused

def proofCarryingPolicy (evidence : DomainEvidence) : TerminalStatus :=
  if evidence.checker_declared && evidence.checker_accepts then
    TerminalizedPromotion.TerminalStatus.ExactRepair
  else
    TerminalizedPromotion.TerminalStatus.Refused

def experimentalPolicy (evidence : DomainEvidence) : TerminalStatus :=
  if evidence.replication_protocol && evidence.replicated then
    TerminalizedPromotion.TerminalStatus.StabilizedSurvivor
  else
    TerminalizedPromotion.TerminalStatus.OpenObstruction

def genericPolicy (evidence : DomainEvidence) : TerminalStatus :=
  if evidence.finite_certificate then
    TerminalizedPromotion.TerminalStatus.LicensedLift
  else
    TerminalizedPromotion.TerminalStatus.OpenObstruction

def terminalizeDomain
    (domain : ArtifactDomain)
    (evidence : DomainEvidence) : TerminalStatus :=
  match boundaryStatus evidence with
  | some status => status
  | none =>
      match domain with
      | ArtifactDomain.Numerical => numericalPolicy evidence
      | ArtifactDomain.ProofCarrying => proofCarryingPolicy evidence
      | ArtifactDomain.Experimental => experimentalPolicy evidence
      | ArtifactDomain.Generic => genericPolicy evidence

theorem policy_violation_refuses
    (domain : ArtifactDomain)
    (evidence : DomainEvidence)
    (h : evidence.policy_violation = true) :
    terminalizeDomain domain evidence = TerminalizedPromotion.TerminalStatus.Refused := by
  cases domain <;> simp [terminalizeDomain, boundaryStatus, h]

theorem missing_rule_returns_no_rule
    (domain : ArtifactDomain)
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = false) :
    terminalizeDomain domain evidence = TerminalizedPromotion.TerminalStatus.NoRule := by
  cases domain <;> simp [terminalizeDomain, boundaryStatus, hPolicy, hRule]

theorem budget_exhausted_returns_unknown
    (domain : ArtifactDomain)
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = true) :
    terminalizeDomain domain evidence = TerminalizedPromotion.TerminalStatus.BudgetUnknown := by
  cases domain <;>
    simp [terminalizeDomain, boundaryStatus, hPolicy, hRule, hBudget]

theorem numerical_verified_certificate_exact_repair
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hCert : evidence.finite_certificate = true)
    (hVerified : evidence.certificate_verified = true) :
    terminalizeDomain ArtifactDomain.Numerical evidence =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  simp [terminalizeDomain, boundaryStatus, numericalPolicy, hPolicy, hRule,
    hBudget, hCert, hVerified]

theorem numerical_missing_certificate_refused
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hCert : evidence.finite_certificate = false) :
    terminalizeDomain ArtifactDomain.Numerical evidence =
      TerminalizedPromotion.TerminalStatus.Refused := by
  simp [terminalizeDomain, boundaryStatus, numericalPolicy, hPolicy, hRule,
    hBudget, hCert]

theorem proof_checker_accepts_exact_repair
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hDeclared : evidence.checker_declared = true)
    (hAccepts : evidence.checker_accepts = true) :
    terminalizeDomain ArtifactDomain.ProofCarrying evidence =
      TerminalizedPromotion.TerminalStatus.ExactRepair := by
  simp [terminalizeDomain, boundaryStatus, proofCarryingPolicy, hPolicy, hRule,
    hBudget, hDeclared, hAccepts]

theorem proof_missing_checker_refused
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hDeclared : evidence.checker_declared = false) :
    terminalizeDomain ArtifactDomain.ProofCarrying evidence =
      TerminalizedPromotion.TerminalStatus.Refused := by
  simp [terminalizeDomain, boundaryStatus, proofCarryingPolicy, hPolicy, hRule,
    hBudget, hDeclared]

theorem experimental_replicated_stabilized
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hProtocol : evidence.replication_protocol = true)
    (hReplicated : evidence.replicated = true) :
    terminalizeDomain ArtifactDomain.Experimental evidence =
      TerminalizedPromotion.TerminalStatus.StabilizedSurvivor := by
  simp [terminalizeDomain, boundaryStatus, experimentalPolicy, hPolicy, hRule,
    hBudget, hProtocol, hReplicated]

theorem experimental_unreplicated_open
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hReplicated : evidence.replicated = false) :
    terminalizeDomain ArtifactDomain.Experimental evidence =
      TerminalizedPromotion.TerminalStatus.OpenObstruction := by
  simp [terminalizeDomain, boundaryStatus, experimentalPolicy, hPolicy, hRule,
    hBudget, hReplicated]

theorem generic_certificate_licensed_lift
    (evidence : DomainEvidence)
    (hPolicy : evidence.policy_violation = false)
    (hRule : evidence.rule_exists = true)
    (hBudget : evidence.budget_exhausted = false)
    (hCert : evidence.finite_certificate = true) :
    terminalizeDomain ArtifactDomain.Generic evidence =
      TerminalizedPromotion.TerminalStatus.LicensedLift := by
  simp [terminalizeDomain, boundaryStatus, genericPolicy, hPolicy, hRule,
    hBudget, hCert]

theorem domain_terminalizer_is_total
    (domain : ArtifactDomain)
    (evidence : DomainEvidence) :
    Exists fun status => terminalizeDomain domain evidence = status := by
  exact Exists.intro (terminalizeDomain domain evidence) rfl

end Paper022.DomainTerminalizerPolicies
