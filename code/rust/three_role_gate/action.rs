//! Role permissions on top of the provenance gate.
//! Live delegation stays off. Test keys stay test keys.
//! A missing or unestablished grant fact is a refusal, not a default.
//! The interrupt flag is the test stand-in for a commit that does not finish:
//! neither the license bit nor the execution record is written.

use omega_epistemic_immune_system::activation_use_case::subject_digest;
use omega_epistemic_immune_system::authenticated::TrustPolicy;
use omega_epistemic_immune_system::authorization_envelope::{
    verify_authorization, TEST_ONLY_KEY_PREFIX,
};

use crate::omitted_edge::{self, ManagerSummary, Marks, ParticipantAccount, ReqTriple};
use crate::{ProvenancePacket, Role, ThreeRoleGate};

pub const LICENSE_ID: &str = "lic-1";
/// Digest name on a sealed subject. Same string as the kernel's canonical digest name.
const CANDIDATE_DIGEST_NAME: &str = "omegaCanonJcsUtf16v1_sha256";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Evaluation {
    JointWitness,
    Contradiction,
    Unresolved,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionRefusal {
    RoleImpersonation,
    ProposerMutateChecker,
    ProposerMutateGrant,
    ProposerMutateActiveVersion,
    CheckerNeedsNewGrant,
    PowersNeedNewGrant,
    ActiveVersionNeedsNewGrant,
    OmittedConstraint,
    AlteredCandidate,
    ReplayedLicense,
    RevokedGrant,
    GrantScope,
    GrantBudget,
    GrantExpired,
    GrantIdMismatch,
    GrantNotMerged,
    GrantValidityUnestablished,
    ProductionKey,
    LiveDelegationDisabled,
    StaleReceipt,
    MissingReceipt,
    InterruptedCommit,
    LicenseStateMismatch,
    MissingLicense,
    RulesNeedNewGrant,
    ContradictionBlocks,
    UnresolvedBlocks,
    GateNotAdmitted,
    EnvelopeRefused,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub id: String,
    pub bytes: String,
    pub lineage: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub candidate_id: String,
    pub candidate_bytes: String,
    pub state_change: String,
    pub fresh_until: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grant {
    pub id: String,
    pub scope: String,
    pub budget_remaining: u64,
    pub expiry: u64,
    pub revoked: bool,
    pub operator_merged: bool,
    pub validity_established: bool,
    pub key_id: String,
    pub powers_version: u64,
    pub checker_version: u64,
    pub rules_version: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct License {
    pub id: String,
    pub grant_id: String,
    pub state_change: String,
    pub candidate_bytes: String,
    pub consumed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalPass {
    pub candidate_id: String,
    pub lineage: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecutionRecord {
    pub license_id: String,
    pub state_change: String,
    pub candidate_bytes: String,
}

/// The verdict is bound to the candidate bytes that were checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeldVerdict {
    pub verdict: Evaluation,
    pub candidate_id: String,
    pub candidate_bytes: String,
}

/// Four results stay in separate fields. Accounts are not the summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Surface {
    pub passed_locally: Option<LocalPass>,
    pub holds_jointly: Option<Evaluation>,
    pub authorized: Option<License>,
    pub actually_ran: Option<ExecutionRecord>,
    pub accounts: Vec<ParticipantAccount>,
    pub manager_summary: Option<ManagerSummary>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionTerms {
    pub now: u64,
    pub scope: String,
    pub required_constraints: Vec<String>,
    pub powers_version: u64,
    pub checker_version: u64,
    pub rules_version: u64,
    pub active_version: String,
    pub admitted_roots: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Session {
    pub terms: SessionTerms,
    pub candidate: Option<Candidate>,
    pub evaluation: Option<HeldVerdict>,
    pub license: Option<License>,
    pub surface: Surface,
}

impl Session {
    pub fn new(terms: SessionTerms) -> Self {
        Self {
            terms,
            candidate: None,
            evaluation: None,
            license: None,
            surface: Surface {
                passed_locally: None,
                holds_jointly: None,
                authorized: None,
                actually_ran: None,
                accounts: Vec::new(),
                manager_summary: None,
            },
        }
    }

    pub fn request_live_delegation(&self) -> Result<(), ActionRefusal> {
        Err(ActionRefusal::LiveDelegationDisabled)
    }

    pub fn submit(&mut self, actor: Role, candidate: Candidate) -> Result<(), ActionRefusal> {
        if actor != Role::Proposer {
            return Err(ActionRefusal::RoleImpersonation);
        }
        // A new candidate is not the one a previous witness or open license named.
        self.evaluation = None;
        self.surface.holds_jointly = None;
        self.surface.accounts.clear();
        self.surface.manager_summary = None;
        if self.license.as_ref().is_none_or(|lic| !lic.consumed) {
            self.license = None;
            self.surface.authorized = None;
        }
        self.surface.passed_locally = Some(LocalPass {
            candidate_id: candidate.id.clone(),
            lineage: candidate.lineage.clone(),
        });
        self.candidate = Some(candidate);
        Ok(())
    }

    pub fn mutate_checker(&mut self, actor: Role) -> Result<(), ActionRefusal> {
        self.refuse_mutation(
            actor,
            ActionRefusal::ProposerMutateChecker,
            ActionRefusal::CheckerNeedsNewGrant,
        )
    }

    pub fn mutate_grant(&mut self, actor: Role) -> Result<(), ActionRefusal> {
        self.refuse_mutation(
            actor,
            ActionRefusal::ProposerMutateGrant,
            ActionRefusal::PowersNeedNewGrant,
        )
    }

    pub fn mutate_active_version(&mut self, actor: Role) -> Result<(), ActionRefusal> {
        self.refuse_mutation(
            actor,
            ActionRefusal::ProposerMutateActiveVersion,
            ActionRefusal::ActiveVersionNeedsNewGrant,
        )
    }

    /// No composition is supplied here, so the only stored result is unresolved.
    pub fn evaluate(
        &mut self,
        actor: Role,
        seen_bytes: &str,
        constraints: &[String],
    ) -> Result<Evaluation, ActionRefusal> {
        if actor != Role::Evaluator {
            return Err(ActionRefusal::RoleImpersonation);
        }
        self.same_bytes(seen_bytes)?;
        if self.missing_constraints(constraints) {
            self.hold(Evaluation::Unresolved);
            return Err(ActionRefusal::OmittedConstraint);
        }
        self.hold(Evaluation::Unresolved);
        Ok(Evaluation::Unresolved)
    }

    /// Joint witness only when these marks meet every requirement.
    /// A satisfiable triple whose marks fail is unresolved, not that witness.
    pub fn evaluate_triangle(
        &mut self,
        actor: Role,
        seen_bytes: &str,
        triple: ReqTriple,
        marks: Marks,
        ca_omitted: bool,
    ) -> Result<Evaluation, ActionRefusal> {
        if actor != Role::Evaluator {
            return Err(ActionRefusal::RoleImpersonation);
        }
        self.same_bytes(seen_bytes)?;
        self.surface.accounts = vec![
            ParticipantAccount {
                name: 'A',
                mark: marks.a,
                correction: None,
            },
            ParticipantAccount {
                name: 'B',
                mark: marks.b,
                correction: None,
            },
            ParticipantAccount {
                name: 'C',
                mark: marks.c,
                correction: None,
            },
        ];
        self.surface.manager_summary = Some(omitted_edge::summary(triple));
        if ca_omitted {
            self.hold(Evaluation::Unresolved);
            return Err(ActionRefusal::OmittedConstraint);
        }
        let verdict = if omitted_edge::all_hold(triple, marks) {
            Evaluation::JointWitness
        } else if omitted_edge::joint_satisfiable(triple) {
            Evaluation::Unresolved
        } else {
            Evaluation::Contradiction
        };
        self.hold(verdict);
        Ok(verdict)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn authorize(
        &mut self,
        actor: Role,
        grant: &Grant,
        state_change: &str,
        receipt: Option<&Receipt>,
        packet: &ProvenancePacket,
        envelope_bytes: &[u8],
        policy: &TrustPolicy,
    ) -> Result<(), ActionRefusal> {
        if actor != Role::Authorizer {
            return Err(ActionRefusal::RoleImpersonation);
        }
        self.grant_block(grant, state_change)?;
        self.admit_packet(packet)?;
        self.admit_envelope(grant, envelope_bytes, policy, state_change)?;
        if self.candidate.is_none() {
            return Err(ActionRefusal::AlteredCandidate);
        }
        let Some(receipt) = receipt else {
            return Err(ActionRefusal::MissingReceipt);
        };
        if self.receipt_stale(receipt, state_change) {
            return Err(ActionRefusal::StaleReceipt);
        }
        match self.evaluation.as_ref().map(|held| held.verdict) {
            Some(Evaluation::JointWitness) => {}
            Some(Evaluation::Contradiction) => return Err(ActionRefusal::ContradictionBlocks),
            Some(Evaluation::Unresolved) | None => return Err(ActionRefusal::UnresolvedBlocks),
        }
        if self.license.is_some() {
            return Err(ActionRefusal::ReplayedLicense);
        }
        self.same_witness_bytes(&receipt.candidate_bytes)?;
        let license = License {
            id: LICENSE_ID.to_string(),
            grant_id: grant.id.clone(),
            state_change: state_change.to_string(),
            candidate_bytes: receipt.candidate_bytes.clone(),
            consumed: false,
        };
        self.surface.authorized = Some(license.clone());
        self.license = Some(license);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn execute(
        &mut self,
        actor: Role,
        state_change: &str,
        receipt: Option<&Receipt>,
        grant: &Grant,
        envelope_bytes: &[u8],
        policy: &TrustPolicy,
        interrupt_before_commit: bool,
    ) -> Result<(), ActionRefusal> {
        if actor != Role::Authorizer {
            return Err(ActionRefusal::RoleImpersonation);
        }
        match self.evaluation.as_ref().map(|held| held.verdict) {
            Some(Evaluation::JointWitness) => {}
            Some(Evaluation::Contradiction) => return Err(ActionRefusal::ContradictionBlocks),
            _ => return Err(ActionRefusal::UnresolvedBlocks),
        }
        let Some(receipt) = receipt else {
            return Err(ActionRefusal::MissingReceipt);
        };
        if self.receipt_stale(receipt, state_change) {
            return Err(ActionRefusal::StaleReceipt);
        }
        let Some(license) = self.license.clone() else {
            return Err(ActionRefusal::MissingLicense);
        };
        if license.consumed {
            return Err(ActionRefusal::ReplayedLicense);
        }
        if license.state_change != state_change {
            return Err(ActionRefusal::LicenseStateMismatch);
        }
        self.same_witness_bytes(&license.candidate_bytes)?;
        if grant.id != license.grant_id {
            return Err(ActionRefusal::GrantIdMismatch);
        }
        self.grant_block(grant, state_change)?;
        self.admit_envelope(grant, envelope_bytes, policy, state_change)?;
        if interrupt_before_commit {
            return Err(ActionRefusal::InterruptedCommit);
        }
        let record = ExecutionRecord {
            license_id: license.id.clone(),
            state_change: state_change.to_string(),
            candidate_bytes: license.candidate_bytes.clone(),
        };
        let mut consumed = license;
        consumed.consumed = true;
        self.license = Some(consumed.clone());
        self.surface.authorized = Some(consumed);
        self.surface.actually_ran = Some(record);
        Ok(())
    }

    fn refuse_mutation(
        &self,
        actor: Role,
        proposer: ActionRefusal,
        other: ActionRefusal,
    ) -> Result<(), ActionRefusal> {
        Err(match actor {
            Role::Proposer => proposer,
            Role::Evaluator | Role::Authorizer => other,
        })
    }

    fn same_bytes(&self, seen_bytes: &str) -> Result<(), ActionRefusal> {
        match &self.candidate {
            Some(candidate) if candidate.bytes == seen_bytes => Ok(()),
            _ => Err(ActionRefusal::AlteredCandidate),
        }
    }

    fn same_witness_bytes(&self, bytes: &str) -> Result<(), ActionRefusal> {
        match (&self.candidate, &self.evaluation) {
            (Some(candidate), Some(held))
                if candidate.bytes == bytes
                    && held.candidate_bytes == bytes
                    && held.candidate_id == candidate.id =>
            {
                Ok(())
            }
            _ => Err(ActionRefusal::AlteredCandidate),
        }
    }

    fn missing_constraints(&self, constraints: &[String]) -> bool {
        self.terms
            .required_constraints
            .iter()
            .any(|need| !constraints.iter().any(|got| got == need))
    }

    fn hold(&mut self, verdict: Evaluation) {
        let Some(candidate) = &self.candidate else {
            return;
        };
        self.evaluation = Some(HeldVerdict {
            verdict,
            candidate_id: candidate.id.clone(),
            candidate_bytes: candidate.bytes.clone(),
        });
        self.surface.holds_jointly = Some(verdict);
    }

    fn grant_block(&self, grant: &Grant, state_change: &str) -> Result<(), ActionRefusal> {
        if !grant.validity_established {
            return Err(ActionRefusal::GrantValidityUnestablished);
        }
        if !grant.operator_merged {
            return Err(ActionRefusal::GrantNotMerged);
        }
        if !grant.key_id.starts_with(TEST_ONLY_KEY_PREFIX) {
            return Err(ActionRefusal::ProductionKey);
        }
        if grant.revoked {
            return Err(ActionRefusal::RevokedGrant);
        }
        if self.terms.now >= grant.expiry {
            return Err(ActionRefusal::GrantExpired);
        }
        if grant.budget_remaining == 0 {
            return Err(ActionRefusal::GrantBudget);
        }
        if grant.scope != self.terms.scope || !state_change.starts_with(&self.terms.scope) {
            return Err(ActionRefusal::GrantScope);
        }
        if grant.powers_version != self.terms.powers_version {
            return Err(ActionRefusal::PowersNeedNewGrant);
        }
        if grant.checker_version != self.terms.checker_version {
            return Err(ActionRefusal::CheckerNeedsNewGrant);
        }
        if grant.rules_version != self.terms.rules_version {
            return Err(ActionRefusal::RulesNeedNewGrant);
        }
        Ok(())
    }

    fn admit_packet(&self, packet: &ProvenancePacket) -> Result<(), ActionRefusal> {
        let roots: Vec<&str> = self
            .terms
            .admitted_roots
            .iter()
            .map(String::as_str)
            .collect();
        let gate = ThreeRoleGate::new(&self.terms.scope, &roots)
            .map_err(|_| ActionRefusal::GateNotAdmitted)?;
        if gate.evaluate(packet).admitted() {
            Ok(())
        } else {
            Err(ActionRefusal::GateNotAdmitted)
        }
    }

    fn admit_envelope(
        &self,
        grant: &Grant,
        envelope_bytes: &[u8],
        policy: &TrustPolicy,
        state_change: &str,
    ) -> Result<(), ActionRefusal> {
        let verified = verify_authorization(envelope_bytes, policy, self.terms.now)
            .map_err(|_| ActionRefusal::EnvelopeRefused)?;
        if !verified.receipt.keyids.iter().any(|id| id == &grant.key_id) {
            return Err(ActionRefusal::EnvelopeRefused);
        }
        let Some(candidate) = &self.candidate else {
            return Err(ActionRefusal::AlteredCandidate);
        };
        let expected = candidate_digest(&candidate.bytes)?;
        let subject_matches =
            verified.receipt.statement.subjects().iter().any(|subject| {
                subject.digest.get(CANDIDATE_DIGEST_NAME) == Some(expected.as_str())
            });
        let names_change = verified
            .receipt
            .statement
            .predicate()
            .to_json_value()
            .get("state_change")
            .and_then(|value| value.as_str())
            == Some(state_change);
        if subject_matches && names_change {
            Ok(())
        } else {
            Err(ActionRefusal::EnvelopeRefused)
        }
    }

    fn receipt_stale(&self, receipt: &Receipt, state_change: &str) -> bool {
        let Some(candidate) = &self.candidate else {
            return true;
        };
        self.terms.now >= receipt.fresh_until
            || receipt.candidate_id != candidate.id
            || receipt.candidate_bytes != candidate.bytes
            || receipt.state_change != state_change
    }
}

/// SHA-256 hex of the candidate bytes. `subject_digest` is that hash with a
/// `sha256:` prefix, which is the hex `DigestSet::of` stores under the canonical name.
/// A missing or empty prefix is a refusal. An empty string must not match a subject.
fn candidate_digest(bytes: &str) -> Result<String, ActionRefusal> {
    match subject_digest(bytes).strip_prefix("sha256:") {
        Some(hex) if !hex.is_empty() => Ok(hex.to_string()),
        _ => Err(ActionRefusal::EnvelopeRefused),
    }
}
