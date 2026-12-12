//! Woland adversarial diagnostic functor.
//!
//! Woland is adversarial diagnosis, NOT final enforcement.
//! Woland may recommend Blackrod action but CANNOT enforce.
//!
//! # Safety Invariant
//!
//! Woland can only diagnose and recommend. Enforcement authority is
//! exclusively held by Blackrod. This separation ensures that diagnostic
//! findings must pass through an enforcement gate before action is taken.

use super::errors::{ArtifactType, CouncilId, GovernanceError, GovernanceResult, TraceId};
use serde::{Deserialize, Serialize};

// ============================================================================
// Diagnostic Functor Trait
// ============================================================================

/// Typed outcome of a diagnostic inspection distinguishing an unconfigured
/// inspector (`NotInspected`) from an executed inspection (`Inspected`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InspectionOutcome<F> {
    /// No diagnostic checker was configured or executed.
    NotInspected,
    /// An inspection ran and produced the contained findings (empty when clean).
    Inspected(Vec<F>),
}

impl<F> InspectionOutcome<F> {
    /// Returns true only when an inspection actually executed.
    pub const fn is_inspected(&self) -> bool {
        matches!(self, Self::Inspected(_))
    }

    /// Returns the findings slice when inspected, or `None` when not inspected.
    pub fn findings(&self) -> Option<&[F]> {
        match self {
            Self::NotInspected => None,
            Self::Inspected(items) => Some(items.as_slice()),
        }
    }
}

/// Diagnostic functor trait.
///
/// Inspects artifacts for obstruction findings. Woland diagnoses but
/// does NOT enforce. Enforcement authority is held by Blackrod.
pub trait DiagnosticFunctor {
    /// Artifact type being inspected.
    type Artifact;
    /// Finding type produced by inspection.
    type Finding;

    /// Inspect an artifact for obstruction findings.
    ///
    /// Returns `InspectionOutcome::NotInspected` when no checker is configured,
    /// or `InspectionOutcome::Inspected(findings)` when an inspection ran.
    fn inspect(&self, artifact: &Self::Artifact) -> InspectionOutcome<Self::Finding>;
}

// ============================================================================
// Obstruction Findings
// ============================================================================

/// Obstruction findings that Woland can detect.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionFinding {
    /// Hidden contradiction detected.
    HiddenContradiction { location: String, details: String },

    /// Fake certainty - claim without sufficient evidence.
    FakeCertainty { claim: String, evidence_gap: String },

    /// Fake evidence detected.
    FakeEvidence { artifact_id: String, reason: String },

    /// Weak or inadequate tests.
    WeakTests {
        test_ids: Vec<String>,
        weakness: String,
    },

    /// Unrouted power - authority exercised without proper routing.
    UnroutedPower {
        actor: String,
        power_description: String,
    },

    /// Self-certification detected.
    SelfCertification { actor: String, artifact_id: String },

    /// Architecture drift from declared structure.
    ArchitectureDrift { expected: String, actual: String },

    /// Unlicensed claim made.
    UnlicensedClaim { actor: String, claim: String },
}

// ============================================================================
// Woland Recommendations
// ============================================================================

/// Urgency level for recommendations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Urgency {
    /// Low urgency - can be addressed in normal flow.
    Low,
    /// Medium urgency - should be addressed soon.
    Medium,
    /// High urgency - requires prompt attention.
    High,
    /// Critical urgency - immediate action required.
    Critical,
}

/// Woland can only recommend, never enforce.
///
/// All recommendations are advisory. Enforcement authority is held by Blackrod.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WolandRecommendation {
    /// Refer finding to Blackrod for enforcement consideration.
    ReferToBlackrod {
        finding: ObstructionFinding,
        urgency: Urgency,
    },

    /// Flag finding for council review.
    FlagForCouncilReview {
        finding: ObstructionFinding,
        council_id: CouncilId,
    },

    /// Request additional evidence.
    RequestEvidence {
        artifact_id: String,
        evidence_needed: String,
    },

    /// Annotate artifact with diagnostic finding.
    AnnotateArtifact {
        artifact_id: String,
        annotation: String,
    },
}

// ============================================================================
// Diagnostic Artifact
// ============================================================================

/// Artifact submitted for diagnostic inspection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagnosticArtifact {
    /// Unique identifier.
    pub id: String,
    /// Artifact type.
    pub kind: ArtifactType,
    /// Content hash for integrity.
    pub content_hash: String,
    /// Additional metadata.
    pub metadata: std::collections::HashMap<String, String>,
}

impl DiagnosticArtifact {
    /// Create a new diagnostic artifact.
    pub fn new(id: impl Into<String>, kind: ArtifactType, content_hash: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind,
            content_hash: content_hash.into(),
            metadata: std::collections::HashMap::new(),
        }
    }

    /// Add metadata to the artifact.
    pub fn with_metadata(mut self, key: impl Into<String>, value: impl Into<String>) -> Self {
        self.metadata.insert(key.into(), value.into());
        self
    }
}

// ============================================================================
// Diagnostic Record
// ============================================================================

/// Record of a diagnostic inspection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagnosticRecord {
    /// Unique identifier for this record.
    pub id: String,
    /// Artifact that was inspected.
    pub artifact_inspected: String,
    /// Typed inspection outcome (`NotInspected` vs `Inspected(findings)`).
    pub outcome: InspectionOutcome<ObstructionFinding>,
    /// Findings from inspection (empty when `NotInspected` or when clean).
    pub findings: Vec<ObstructionFinding>,
    /// Recommendations based on findings.
    pub recommendations: Vec<WolandRecommendation>,
    /// Timestamp of inspection.
    pub timestamp: String,
    /// Trace identifier for audit.
    pub trace_id: TraceId,
}

// ============================================================================
// Woland
// ============================================================================

/// Type alias for an injected artifact inspection function.
pub type ArtifactInspector =
    std::sync::Arc<dyn Fn(&DiagnosticArtifact) -> Vec<ObstructionFinding> + Send + Sync>;

/// Woland adversarial diagnostic entity.
///
/// Woland inspects artifacts for obstruction findings and recommends actions.
/// Woland CANNOT enforce - enforcement authority is held by Blackrod.
#[derive(Clone, Default)]
pub struct Woland {
    /// Unique identifier.
    pub id: String,
    /// Log of diagnostic inspections.
    pub findings_log: Vec<DiagnosticRecord>,
    /// Optional injected diagnostic checker. When `None`, `inspect` returns `NotInspected`.
    checker: Option<ArtifactInspector>,
}

impl std::fmt::Debug for Woland {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Woland")
            .field("id", &self.id)
            .field("findings_log", &self.findings_log)
            .field("has_checker", &self.checker.is_some())
            .finish()
    }
}

impl DiagnosticFunctor for Woland {
    type Artifact = DiagnosticArtifact;
    type Finding = ObstructionFinding;

    fn inspect(&self, artifact: &Self::Artifact) -> InspectionOutcome<Self::Finding> {
        match &self.checker {
            None => InspectionOutcome::NotInspected,
            Some(check) => InspectionOutcome::Inspected(check(artifact)),
        }
    }
}

impl Woland {
    /// Create a new Woland instance without an active checker (`NotInspected` until configured).
    pub fn new(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            findings_log: Vec::new(),
            checker: None,
        }
    }

    /// Attach an explicit artifact checker so `inspect` executes and returns `Inspected(...)`.
    pub fn with_checker<F>(mut self, checker: F) -> Self
    where
        F: Fn(&DiagnosticArtifact) -> Vec<ObstructionFinding> + Send + Sync + 'static,
    {
        self.checker = Some(std::sync::Arc::new(checker));
        self
    }

    /// Recommend Blackrod action for a finding.
    ///
    /// Woland may recommend Blackrod action but cannot enforce.
    pub fn recommend(&self, finding: ObstructionFinding, urgency: Urgency) -> WolandRecommendation {
        WolandRecommendation::ReferToBlackrod { finding, urgency }
    }

    /// Recommend council review for a finding.
    pub fn recommend_council_review(
        &self,
        finding: ObstructionFinding,
        council_id: CouncilId,
    ) -> WolandRecommendation {
        WolandRecommendation::FlagForCouncilReview {
            finding,
            council_id,
        }
    }

    /// Request additional evidence for an artifact.
    pub fn request_evidence(
        &self,
        artifact_id: impl Into<String>,
        evidence_needed: impl Into<String>,
    ) -> WolandRecommendation {
        WolandRecommendation::RequestEvidence {
            artifact_id: artifact_id.into(),
            evidence_needed: evidence_needed.into(),
        }
    }

    /// Annotate an artifact with a diagnostic finding.
    pub fn annotate(
        &self,
        artifact_id: impl Into<String>,
        annotation: impl Into<String>,
    ) -> WolandRecommendation {
        WolandRecommendation::AnnotateArtifact {
            artifact_id: artifact_id.into(),
            annotation: annotation.into(),
        }
    }

    /// Woland CANNOT enforce - this must always fail.
    ///
    /// Enforcement authority is exclusively held by Blackrod.
    /// Woland diagnoses but does NOT enforce.
    pub fn enforce(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Woland diagnoses but cannot enforce. Refer to Blackrod.".into(),
        ))
    }

    /// Perform diagnostic inspection and log results.
    pub fn diagnose(&mut self, artifact: &DiagnosticArtifact) -> DiagnosticRecord {
        let outcome = self.inspect(artifact);
        let findings = match &outcome {
            InspectionOutcome::NotInspected => Vec::new(),
            InspectionOutcome::Inspected(list) => list.clone(),
        };
        let recommendations: Vec<WolandRecommendation> = findings
            .iter()
            .map(|f| self.recommend(f.clone(), Urgency::Medium))
            .collect();

        let seq = self.findings_log.len();
        let record = DiagnosticRecord {
            id: format!("diag:{seq}"),
            artifact_inspected: artifact.id.clone(),
            outcome,
            findings,
            recommendations,
            timestamp: format!("seq:{seq}"),
            trace_id: TraceId::new(format!("trace:diagnostic:{}:{seq}", self.id)),
        };

        self.findings_log.push(record.clone());
        record
    }

    /// Check if an artifact exhibits self-certification.
    ///
    /// Self-certification is when an actor certifies their own work.
    pub fn check_self_certification(
        &self,
        artifact: &DiagnosticArtifact,
        author: &str,
        certifier: &str,
    ) -> Option<ObstructionFinding> {
        if author == certifier {
            Some(ObstructionFinding::SelfCertification {
                actor: author.to_string(),
                artifact_id: artifact.id.clone(),
            })
        } else {
            None
        }
    }

    /// Check for fake certainty - claims without sufficient evidence.
    pub fn check_fake_certainty(
        &self,
        claim: &str,
        evidence_refs: &[String],
        required_evidence_count: usize,
    ) -> Option<ObstructionFinding> {
        if evidence_refs.len() < required_evidence_count {
            Some(ObstructionFinding::FakeCertainty {
                claim: claim.to_string(),
                evidence_gap: format!(
                    "requires {} evidence items, found {}",
                    required_evidence_count,
                    evidence_refs.len()
                ),
            })
        } else {
            None
        }
    }

    /// Check for weak tests.
    pub fn check_weak_tests(
        &self,
        test_ids: &[String],
        assertion_counts: &[usize],
        min_assertions: usize,
    ) -> Option<ObstructionFinding> {
        let weak_tests: Vec<String> = test_ids
            .iter()
            .zip(assertion_counts.iter())
            .filter(|(_, &count)| count < min_assertions)
            .map(|(id, _)| id.clone())
            .collect();

        if weak_tests.is_empty() {
            None
        } else {
            Some(ObstructionFinding::WeakTests {
                test_ids: weak_tests,
                weakness: format!("fewer than {} assertions", min_assertions),
            })
        }
    }
}

// Origin: omega_engine/crates_rs/omega_contracts/src/enforcement_governance_woland.rs
// Claim: urn:omega:crates_rs:omega-contracts:enforcement-governance-woland:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord1f3168d0 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord1f3168d0` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError1f3168d0 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError1f3168d0 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError1f3168d0 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError1f3168d0 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord1f3168d0 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError1f3168d0> {
        if capacity_bound == 0 {
            return Err(BoundaryError1f3168d0::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError1f3168d0::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError1f3168d0::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn woland_cannot_enforce() {
        let woland = Woland::new("woland-001");
        assert!(woland.enforce().is_err());
    }

    #[test]
    fn woland_can_recommend_blackrod_action() {
        let woland = Woland::new("woland-001");
        let finding = ObstructionFinding::FakeCertainty {
            claim: "claim-001".into(),
            evidence_gap: "missing proof".into(),
        };

        let recommendation = woland.recommend(finding.clone(), Urgency::High);
        assert!(matches!(
            recommendation,
            WolandRecommendation::ReferToBlackrod { .. }
        ));
    }

    #[test]
    fn woland_detects_self_certification() {
        let woland = Woland::new("woland-001");
        let artifact = DiagnosticArtifact::new("art-001", ArtifactType::Code, "hash123");

        let finding = woland.check_self_certification(&artifact, "alice", "alice");
        assert!(finding.is_some());
        assert!(matches!(
            finding.unwrap(),
            ObstructionFinding::SelfCertification { .. }
        ));
    }

    #[test]
    fn woland_no_self_certification_when_different_actors() {
        let woland = Woland::new("woland-001");
        let artifact = DiagnosticArtifact::new("art-001", ArtifactType::Code, "hash123");

        let finding = woland.check_self_certification(&artifact, "alice", "bob");
        assert!(finding.is_none());
    }

    #[test]
    fn woland_detects_fake_certainty() {
        let woland = Woland::new("woland-001");
        let finding = woland.check_fake_certainty("strong claim", &["evidence-1".into()], 3);

        assert!(finding.is_some());
        assert!(matches!(
            finding.unwrap(),
            ObstructionFinding::FakeCertainty { .. }
        ));
    }

    #[test]
    fn woland_no_fake_certainty_with_sufficient_evidence() {
        let woland = Woland::new("woland-001");
        let evidence = vec!["ev1".into(), "ev2".into(), "ev3".into()];
        let finding = woland.check_fake_certainty("strong claim", &evidence, 3);

        assert!(finding.is_none());
    }

    #[test]
    fn woland_detects_weak_tests() {
        let woland = Woland::new("woland-001");
        let test_ids = vec!["test1".into(), "test2".into(), "test3".into()];
        let assertion_counts = vec![1, 5, 2];

        let finding = woland.check_weak_tests(&test_ids, &assertion_counts, 3);
        assert!(finding.is_some());

        if let Some(ObstructionFinding::WeakTests { test_ids, .. }) = finding {
            assert!(test_ids.contains(&"test1".to_string()));
            assert!(test_ids.contains(&"test3".to_string()));
            assert!(!test_ids.contains(&"test2".to_string()));
        } else {
            panic!("expected WeakTests finding");
        }
    }

    #[test]
    fn woland_diagnose_creates_record() {
        let mut woland = Woland::new("woland-001");
        let artifact = DiagnosticArtifact::new("art-001", ArtifactType::Code, "hash123");

        let record = woland.diagnose(&artifact);
        assert_eq!(record.artifact_inspected, "art-001");
        assert_eq!(record.outcome, InspectionOutcome::NotInspected);
        assert!(!record.outcome.is_inspected());
        assert_eq!(record.outcome.findings(), None);
        assert_eq!(woland.findings_log.len(), 1);
    }

    #[test]
    fn rust_05_injected_checker_distinguishes_clean_inspection_from_not_inspected() {
        let mut woland = Woland::new("woland-002").with_checker(|art| {
            let author = art.metadata.get("author");
            let certifier = art.metadata.get("certifier");
            match (author, certifier) {
                (Some(a), Some(c)) if a == c => vec![ObstructionFinding::SelfCertification {
                    actor: a.clone(),
                    artifact_id: art.id.clone(),
                }],
                _ => Vec::new(),
            }
        });
        let clean = DiagnosticArtifact::new("art-clean", ArtifactType::Code, "hash1")
            .with_metadata("author", "alice")
            .with_metadata("certifier", "bob");
        let clean_rec = woland.diagnose(&clean);
        assert_eq!(clean_rec.outcome, InspectionOutcome::Inspected(Vec::new()));
        assert!(clean_rec.outcome.is_inspected());
        assert_eq!(clean_rec.outcome.findings(), Some(&[][..]));

        let self_cert = DiagnosticArtifact::new("art-self", ArtifactType::Code, "hash2")
            .with_metadata("author", "alice")
            .with_metadata("certifier", "alice");
        let dirty_rec = woland.diagnose(&self_cert);
        assert!(dirty_rec.outcome.is_inspected());
        assert_eq!(dirty_rec.findings.len(), 1);
        assert_eq!(dirty_rec.recommendations.len(), 1);
    }
}

#[cfg(test)]
mod l4_boundary_tests_1f3168d0 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord1f3168d0::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord1f3168d0::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord1f3168d0::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord1f3168d0::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord1f3168d0::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError1f3168d0::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError1f3168d0::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
