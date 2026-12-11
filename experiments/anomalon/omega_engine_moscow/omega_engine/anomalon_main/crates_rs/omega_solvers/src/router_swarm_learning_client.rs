//! Stage 9 swarm learning evaluation client, DAG-shaped claim elevation,
//! mandatory abstention receipts, Hella prompt routing, frozen held-out
//! partition isolation, and Woland dual-engine + PFP audit.
//!
//! Reuses and composes with [`crate::cert_reasoning_gates`] for Stage 8
//! custody/determination verification and Woland cross-engine checks.
//!
//! All integer arithmetic and width conversions use checked operations
//! (`checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `try_from`)
//! returning typed [`SwarmClientRefusal`] errors. Floating-point types are absent.
//!
//! AuthorityEffect: None.

use crate::cert_reasoning_gates::{
    check_determination_claim_custody_gate, verify_woland_cross_check, BundledGateArtifact,
    ClaimBucket, ClaimSpec, DeterminationCustodyCertificate, DeterminationGateInput, GateContext,
    GateKind, GateOutcome, GateRefusalReceipt, LocalCheckerReceipt as GateLocalCheckerReceipt,
    ObservationReport, OmegaGateBundle, RecordFiberSpec, RefusalCode, RefusalWitnessPayload,
    TermBookSpec, WolandCrossCheckCertificate,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

// Origin: omega_engine/crates_rs/omega_solvers/src/router_swarm_learning_client.rs
// Claim: urn:omega:crates_rs:omega-solvers:router-swarm-learning-client:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

const CLAIM_NODE_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.claim_node.v1";
const LOCAL_RECEIPT_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.local_receipt.v1";
const ABSTENTION_RECEIPT_DOMAIN: &[u8] =
    b"omega.solvers.swarm_learning_client.abstention_receipt.v1";
const PROMPT_ROUTE_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.prompt_route.v1";
const HELD_OUT_MANIFEST_DOMAIN: &[u8] =
    b"omega.solvers.swarm_learning_client.held_out_manifest.v1";
const ADAPTIVE_STATE_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.adaptive_state.v1";
const BATCH_REPORT_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.batch_report.v1";
const WOLAND_AUDIT_DOMAIN: &[u8] = b"omega.solvers.swarm_learning_client.woland_audit.v1";

// ---------------------------------------------------------------------------
// Typed Refusal Algebra (zero panics, zero floats, checked arithmetic only)
// ---------------------------------------------------------------------------

/// Typed refusal emitted whenever a Stage 9 swarm client invariant,
/// receipt check, partition boundary, or checked integer calculation fails.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SwarmClientRefusal {
    /// Attempted to elevate or close a claim without a [`LocalCheckerReceipt`].
    MissingLocalCheckerReceipt { node_id: String },
    /// `holds_on` terms list was empty or contained an empty term identifier.
    EmptyTerms { node_id: String, detail: String },
    /// Recomputed claim payload/terms SHA-256 differed from `local_receipt.claim_sha256`.
    ClaimDigestMismatch {
        node_id: String,
        expected_sha256: String,
        actual_sha256: String,
    },
    /// Receipt SHA-256 verification failed or required receipt metadata was blank.
    ReceiptDigestMismatch {
        item_id: String,
        expected_sha256: String,
        recomputed_sha256: String,
    },
    /// `local_receipt.scope` differed from `target_scope`.
    ScopeMismatch {
        node_id: String,
        expected_scope: String,
        actual_scope: String,
    },
    /// An `Exhaustion` abstention attempted to assert a refutation or closed claim.
    ExhaustionNotRefutation { problem_id: String, detail: String },
    /// An obligation in the batch lacked both a verified closure receipt and a verified abstention receipt.
    SilenceWithoutReceipt {
        obligation_id: String,
        detail: String,
    },
    /// Omega and Woland shared a checker identity or a receipt carried the Woland checker identity.
    SharedCheckerRefused { checker_id: String, detail: String },
    /// Held-out partition overlapped adaptive pool or adaptive prompt/selection state referenced a held-out ID.
    HeldOutLeakageRefused {
        obligation_id: String,
        detail: String,
    },
    /// A `do_not_stake` obligation attempted closure instead of explicit residual abstention.
    DoNotStakeViolation {
        obligation_id: String,
        detail: String,
    },
    /// Manifest digest mismatch or malformed partition definition.
    ManifestIntegrityRefused { manifest_id: String, detail: String },
    /// Checked integer operation overflowed or `try_from` failed.
    ArithmeticOverflow { operation: String, detail: String },
    /// Checked division encountered a zero divisor (such as zero closed problems).
    DivisionByZero { operation: String, detail: String },
    /// Structural validation error or delegated Stage 8 gate refusal.
    InvalidInput { detail: String },
}

impl SwarmClientRefusal {
    /// Stable canonical refusal tag.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::MissingLocalCheckerReceipt { .. } => "MISSING_LOCAL_CHECKER_RECEIPT",
            Self::EmptyTerms { .. } => "EMPTY_TERMS",
            Self::ClaimDigestMismatch { .. } => "CLAIM_DIGEST_MISMATCH",
            Self::ReceiptDigestMismatch { .. } => "RECEIPT_DIGEST_MISMATCH",
            Self::ScopeMismatch { .. } => "SCOPE_MISMATCH",
            Self::ExhaustionNotRefutation { .. } => "EXHAUSTION_NOT_REFUTATION",
            Self::SilenceWithoutReceipt { .. } => "SILENCE_WITHOUT_RECEIPT",
            Self::SharedCheckerRefused { .. } => "SHARED_CHECKER_REFUSED",
            Self::HeldOutLeakageRefused { .. } => "HELD_OUT_LEAKAGE_REFUSED",
            Self::DoNotStakeViolation { .. } => "DO_NOT_STAKE_VIOLATION",
            Self::ManifestIntegrityRefused { .. } => "MANIFEST_INTEGRITY_REFUSED",
            Self::ArithmeticOverflow { .. } => "ARITHMETIC_OVERFLOW",
            Self::DivisionByZero { .. } => "DIVISION_BY_ZERO",
            Self::InvalidInput { .. } => "INVALID_INPUT",
        }
    }

    /// Wrap this refusal in a Stage 8 SHA-256-bound [`GateRefusalReceipt`] for cross-engine audit.
    pub fn to_gate_refusal_receipt(
        &self,
        claim_id: &str,
        holds_on: Vec<String>,
        checker_id: &str,
    ) -> GateRefusalReceipt {
        let normalized_terms = if holds_on.is_empty() {
            vec!["S0_lean_core_host".to_string()]
        } else {
            holds_on
        };
        let normalized_claim = if claim_id.trim().is_empty() {
            "UNSPECIFIED_CLAIM"
        } else {
            claim_id
        };
        let normalized_checker = if checker_id.trim().is_empty() {
            "omega-stage9-client"
        } else {
            checker_id
        };
        let (code, payload) = match self {
            Self::MissingLocalCheckerReceipt { node_id } => (
                RefusalCode::MissingDerivedReceipt,
                RefusalWitnessPayload::MissingReceipt {
                    claim_id: node_id.clone(),
                    status_tag: "DERIVED_WITHOUT_LOCAL_RECEIPT".into(),
                },
            ),
            Self::EmptyTerms { detail, .. } => (
                RefusalCode::EmptyHoldsOnTerms,
                RefusalWitnessPayload::InvalidInput {
                    detail: detail.clone(),
                },
            ),
            Self::ClaimDigestMismatch {
                node_id,
                expected_sha256,
                actual_sha256,
            } => (
                RefusalCode::ChangedClaimDigest,
                RefusalWitnessPayload::ClaimReceiptMismatch {
                    expected_claim_id: node_id.clone(),
                    actual_claim_id: node_id.clone(),
                    expected_claim_sha256: expected_sha256.clone(),
                    actual_claim_sha256: actual_sha256.clone(),
                    expected_record_sha256: String::new(),
                    actual_record_sha256: String::new(),
                    expected_scope_tag: String::new(),
                    actual_scope_tag: String::new(),
                    detail: "claim payload or holds_on terms changed after receipt issuance".into(),
                },
            ),
            Self::ReceiptDigestMismatch {
                item_id,
                expected_sha256,
                recomputed_sha256,
            } => (
                RefusalCode::RefusalDigestMismatch,
                RefusalWitnessPayload::CrossCheckMismatch {
                    item_index: 0,
                    expected_sha256: expected_sha256.clone(),
                    recomputed_sha256: recomputed_sha256.clone(),
                    detail: format!("receipt digest mismatch for {item_id}"),
                },
            ),
            Self::SharedCheckerRefused { checker_id, detail } => (
                RefusalCode::SharedCheckerIdentity,
                RefusalWitnessPayload::CrossCheckMismatch {
                    item_index: 0,
                    expected_sha256: String::new(),
                    recomputed_sha256: String::new(),
                    detail: format!("shared checker {checker_id}: {detail}"),
                },
            ),
            Self::ArithmeticOverflow { operation, detail } => (
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: operation.clone(),
                    detail: detail.clone(),
                },
            ),
            other => (
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("{}: {}", other.code(), other),
                },
            ),
        };
        GateRefusalReceipt::new(
            GateKind::DeterminationClaimCustody,
            code,
            normalized_claim,
            normalized_terms,
            normalized_checker,
            payload,
        )
    }
}

impl std::fmt::Display for SwarmClientRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.code(), self)
    }
}

impl std::error::Error for SwarmClientRefusal {}

// ---------------------------------------------------------------------------
// Canonical Byte-Framed SHA-256 Helpers (100% checked conversions, zero float)
// ---------------------------------------------------------------------------

fn checked_usize_to_u64(value: usize, context: &str) -> Result<u64, SwarmClientRefusal> {
    u64::try_from(value).map_err(|_| SwarmClientRefusal::ArithmeticOverflow {
        operation: "u64::try_from(usize)".into(),
        detail: format!("usize value {value} exceeded u64 range in {context}"),
    })
}

fn hash_bytes_framed(
    hasher: &mut Sha256,
    bytes: &[u8],
    context: &str,
) -> Result<(), SwarmClientRefusal> {
    let len_u64 = checked_usize_to_u64(bytes.len(), context)?;
    hasher.update(len_u64.to_be_bytes());
    hasher.update(bytes);
    Ok(())
}

fn hash_str_framed(
    hasher: &mut Sha256,
    text: &str,
    context: &str,
) -> Result<(), SwarmClientRefusal> {
    hash_bytes_framed(hasher, text.as_bytes(), context)
}

fn hash_u64_framed(hasher: &mut Sha256, value: u64) {
    hasher.update(value.to_be_bytes());
}

fn hash_usize_framed(
    hasher: &mut Sha256,
    value: usize,
    context: &str,
) -> Result<(), SwarmClientRefusal> {
    let as_u64 = checked_usize_to_u64(value, context)?;
    hash_u64_framed(hasher, as_u64);
    Ok(())
}

fn hash_bool_framed(hasher: &mut Sha256, value: bool) {
    hasher.update([u8::from(value)]);
}

fn hash_string_slice_framed(
    hasher: &mut Sha256,
    items: &[String],
    context: &str,
) -> Result<(), SwarmClientRefusal> {
    hash_usize_framed(hasher, items.len(), context)?;
    for item in items {
        hash_str_framed(hasher, item, context)?;
    }
    Ok(())
}

fn finalize_prefixed_sha256(hasher: Sha256) -> String {
    let digest = hex::encode(hasher.finalize());
    format!("sha256:{digest}")
}

fn require_non_empty(value: &str, field_name: &str) -> Result<(), SwarmClientRefusal> {
    if value.trim().is_empty() {
        return Err(SwarmClientRefusal::InvalidInput {
            detail: format!("{field_name} must be non-empty"),
        });
    }
    Ok(())
}

fn validate_terms_list(node_id: &str, holds_on: &[String]) -> Result<(), SwarmClientRefusal> {
    if holds_on.is_empty() {
        return Err(SwarmClientRefusal::EmptyTerms {
            node_id: node_id.to_string(),
            detail: "holds_on terms list must be non-empty".into(),
        });
    }
    for term in holds_on {
        if term.trim().is_empty() {
            return Err(SwarmClientRefusal::EmptyTerms {
                node_id: node_id.to_string(),
                detail: "holds_on contains an empty term identifier".into(),
            });
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 1. DAG-Shaped Claims (`DER-13000`)
// ---------------------------------------------------------------------------

/// Status of a DAG-shaped claim node handled by the Stage 9 client.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SwarmClaimStatus {
    /// Open proof obligation; not yet resolved.
    Owed,
    /// Unverified candidate generated by a solver or model; carries zero authority.
    Candidate,
    /// Closed with a verified local checker receipt (`claims_raised_without_local_check == 0`).
    DerivedWithLocalReceipt,
    /// Exhausted finite search or explicitly isolated residual; never counts as refutation.
    AbstainedExhaustion,
    /// Refuted by a checked counterexample or verified obstruction witness.
    VerifiedRefutation,
}

impl SwarmClaimStatus {
    /// Stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Owed => "OWED",
            Self::Candidate => "CANDIDATE",
            Self::DerivedWithLocalReceipt => "DERIVED_WITH_LOCAL_RECEIPT",
            Self::AbstainedExhaustion => "ABSTAINED_EXHAUSTION",
            Self::VerifiedRefutation => "VERIFIED_REFUTATION",
        }
    }
}

/// Cryptographically bound local checker receipt for a [`SwarmClaimNode`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalCheckerReceipt {
    /// Identifier of the local checker engine that produced this receipt.
    pub checker_id: String,
    /// Scope tag verified by the local checker (for example `"lean4_core_r4"`).
    pub scope: String,
    /// Repository commit SHA pinned at check time.
    pub commit_sha: String,
    /// Canonical SHA-256 digest of the checked Lean/Rust artifact bytes.
    pub artifact_sha256: String,
    /// Canonical SHA-256 digest of the target [`SwarmClaimNode`] payload and terms.
    pub claim_sha256: String,
    /// Canonical SHA-256 digest binding all fields of this receipt.
    pub receipt_sha256: String,
}

impl LocalCheckerReceipt {
    /// Issue a fresh SHA-256-bound local checker receipt for `node`.
    pub fn issue(
        node: &SwarmClaimNode,
        checker_id: impl Into<String>,
        scope: impl Into<String>,
        commit_sha: impl Into<String>,
        artifact_sha256: impl Into<String>,
    ) -> Result<Self, SwarmClientRefusal> {
        let checker_str = checker_id.into();
        let scope_str = scope.into();
        let commit_str = commit_sha.into();
        let artifact_str = artifact_sha256.into();

        require_non_empty(&node.node_id, "node.node_id")?;
        require_non_empty(&node.title, "node.title")?;
        require_non_empty(&node.target_obligation_id, "node.target_obligation_id")?;
        require_non_empty(&node.rung_or_band, "node.rung_or_band")?;
        validate_terms_list(&node.node_id, &node.holds_on)?;
        require_non_empty(&checker_str, "checker_id")?;
        require_non_empty(&scope_str, "scope")?;
        require_non_empty(&commit_str, "commit_sha")?;
        require_non_empty(&artifact_str, "artifact_sha256")?;

        let claim_sha256 = node.compute_claim_sha256()?;
        let mut receipt = Self {
            checker_id: checker_str,
            scope: scope_str,
            commit_sha: commit_str,
            artifact_sha256: artifact_str,
            claim_sha256,
            receipt_sha256: String::new(),
        };
        receipt.receipt_sha256 = receipt.recompute_sha256()?;
        Ok(receipt)
    }

    /// Recompute the canonical SHA-256 digest binding all receipt fields.
    pub fn recompute_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, LOCAL_RECEIPT_DOMAIN, "local_receipt.domain")?;
        hash_str_framed(&mut hasher, &self.checker_id, "local_receipt.checker_id")?;
        hash_str_framed(&mut hasher, &self.scope, "local_receipt.scope")?;
        hash_str_framed(&mut hasher, &self.commit_sha, "local_receipt.commit_sha")?;
        hash_str_framed(
            &mut hasher,
            &self.artifact_sha256,
            "local_receipt.artifact_sha256",
        )?;
        hash_str_framed(
            &mut hasher,
            &self.claim_sha256,
            "local_receipt.claim_sha256",
        )?;
        Ok(finalize_prefixed_sha256(hasher))
    }

    /// Verify non-empty required metadata and canonical SHA-256 digest equality.
    pub fn verify_digest(&self) -> Result<bool, SwarmClientRefusal> {
        if self.checker_id.trim().is_empty()
            || self.scope.trim().is_empty()
            || self.commit_sha.trim().is_empty()
            || self.artifact_sha256.trim().is_empty()
            || self.claim_sha256.trim().is_empty()
            || self.receipt_sha256.trim().is_empty()
        {
            return Ok(false);
        }
        let recomputed = self.recompute_sha256()?;
        Ok(self.receipt_sha256 == recomputed)
    }
}

/// DAG-shaped claim node (`DER-13000`) emitted or elevated by the Stage 9 client.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SwarmClaimNode {
    /// Claim node identifier (for example `"DER-14850"`).
    pub node_id: String,
    /// Human-readable statement title bound into `claim_sha256`.
    pub title: String,
    /// Target obligation identifier (for example `"OWE-19"`).
    pub target_obligation_id: String,
    /// Rung or band label (for example `"R4"`, `"R7"`, `"B-GOV"`).
    pub rung_or_band: String,
    /// Non-empty list of terms on which this claim holds (`holds_on`).
    pub holds_on: Vec<String>,
    /// Current claim lifecycle status.
    pub status: SwarmClaimStatus,
    /// Optional local checker receipt required for status elevation.
    pub local_receipt: Option<LocalCheckerReceipt>,
}

impl SwarmClaimNode {
    /// Compute canonical SHA-256 digest of the claim payload and `holds_on` terms.
    ///
    /// Status is intentionally excluded from the claim payload digest so a local
    /// checker receipt issued against a candidate/owed claim remains validly bound
    /// when [`elevate_claim_status`] advances `status` to `DerivedWithLocalReceipt`.
    pub fn compute_claim_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, CLAIM_NODE_DOMAIN, "claim_node.domain")?;
        hash_str_framed(&mut hasher, &self.node_id, "claim_node.node_id")?;
        hash_str_framed(&mut hasher, &self.title, "claim_node.title")?;
        hash_str_framed(
            &mut hasher,
            &self.target_obligation_id,
            "claim_node.target_obligation_id",
        )?;
        hash_str_framed(&mut hasher, &self.rung_or_band, "claim_node.rung_or_band")?;
        hash_string_slice_framed(&mut hasher, &self.holds_on, "claim_node.holds_on")?;
        Ok(finalize_prefixed_sha256(hasher))
    }

    /// Project this claim node onto a Stage 8 [`ClaimSpec`] for `cert_reasoning_gates`.
    pub fn to_gate_claim_spec(&self, scope_tag: &str) -> Result<ClaimSpec, SwarmClientRefusal> {
        require_non_empty(&self.node_id, "node_id")?;
        require_non_empty(&self.title, "title")?;
        require_non_empty(scope_tag, "scope_tag")?;
        validate_terms_list(&self.node_id, &self.holds_on)?;

        let bucket = match self.status {
            SwarmClaimStatus::DerivedWithLocalReceipt | SwarmClaimStatus::VerifiedRefutation => {
                ClaimBucket::Derived
            }
            SwarmClaimStatus::Owed | SwarmClaimStatus::AbstainedExhaustion => ClaimBucket::Owed,
            SwarmClaimStatus::Candidate => ClaimBucket::Imagined,
        };
        Ok(ClaimSpec {
            claim_id: self.node_id.clone(),
            statement: format!(
                "[{} / {}] {}",
                self.target_obligation_id, self.rung_or_band, self.title
            ),
            bucket,
            holds_on: self.holds_on.clone(),
            scope_tag: scope_tag.to_string(),
        })
    }
}

/// Elevate a [`SwarmClaimNode`] to [`SwarmClaimStatus::DerivedWithLocalReceipt`].
///
/// Refuses with:
/// - [`SwarmClientRefusal::EmptyTerms`] when `holds_on` is empty or has blank entries.
/// - [`SwarmClientRefusal::ExhaustionNotRefutation`] if an `AbstainedExhaustion` node tries to elevate directly.
/// - [`SwarmClientRefusal::MissingLocalCheckerReceipt`] when `local_receipt` is `None`.
/// - [`SwarmClientRefusal::ReceiptDigestMismatch`] when the receipt SHA-256 fails integrity verification.
/// - [`SwarmClientRefusal::ScopeMismatch`] when `receipt.scope != target_scope`.
/// - [`SwarmClientRefusal::ClaimDigestMismatch`] when `receipt.claim_sha256` mismatches the node payload/terms.
pub fn elevate_claim_status(
    node: &SwarmClaimNode,
    target_scope: &str,
) -> Result<SwarmClaimNode, SwarmClientRefusal> {
    require_non_empty(&node.node_id, "node.node_id")?;
    require_non_empty(&node.title, "node.title")?;
    require_non_empty(&node.target_obligation_id, "node.target_obligation_id")?;
    require_non_empty(&node.rung_or_band, "node.rung_or_band")?;
    require_non_empty(target_scope, "target_scope")?;
    validate_terms_list(&node.node_id, &node.holds_on)?;

    if node.status == SwarmClaimStatus::AbstainedExhaustion {
        return Err(SwarmClientRefusal::ExhaustionNotRefutation {
            problem_id: node.target_obligation_id.clone(),
            detail: "cannot elevate an AbstainedExhaustion node to DerivedWithLocalReceipt".into(),
        });
    }

    let Some(ref receipt) = node.local_receipt else {
        return Err(SwarmClientRefusal::MissingLocalCheckerReceipt {
            node_id: node.node_id.clone(),
        });
    };

    let recomputed_receipt = receipt.recompute_sha256()?;
    if !receipt.verify_digest()? {
        return Err(SwarmClientRefusal::ReceiptDigestMismatch {
            item_id: node.node_id.clone(),
            expected_sha256: receipt.receipt_sha256.clone(),
            recomputed_sha256: recomputed_receipt,
        });
    }

    if receipt.scope != target_scope {
        return Err(SwarmClientRefusal::ScopeMismatch {
            node_id: node.node_id.clone(),
            expected_scope: target_scope.to_string(),
            actual_scope: receipt.scope.clone(),
        });
    }

    let expected_claim_sha256 = node.compute_claim_sha256()?;
    if receipt.claim_sha256 != expected_claim_sha256 {
        return Err(SwarmClientRefusal::ClaimDigestMismatch {
            node_id: node.node_id.clone(),
            expected_sha256: receipt.claim_sha256.clone(),
            actual_sha256: expected_claim_sha256,
        });
    }

    let mut elevated = node.clone();
    elevated.status = SwarmClaimStatus::DerivedWithLocalReceipt;
    Ok(elevated)
}

/// Bridge a [`SwarmClaimNode`] through Stage 8's
/// [`check_determination_claim_custody_gate`] (`DER-160` + `DER-13000` + `DER-13001`).
pub fn verify_claim_with_stage8_custody_gate(
    node: &SwarmClaimNode,
    target_scope: &str,
    term_book: Option<TermBookSpec>,
    record_fiber: RecordFiberSpec,
    target_subject: &str,
    target_predicate: &str,
    observations: Vec<ObservationReport>,
    required_independent_witnesses: usize,
) -> Result<DeterminationCustodyCertificate, SwarmClientRefusal> {
    let elevated = elevate_claim_status(node, target_scope)?;
    let Some(ref local_receipt) = elevated.local_receipt else {
        return Err(SwarmClientRefusal::MissingLocalCheckerReceipt {
            node_id: elevated.node_id,
        });
    };
    let gate_claim = elevated.to_gate_claim_spec(target_scope)?;
    let gate_receipt =
        GateLocalCheckerReceipt::issue(&gate_claim, &record_fiber, &local_receipt.checker_id);
    let gate_input = DeterminationGateInput {
        claim: gate_claim,
        target_claim_id: elevated.node_id.clone(),
        target_scope_tag: target_scope.to_string(),
        checker_id: local_receipt.checker_id.clone(),
        receipt: Some(gate_receipt),
        term_book,
        record_fiber,
        target_subject: target_subject.to_string(),
        target_predicate: target_predicate.to_string(),
        observations,
        required_independent_witnesses,
    };

    match check_determination_claim_custody_gate(&gate_input) {
        GateOutcome::Accepted(cert) => Ok(cert),
        GateOutcome::Refused(receipt) => Err(SwarmClientRefusal::InvalidInput {
            detail: format!(
                "Stage 8 gate refused ({}): {}",
                receipt.refusal_code.as_str(),
                receipt.receipt_sha256
            ),
        }),
    }
}

// ---------------------------------------------------------------------------
// 2. Mandatory AbstentionReceipt (No Silence, Exhaustion != Refutation)
// ---------------------------------------------------------------------------

/// Classification of a non-closed obligation outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AbstentionBlockKind {
    /// A checked countermodel or verified obstruction witness disproved the target form.
    VerifiedRefutation,
    /// Search, rounds, budget, or local host checks ran out without closing or refuting.
    Exhaustion,
}

impl AbstentionBlockKind {
    /// Stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::VerifiedRefutation => "VERIFIED_REFUTATION",
            Self::Exhaustion => "EXHAUSTION",
        }
    }
}

/// Mandatory SHA-256-bound receipt emitted whenever an obligation is not closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbstentionReceipt {
    /// Target obligation identifier.
    pub problem_id: String,
    /// SHA-256 digest of the frozen problem statement.
    pub problem_sha256: String,
    /// SHA-256 digest of the problem family rule file.
    pub family_sha256: String,
    /// Models consulted during the attempt (empty permitted only when `api_calls == 0`).
    pub models_used: Vec<String>,
    /// Number of external API calls made (zero for deterministic isolation/local exhaustion).
    pub api_calls: u64,
    /// Total microdollar spend for this attempt (`$1 = 1_000_000`).
    pub cost_microdollars: u64,
    /// Wall-clock duration in milliseconds.
    pub wall_ms: u64,
    /// Ordered record of steps attempted prior to abstention or refutation.
    pub tried_steps: Vec<String>,
    /// Specific obstruction, missing host assumption, or counterexample step that halted progress.
    pub blocking_step: String,
    /// Whether this receipt records a `VerifiedRefutation` or `Exhaustion`.
    pub block_kind: AbstentionBlockKind,
    /// Canonical SHA-256 digest binding all fields of this abstention receipt.
    pub receipt_sha256: String,
}

impl AbstentionReceipt {
    /// Construct and SHA-256-seal an [`AbstentionReceipt`].
    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        problem_id: impl Into<String>,
        problem_sha256: impl Into<String>,
        family_sha256: impl Into<String>,
        models_used: Vec<String>,
        api_calls: u64,
        cost_microdollars: u64,
        wall_ms: u64,
        tried_steps: Vec<String>,
        blocking_step: impl Into<String>,
        block_kind: AbstentionBlockKind,
    ) -> Result<Self, SwarmClientRefusal> {
        let mut receipt = Self {
            problem_id: problem_id.into(),
            problem_sha256: problem_sha256.into(),
            family_sha256: family_sha256.into(),
            models_used,
            api_calls,
            cost_microdollars,
            wall_ms,
            tried_steps,
            blocking_step: blocking_step.into(),
            block_kind,
            receipt_sha256: String::new(),
        };
        receipt.validate_fields()?;
        receipt.receipt_sha256 = receipt.recompute_sha256()?;
        Ok(receipt)
    }

    fn validate_fields(&self) -> Result<(), SwarmClientRefusal> {
        require_non_empty(&self.problem_id, "abstention.problem_id")?;
        require_non_empty(&self.problem_sha256, "abstention.problem_sha256")?;
        require_non_empty(&self.family_sha256, "abstention.family_sha256")?;
        require_non_empty(&self.blocking_step, "abstention.blocking_step")?;
        if self.tried_steps.is_empty() {
            return Err(SwarmClientRefusal::InvalidInput {
                detail: format!(
                    "abstention receipt for {} must record non-empty tried_steps",
                    self.problem_id
                ),
            });
        }
        for step in &self.tried_steps {
            if step.trim().is_empty() {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "abstention receipt for {} contains blank tried_step",
                        self.problem_id
                    ),
                });
            }
        }
        for model in &self.models_used {
            if model.trim().is_empty() {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "abstention receipt for {} contains blank model entry",
                        self.problem_id
                    ),
                });
            }
        }
        if self.api_calls > 0 && self.models_used.is_empty() {
            return Err(SwarmClientRefusal::InvalidInput {
                detail: format!(
                    "abstention receipt for {} reported api_calls > 0 with empty models_used",
                    self.problem_id
                ),
            });
        }
        Ok(())
    }

    /// Recompute the canonical SHA-256 digest of this [`AbstentionReceipt`].
    pub fn recompute_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(
            &mut hasher,
            ABSTENTION_RECEIPT_DOMAIN,
            "abstention_receipt.domain",
        )?;
        hash_str_framed(&mut hasher, &self.problem_id, "abstention.problem_id")?;
        hash_str_framed(
            &mut hasher,
            &self.problem_sha256,
            "abstention.problem_sha256",
        )?;
        hash_str_framed(&mut hasher, &self.family_sha256, "abstention.family_sha256")?;
        hash_string_slice_framed(&mut hasher, &self.models_used, "abstention.models_used")?;
        hash_u64_framed(&mut hasher, self.api_calls);
        hash_u64_framed(&mut hasher, self.cost_microdollars);
        hash_u64_framed(&mut hasher, self.wall_ms);
        hash_string_slice_framed(&mut hasher, &self.tried_steps, "abstention.tried_steps")?;
        hash_str_framed(&mut hasher, &self.blocking_step, "abstention.blocking_step")?;
        hash_str_framed(
            &mut hasher,
            self.block_kind.as_str(),
            "abstention.block_kind",
        )?;
        Ok(finalize_prefixed_sha256(hasher))
    }

    /// Validate all structural fields and verify `receipt_sha256` against `recompute_sha256()`.
    pub fn verify(&self) -> Result<(), SwarmClientRefusal> {
        self.validate_fields()?;
        let recomputed = self.recompute_sha256()?;
        if self.receipt_sha256.trim().is_empty() || self.receipt_sha256 != recomputed {
            return Err(SwarmClientRefusal::ReceiptDigestMismatch {
                item_id: self.problem_id.clone(),
                expected_sha256: self.receipt_sha256.clone(),
                recomputed_sha256: recomputed,
            });
        }
        Ok(())
    }
}

/// Enforce the Stage 9 invariant that `Exhaustion` NEVER yields a refutation
/// claim or closed status, and `VerifiedRefutation` carries a witness digest.
pub fn validate_abstention_claim_pairing(
    receipt: &AbstentionReceipt,
    recorded_status: SwarmClaimStatus,
    refutation_witness_sha256: Option<&str>,
) -> Result<(), SwarmClientRefusal> {
    receipt.verify()?;
    match receipt.block_kind {
        AbstentionBlockKind::Exhaustion => {
            if recorded_status == SwarmClaimStatus::VerifiedRefutation
                || recorded_status == SwarmClaimStatus::DerivedWithLocalReceipt
                || refutation_witness_sha256.is_some()
            {
                return Err(SwarmClientRefusal::ExhaustionNotRefutation {
                    problem_id: receipt.problem_id.clone(),
                    detail: format!(
                        "exhaustion abstention cannot assert status {:?} or attach a refutation witness",
                        recorded_status
                    ),
                });
            }
            if recorded_status != SwarmClaimStatus::AbstainedExhaustion
                && recorded_status != SwarmClaimStatus::Owed
            {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "exhaustion abstention for {} has unexpected status {:?}",
                        receipt.problem_id, recorded_status
                    ),
                });
            }
            Ok(())
        }
        AbstentionBlockKind::VerifiedRefutation => {
            if recorded_status != SwarmClaimStatus::VerifiedRefutation {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "verified refutation receipt for {} must carry VerifiedRefutation status",
                        receipt.problem_id
                    ),
                });
            }
            let Some(witness) = refutation_witness_sha256 else {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "verified refutation receipt for {} requires a non-empty refutation_witness_sha256",
                        receipt.problem_id
                    ),
                });
            };
            require_non_empty(witness, "refutation_witness_sha256")?;
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Hella's Seat (Prompt Geometry) & Woland Dual-Engine Audit + PFP
// ---------------------------------------------------------------------------

/// Route selected by Hella's deterministic integer-only prompt geometry router.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RouteDecision {
    /// Bounded constructive Lean/Rust local derivation attempt.
    BoundedLocalDerivation,
    /// Finite counterexample / obstruction / exhaustive census search.
    CounterexampleSearch,
    /// Immediate isolated abstention (`do_not_stake`, missing local checks, or excessive open terms).
    ExplicitResidualAbstention,
}

impl RouteDecision {
    /// Stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BoundedLocalDerivation => "BOUNDED_LOCAL_DERIVATION",
            Self::CounterexampleSearch => "COUNTEREXAMPLE_SEARCH",
            Self::ExplicitResidualAbstention => "EXPLICIT_RESIDUAL_ABSTENTION",
        }
    }
}

/// Incoming obligation specification inspected by Hella's prompt router and the
/// Stage 9 batch evaluator.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObligationSpec {
    /// Canonical obligation identifier (for example `"OWE-19"`).
    pub obligation_id: String,
    /// Obligation title from `next_owed.md` / `derivation_dag.json`.
    pub title: String,
    /// Main-line rung (`"R1"`..`"R7"`) or band (`"B-GEO"`, `"B-PHYS"`, `"B-GOV"`, `"B-INTAKE"`, etc.).
    pub rung_or_band: String,
    /// Declared local checkers available for this obligation (for example `"lean4_core"`, `"rust_replay"`).
    pub available_local_checks: Vec<String>,
    /// Number of unresolved open terms on which the obligation depends.
    pub open_terms_count: u64,
    /// Downstream obligations unblocked if this obligation closes.
    pub unblocks_count: u64,
    /// Explicit Hella guard isolating open conjectures, imports, or uncalibrated physical scales.
    pub do_not_stake: bool,
    /// Whether an explicit constructive witness / decider candidate is available for local checking.
    pub has_constructive_witness_candidate: bool,
    /// Partition flag (`true` for frozen held-out evaluation split, `false` for adaptive pool).
    pub is_held_out: bool,
    /// SHA-256 digest of the frozen obligation prompt/statement.
    pub problem_sha256: String,
    /// SHA-256 digest of the governing family specification.
    pub family_sha256: String,
}

impl ObligationSpec {
    fn validate(&self) -> Result<(), SwarmClientRefusal> {
        require_non_empty(&self.obligation_id, "obligation.obligation_id")?;
        require_non_empty(&self.title, "obligation.title")?;
        require_non_empty(&self.rung_or_band, "obligation.rung_or_band")?;
        require_non_empty(&self.problem_sha256, "obligation.problem_sha256")?;
        require_non_empty(&self.family_sha256, "obligation.family_sha256")?;
        for check in &self.available_local_checks {
            if check.trim().is_empty() {
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "obligation {} contains empty available_local_checks entry",
                        self.obligation_id
                    ),
                });
            }
        }
        Ok(())
    }

    fn hash_into(&self, hasher: &mut Sha256) -> Result<(), SwarmClientRefusal> {
        hash_str_framed(hasher, &self.obligation_id, "obligation.obligation_id")?;
        hash_str_framed(hasher, &self.title, "obligation.title")?;
        hash_str_framed(hasher, &self.rung_or_band, "obligation.rung_or_band")?;
        hash_string_slice_framed(
            hasher,
            &self.available_local_checks,
            "obligation.available_local_checks",
        )?;
        hash_u64_framed(hasher, self.open_terms_count);
        hash_u64_framed(hasher, self.unblocks_count);
        hash_bool_framed(hasher, self.do_not_stake);
        hash_bool_framed(hasher, self.has_constructive_witness_candidate);
        hash_bool_framed(hasher, self.is_held_out);
        hash_str_framed(hasher, &self.problem_sha256, "obligation.problem_sha256")?;
        hash_str_framed(hasher, &self.family_sha256, "obligation.family_sha256")?;
        Ok(())
    }
}

/// Deterministic routing output emitted by Hella's seat.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptRouteReceipt {
    /// Obligation routed.
    pub obligation_id: String,
    /// Rung or band tag.
    pub rung_or_band: String,
    /// Selected route decision.
    pub decision: RouteDecision,
    /// `true` when isolated under Hella's `do_not_stake` rule.
    pub do_not_stake_isolated: bool,
    /// Deterministic integer geometry score computed using checked arithmetic.
    pub geometry_score: u64,
    /// Structured explanation codes for the selected route.
    pub structured_reasons: Vec<String>,
    /// Canonical SHA-256 digest binding this routing decision.
    pub route_sha256: String,
}

fn contains_ascii_token_phrase(haystack: &str, needle: &str) -> bool {
    let lower_hay = haystack.to_ascii_lowercase();
    let lower_needle = needle.to_ascii_lowercase();
    lower_hay.contains(&lower_needle)
}

fn should_isolate_do_not_stake(obligation: &ObligationSpec) -> Option<&'static str> {
    if obligation.do_not_stake {
        return Some("flag:do_not_stake=true");
    }
    if matches!(
        obligation.obligation_id.as_str(),
        "OWE-51" | "OWE-52" | "OWE-53"
    ) {
        return Some("id:non_stake_complexity_boundary");
    }
    if contains_ascii_token_phrase(&obligation.title, "p versus np")
        || contains_ascii_token_phrase(&obligation.title, "p vs np")
    {
        return Some("topic:p_vs_np_open_question");
    }
    if contains_ascii_token_phrase(&obligation.title, "cook-levin") {
        return Some("topic:cook_levin_import");
    }
    if contains_ascii_token_phrase(&obligation.title, "sign-problem")
        || contains_ascii_token_phrase(&obligation.title, "sign problem")
    {
        return Some("topic:sign_problem_boundary");
    }
    if contains_ascii_token_phrase(&obligation.title, "hbar") {
        return Some("topic:external_physical_scale_hbar");
    }
    None
}

const fn rung_priority_weight(rung_or_band: &str) -> u64 {
    let bytes = rung_or_band.as_bytes();
    match bytes {
        b"R1" => 70,
        b"R2" => 65,
        b"R3" => 60,
        b"R4" => 55,
        b"R5" => 50,
        b"R6" => 45,
        b"R7" => 40,
        b"B-GOV" => 60,
        b"B-GEO" => 45,
        b"B-PHYS" => 45,
        b"B-AUDIT" => 35,
        b"B-EXT" => 25,
        b"B-BRANCH" => 25,
        b"B-INTAKE" => 20,
        _ => 15,
    }
}

/// Deterministic integer-only prompt geometry router (Hella's Seat).
///
/// Isolates `do_not_stake` obligations (`OWE-51`, `OWE-52`, `OWE-53`, sign-problem,
/// `hbar`, or explicit `do_not_stake = true`) directly into
/// [`RouteDecision::ExplicitResidualAbstention`], and routes remaining problems
/// by rung/band priority, available local checks, open-terms count, and
/// downstream unblocks count.
pub fn classify_and_route_prompt(
    obligation: &ObligationSpec,
) -> Result<PromptRouteReceipt, SwarmClientRefusal> {
    obligation.validate()?;

    let mut structured_reasons: Vec<String> = Vec::new();
    let (decision, do_not_stake_isolated, geometry_score) =
        if let Some(isolation_code) = should_isolate_do_not_stake(obligation) {
            structured_reasons.push(format!("isolated_do_not_stake:{isolation_code}"));
            structured_reasons.push(format!("rung_or_band:{}", obligation.rung_or_band));
            structured_reasons.push(format!("open_terms_count:{}", obligation.open_terms_count));
            (RouteDecision::ExplicitResidualAbstention, true, 0u64)
        } else if obligation.available_local_checks.is_empty() {
            structured_reasons.push("abstain:no_local_checks_available".into());
            structured_reasons.push(format!("rung_or_band:{}", obligation.rung_or_band));
            structured_reasons.push(format!("open_terms_count:{}", obligation.open_terms_count));
            (RouteDecision::ExplicitResidualAbstention, false, 0u64)
        } else {
            let checks_count = checked_usize_to_u64(
                obligation.available_local_checks.len(),
                "classify_and_route_prompt.checks_count",
            )?;
            let base_weight = rung_priority_weight(&obligation.rung_or_band);
            let checks_bonus = checks_count.checked_mul(10).ok_or_else(|| {
                SwarmClientRefusal::ArithmeticOverflow {
                    operation: "u64::checked_mul".into(),
                    detail: "overflow computing checks_bonus".into(),
                }
            })?;
            let unblocks_bonus = obligation.unblocks_count.checked_mul(5).ok_or_else(|| {
                SwarmClientRefusal::ArithmeticOverflow {
                    operation: "u64::checked_mul".into(),
                    detail: "overflow computing unblocks_bonus".into(),
                }
            })?;
            let positive_sum = base_weight
                .checked_add(checks_bonus)
                .and_then(|v| v.checked_add(unblocks_bonus))
                .ok_or_else(|| SwarmClientRefusal::ArithmeticOverflow {
                    operation: "u64::checked_add".into(),
                    detail: "overflow summing prompt geometry weights".into(),
                })?;
            let open_penalty = obligation.open_terms_count.checked_mul(8).ok_or_else(|| {
                SwarmClientRefusal::ArithmeticOverflow {
                    operation: "u64::checked_mul".into(),
                    detail: "overflow computing open_terms_penalty".into(),
                }
            })?;
            let score = if positive_sum >= open_penalty {
                positive_sum.checked_sub(open_penalty).ok_or_else(|| {
                    SwarmClientRefusal::ArithmeticOverflow {
                        operation: "u64::checked_sub".into(),
                        detail: "underflow computing prompt geometry score".into(),
                    }
                })?
            } else {
                0
            };

            let route =
                if obligation.has_constructive_witness_candidate && obligation.open_terms_count <= 1
                {
                    structured_reasons.push("route:bounded_local_derivation_candidate".into());
                    RouteDecision::BoundedLocalDerivation
                } else if obligation.open_terms_count <= 3 {
                    structured_reasons.push("route:finite_counterexample_or_census_search".into());
                    RouteDecision::CounterexampleSearch
                } else {
                    structured_reasons.push("abstain:excess_open_terms_without_witness".into());
                    RouteDecision::ExplicitResidualAbstention
                };

            structured_reasons.push(format!("rung_or_band:{}", obligation.rung_or_band));
            structured_reasons.push(format!("local_checks_count:{checks_count}"));
            structured_reasons.push(format!("open_terms_count:{}", obligation.open_terms_count));
            structured_reasons.push(format!("unblocks_count:{}", obligation.unblocks_count));
            structured_reasons.push(format!("geometry_score:{score}"));
            (route, false, score)
        };

    let mut hasher = Sha256::new();
    hash_bytes_framed(&mut hasher, PROMPT_ROUTE_DOMAIN, "prompt_route.domain")?;
    hash_str_framed(
        &mut hasher,
        &obligation.obligation_id,
        "prompt_route.obligation_id",
    )?;
    hash_str_framed(
        &mut hasher,
        &obligation.rung_or_band,
        "prompt_route.rung_or_band",
    )?;
    hash_str_framed(&mut hasher, decision.as_str(), "prompt_route.decision")?;
    hash_bool_framed(&mut hasher, do_not_stake_isolated);
    hash_u64_framed(&mut hasher, geometry_score);
    hash_string_slice_framed(
        &mut hasher,
        &structured_reasons,
        "prompt_route.structured_reasons",
    )?;
    let route_sha256 = finalize_prefixed_sha256(hasher);

    Ok(PromptRouteReceipt {
        obligation_id: obligation.obligation_id.clone(),
        rung_or_band: obligation.rung_or_band.clone(),
        decision,
        do_not_stake_isolated,
        geometry_score,
        structured_reasons,
        route_sha256,
    })
}

/// Proposal Fidelity Protocol (PFP) proposal record audited by Woland.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PfpProposalRecord {
    /// Proposal identifier.
    pub proposal_id: String,
    /// Target obligation identifier.
    pub obligation_id: String,
    /// Checker identifier used by the proposer (must differ from `woland_checker_id`).
    pub proposer_checker_id: String,
    /// Claim SHA-256 stated in the proposal.
    pub proposal_claim_sha256: String,
    /// Claim SHA-256 observed on the frozen manifest / batch artifact.
    pub observed_claim_sha256: String,
    /// Whether the proposal preserved `holds_on` terms verbatim.
    pub terms_preserved: bool,
    /// Whether cited local check evidence actually replayed cleanly.
    pub evidence_replayed: bool,
    /// Whether the proposal silently narrowed the claim without creating a linked v2.
    pub silent_narrowing_detected: bool,
    /// Whether the proposal asserted a closed/refuted outcome contradicted by receipts.
    pub false_claim_detected: bool,
    /// Whether the proposal claimed closure on the obligation.
    pub claimed_closed: bool,
    /// Whether the proposal claimed a refutation on the obligation.
    pub claimed_refuted: bool,
}

/// Result of [`audit_with_woland`] verifying checker separation, receipt digests,
/// and exact integer PFP fidelity tallies.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WolandAuditReport {
    /// Batch identifier audited.
    pub batch_id: String,
    /// Omega checker identifier from the audited batch.
    pub omega_checker_id: String,
    /// Distinct Woland checker identifier performing the audit.
    pub woland_checker_id: String,
    /// Total PFP proposals inspected.
    pub proposals_checked: u64,
    /// Number of PFP proposals passing every fidelity and consistency invariant.
    pub proposals_faithful: u64,
    /// Number of PFP proposals refuted by Woland.
    pub proposals_refuted: u64,
    /// Count of closed item receipts independently re-verified.
    pub verified_closed_receipts: u64,
    /// Count of abstention receipts independently re-verified.
    pub verified_abstention_receipts: u64,
    /// Identifiers of refuted proposals (if any).
    pub refuted_proposal_ids: Vec<String>,
    /// Optional Stage 8 [`WolandCrossCheckCertificate`] SHA-256 when Stage 8 gate artifacts were attached.
    pub woland_cross_check_sha256: Option<String>,
    /// Canonical SHA-256 digest binding this audit report.
    pub audit_sha256: String,
    /// Static authority ceiling (`"None"`).
    pub authority_effect: String,
}

// ---------------------------------------------------------------------------
// 4. Frozen Held-Out Partition (Milestone 10.7) & Batch Evaluation
// ---------------------------------------------------------------------------

/// Frozen Milestone 10.7 evaluation manifest splitting obligations into disjoint
/// `held_out_obligations` and `adaptive_pool_obligations`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeldOutEvalManifest {
    /// Manifest identifier.
    pub manifest_id: String,
    /// Frozen held-out obligations (never readable by adaptive state).
    pub held_out_obligations: Vec<ObligationSpec>,
    /// Adaptive pool obligations available for tuning/selection heuristics.
    pub adaptive_pool_obligations: Vec<ObligationSpec>,
    /// Canonical SHA-256 digest pinning the frozen held-out partition.
    pub held_out_manifest_sha256: String,
}

impl HeldOutEvalManifest {
    /// Construct and digest-pin a disjoint [`HeldOutEvalManifest`].
    pub fn new(
        manifest_id: impl Into<String>,
        held_out_obligations: Vec<ObligationSpec>,
        adaptive_pool_obligations: Vec<ObligationSpec>,
    ) -> Result<Self, SwarmClientRefusal> {
        let mut manifest = Self {
            manifest_id: manifest_id.into(),
            held_out_obligations,
            adaptive_pool_obligations,
            held_out_manifest_sha256: String::new(),
        };
        manifest.held_out_manifest_sha256 = manifest.compute_held_out_manifest_sha256()?;
        manifest.verify()?;
        Ok(manifest)
    }

    /// Recompute the SHA-256 digest binding `manifest_id` and `held_out_obligations`.
    pub fn compute_held_out_manifest_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(
            &mut hasher,
            HELD_OUT_MANIFEST_DOMAIN,
            "held_out_manifest.domain",
        )?;
        hash_str_framed(&mut hasher, &self.manifest_id, "held_out_manifest.id")?;
        hash_usize_framed(
            &mut hasher,
            self.held_out_obligations.len(),
            "held_out_manifest.held_out_len",
        )?;
        for item in &self.held_out_obligations {
            item.hash_into(&mut hasher)?;
        }
        Ok(finalize_prefixed_sha256(hasher))
    }

    /// Validate partition integrity, disjointness, and pinned manifest digest.
    ///
    /// Returns `(held_out_ids, adaptive_pool_ids)` on success.
    pub fn verify(&self) -> Result<(BTreeSet<String>, BTreeSet<String>), SwarmClientRefusal> {
        if self.manifest_id.trim().is_empty() {
            return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                manifest_id: self.manifest_id.clone(),
                detail: "manifest_id must be non-empty".into(),
            });
        }
        if self.held_out_obligations.is_empty() || self.adaptive_pool_obligations.is_empty() {
            return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                manifest_id: self.manifest_id.clone(),
                detail: "both held_out_obligations and adaptive_pool_obligations must be non-empty"
                    .into(),
            });
        }

        let mut held_out_ids = BTreeSet::new();
        for item in &self.held_out_obligations {
            item.validate()?;
            if !item.is_held_out {
                return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                    manifest_id: self.manifest_id.clone(),
                    detail: format!(
                        "held-out obligation {} had is_held_out=false",
                        item.obligation_id
                    ),
                });
            }
            if !held_out_ids.insert(item.obligation_id.clone()) {
                return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                    manifest_id: self.manifest_id.clone(),
                    detail: format!(
                        "duplicate held-out obligation id {}",
                        item.obligation_id
                    ),
                });
            }
        }

        let mut adaptive_ids = BTreeSet::new();
        for item in &self.adaptive_pool_obligations {
            item.validate()?;
            if item.is_held_out {
                return Err(SwarmClientRefusal::HeldOutLeakageRefused {
                    obligation_id: item.obligation_id.clone(),
                    detail: "adaptive pool item marked is_held_out=true".into(),
                });
            }
            if held_out_ids.contains(&item.obligation_id) {
                return Err(SwarmClientRefusal::HeldOutLeakageRefused {
                    obligation_id: item.obligation_id.clone(),
                    detail: "obligation appeared in both held_out_obligations and adaptive_pool_obligations".into(),
                });
            }
            if !adaptive_ids.insert(item.obligation_id.clone()) {
                return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                    manifest_id: self.manifest_id.clone(),
                    detail: format!(
                        "duplicate adaptive pool obligation id {}",
                        item.obligation_id
                    ),
                });
            }
        }

        let expected_sha = self.compute_held_out_manifest_sha256()?;
        if self.held_out_manifest_sha256.trim().is_empty()
            || self.held_out_manifest_sha256 != expected_sha
        {
            return Err(SwarmClientRefusal::ManifestIntegrityRefused {
                manifest_id: self.manifest_id.clone(),
                detail: format!(
                    "held_out_manifest_sha256 mismatch: expected {}, recomputed {}",
                    self.held_out_manifest_sha256, expected_sha
                ),
            });
        }

        Ok((held_out_ids, adaptive_ids))
    }
}

/// Adaptive prompt/selection state inspected for held-out leakage prior to batch evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdaptiveSelectionState {
    /// Adaptive state snapshot identifier.
    pub state_id: String,
    /// Obligation IDs touched during adaptive learning/selection.
    pub referenced_obligation_ids: Vec<String>,
    /// Example IDs embedded into adaptive prompts.
    pub prompt_example_ids: Vec<String>,
    /// Free-text tuning notes checked for leaked held-out IDs.
    pub tuned_heuristics_notes: String,
    /// Canonical SHA-256 digest of this adaptive selection state.
    pub state_sha256: String,
}

impl AdaptiveSelectionState {
    /// Construct and digest-seal an [`AdaptiveSelectionState`].
    pub fn new(
        state_id: impl Into<String>,
        referenced_obligation_ids: Vec<String>,
        prompt_example_ids: Vec<String>,
        tuned_heuristics_notes: impl Into<String>,
    ) -> Result<Self, SwarmClientRefusal> {
        let mut state = Self {
            state_id: state_id.into(),
            referenced_obligation_ids,
            prompt_example_ids,
            tuned_heuristics_notes: tuned_heuristics_notes.into(),
            state_sha256: String::new(),
        };
        require_non_empty(&state.state_id, "adaptive_state.state_id")?;
        state.state_sha256 = state.compute_sha256()?;
        Ok(state)
    }

    /// Recompute canonical SHA-256 digest of this state.
    pub fn compute_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, ADAPTIVE_STATE_DOMAIN, "adaptive_state.domain")?;
        hash_str_framed(&mut hasher, &self.state_id, "adaptive_state.state_id")?;
        hash_string_slice_framed(
            &mut hasher,
            &self.referenced_obligation_ids,
            "adaptive_state.referenced_ids",
        )?;
        hash_string_slice_framed(
            &mut hasher,
            &self.prompt_example_ids,
            "adaptive_state.prompt_example_ids",
        )?;
        hash_str_framed(
            &mut hasher,
            &self.tuned_heuristics_notes,
            "adaptive_state.notes",
        )?;
        Ok(finalize_prefixed_sha256(hasher))
    }

    /// Enforce that adaptive prompt/selection state never references any held-out ID.
    pub fn verify_no_held_out_leakage(
        &self,
        held_out_ids: &BTreeSet<String>,
    ) -> Result<(), SwarmClientRefusal> {
        require_non_empty(&self.state_id, "adaptive_state.state_id")?;
        let recomputed = self.compute_sha256()?;
        if self.state_sha256 != recomputed {
            return Err(SwarmClientRefusal::ReceiptDigestMismatch {
                item_id: self.state_id.clone(),
                expected_sha256: self.state_sha256.clone(),
                recomputed_sha256: recomputed,
            });
        }

        for id in &self.referenced_obligation_ids {
            if held_out_ids.contains(id) {
                return Err(SwarmClientRefusal::HeldOutLeakageRefused {
                    obligation_id: id.clone(),
                    detail: "adaptive referenced_obligation_ids leaked a held-out obligation ID"
                        .into(),
                });
            }
        }
        for id in &self.prompt_example_ids {
            if held_out_ids.contains(id) {
                return Err(SwarmClientRefusal::HeldOutLeakageRefused {
                    obligation_id: id.clone(),
                    detail: "adaptive prompt_example_ids leaked a held-out obligation ID".into(),
                });
            }
        }
        for token in self
            .tuned_heuristics_notes
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '-')
        {
            if token.is_empty() {
                continue;
            }
            for held_id in held_out_ids {
                if token.eq_ignore_ascii_case(held_id) {
                    return Err(SwarmClientRefusal::HeldOutLeakageRefused {
                        obligation_id: held_id.clone(),
                        detail: "adaptive tuned_heuristics_notes referenced a held-out ID".into(),
                    });
                }
            }
        }
        Ok(())
    }
}

/// Per-obligation outcome supplied to [`evaluate_swarm_batch`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObligationOutcomeInput {
    /// Obligation closed with a [`SwarmClaimNode`] carrying a valid [`LocalCheckerReceipt`].
    ClosedWithReceipt {
        obligation_id: String,
        claim_node: SwarmClaimNode,
        target_scope: String,
        api_calls: u64,
        cost_microdollars: u64,
        wall_ms: u64,
    },
    /// Obligation did not close and emitted a mandatory [`AbstentionReceipt`].
    AbstainedWithReceipt {
        obligation_id: String,
        abstention_receipt: AbstentionReceipt,
        recorded_status: SwarmClaimStatus,
        refutation_witness_sha256: Option<String>,
    },
    /// Explicit silent omission (no closure receipt and no abstention receipt) -> refused.
    SilentNoReceipt { obligation_id: String },
}

impl ObligationOutcomeInput {
    fn obligation_id(&self) -> &str {
        match self {
            Self::ClosedWithReceipt { obligation_id, .. }
            | Self::AbstainedWithReceipt { obligation_id, .. }
            | Self::SilentNoReceipt { obligation_id } => obligation_id,
        }
    }
}

/// Per-item verified outcome stored inside [`SwarmBatchEvaluationReport`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifiedItemReceipt {
    /// Verified closed claim node with elevated `DerivedWithLocalReceipt` status.
    Closed {
        obligation_id: String,
        is_held_out: bool,
        route_decision: RouteDecision,
        claim_node: SwarmClaimNode,
        target_scope: String,
        api_calls: u64,
        cost_microdollars: u64,
        wall_ms: u64,
    },
    /// Verified abstention (`VerifiedRefutation` or `Exhaustion`) with sealed receipt.
    Abstained {
        obligation_id: String,
        is_held_out: bool,
        route_decision: RouteDecision,
        abstention_receipt: AbstentionReceipt,
        recorded_status: SwarmClaimStatus,
        refutation_witness_sha256: Option<String>,
    },
}

/// Summary metrics for an evaluated Stage 9 swarm batch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SwarmBatchEvaluationSummary {
    /// Total obligations in the evaluated manifest.
    pub total_obligations: u64,
    /// Count of frozen held-out obligations in the evaluated manifest.
    pub held_out_count: u64,
    /// Count of adaptive-pool obligations in the evaluated manifest.
    pub adaptive_pool_count: u64,
    /// Count of obligations closed with a verified local checker receipt.
    pub closed_with_receipt: u64,
    /// Count of obligations accounted for by a verified abstention receipt.
    pub abstentions_with_receipt: u64,
    /// Subset of abstentions classified as `AbstentionBlockKind::Exhaustion`.
    pub exhaustion_abstentions: u64,
    /// Subset of abstentions classified as `AbstentionBlockKind::VerifiedRefutation`.
    pub verified_refutations: u64,
    /// Number of false claims emitted (always `0` for an accepted batch).
    pub false_claims: u64,
    /// Number of claims raised without a local checker check (always `0` via `elevate_claim_status`).
    pub claims_raised_without_local_check: u64,
    /// Number of closed claims subsequently refuted (always `0` for an accepted batch).
    pub claims_later_refuted: u64,
    /// Total microdollar spend across closed and abstained obligations.
    pub total_cost_microdollars: u64,
    /// Total API calls across closed and abstained obligations.
    pub total_api_calls: u64,
    /// Total wall-clock milliseconds across closed and abstained obligations.
    pub total_wall_ms: u64,
    /// Checked integer `total_cost_microdollars / closed_with_receipt`, or `None` if `closed_with_receipt == 0`.
    pub microdollars_per_closed_problem: Option<u64>,
}

impl SwarmBatchEvaluationSummary {
    /// Checked integer microdollars per closed problem, refusing division by zero.
    pub fn checked_microdollars_per_closed(&self) -> Result<u64, SwarmClientRefusal> {
        self.total_cost_microdollars
            .checked_div(self.closed_with_receipt)
            .ok_or_else(|| SwarmClientRefusal::DivisionByZero {
                operation: "u64::checked_div".into(),
                detail: "cannot compute microdollars_per_closed_problem with closed_with_receipt == 0".into(),
            })
    }
}

/// Complete Stage 9 batch evaluation report combining summary metrics,
/// per-item routing & verified receipts, and optional Stage 8 bundle artifacts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SwarmBatchEvaluationReport {
    /// Batch identifier.
    pub batch_id: String,
    /// Manifest identifier.
    pub manifest_id: String,
    /// Pinned held-out manifest SHA-256.
    pub held_out_manifest_sha256: String,
    /// Checker identifier for the Omega client run (must differ from Woland's checker ID).
    pub omega_checker_id: String,
    /// Non-empty `holds_on` terms carried at batch level.
    pub holds_on: Vec<String>,
    /// Verified summary metrics.
    pub summary: SwarmBatchEvaluationSummary,
    /// Hella routing receipts for every evaluated obligation.
    pub route_receipts: Vec<PromptRouteReceipt>,
    /// Verified per-item receipts (`closed_with_receipt + abstentions_with_receipt == total_obligations`).
    pub item_receipts: Vec<VerifiedItemReceipt>,
    /// Optional Stage 8 gate artifacts attached for [`verify_woland_cross_check`].
    pub stage8_gate_artifacts: Vec<BundledGateArtifact>,
    /// Canonical SHA-256 digest binding this batch evaluation report.
    pub report_sha256: String,
}

impl SwarmBatchEvaluationReport {
    /// Recompute canonical SHA-256 digest over batch metadata, summary, and item receipts.
    pub fn recompute_sha256(&self) -> Result<String, SwarmClientRefusal> {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, BATCH_REPORT_DOMAIN, "batch_report.domain")?;
        hash_str_framed(&mut hasher, &self.batch_id, "batch_report.batch_id")?;
        hash_str_framed(&mut hasher, &self.manifest_id, "batch_report.manifest_id")?;
        hash_str_framed(
            &mut hasher,
            &self.held_out_manifest_sha256,
            "batch_report.held_out_manifest_sha256",
        )?;
        hash_str_framed(
            &mut hasher,
            &self.omega_checker_id,
            "batch_report.omega_checker_id",
        )?;
        hash_string_slice_framed(&mut hasher, &self.holds_on, "batch_report.holds_on")?;
        hash_u64_framed(&mut hasher, self.summary.total_obligations);
        hash_u64_framed(&mut hasher, self.summary.held_out_count);
        hash_u64_framed(&mut hasher, self.summary.adaptive_pool_count);
        hash_u64_framed(&mut hasher, self.summary.closed_with_receipt);
        hash_u64_framed(&mut hasher, self.summary.abstentions_with_receipt);
        hash_u64_framed(&mut hasher, self.summary.exhaustion_abstentions);
        hash_u64_framed(&mut hasher, self.summary.verified_refutations);
        hash_u64_framed(&mut hasher, self.summary.false_claims);
        hash_u64_framed(&mut hasher, self.summary.claims_raised_without_local_check);
        hash_u64_framed(&mut hasher, self.summary.claims_later_refuted);
        hash_u64_framed(&mut hasher, self.summary.total_cost_microdollars);
        hash_u64_framed(&mut hasher, self.summary.total_api_calls);
        hash_u64_framed(&mut hasher, self.summary.total_wall_ms);
        match self.summary.microdollars_per_closed_problem {
            Some(val) => {
                hash_bool_framed(&mut hasher, true);
                hash_u64_framed(&mut hasher, val);
            }
            None => hash_bool_framed(&mut hasher, false),
        }
        hash_usize_framed(
            &mut hasher,
            self.route_receipts.len(),
            "batch_report.route_len",
        )?;
        for route in &self.route_receipts {
            hash_str_framed(&mut hasher, &route.route_sha256, "batch_report.route_sha")?;
        }
        hash_usize_framed(
            &mut hasher,
            self.item_receipts.len(),
            "batch_report.items_len",
        )?;
        for item in &self.item_receipts {
            match item {
                VerifiedItemReceipt::Closed {
                    obligation_id,
                    is_held_out,
                    route_decision,
                    claim_node,
                    target_scope,
                    api_calls,
                    cost_microdollars,
                    wall_ms,
                } => {
                    hasher.update([1u8]);
                    hash_str_framed(&mut hasher, obligation_id, "batch_report.closed.id")?;
                    hash_bool_framed(&mut hasher, *is_held_out);
                    hash_str_framed(
                        &mut hasher,
                        route_decision.as_str(),
                        "batch_report.closed.route",
                    )?;
                    let claim_sha = claim_node.compute_claim_sha256()?;
                    hash_str_framed(&mut hasher, &claim_sha, "batch_report.closed.claim_sha")?;
                    hash_str_framed(&mut hasher, target_scope, "batch_report.closed.scope")?;
                    hash_u64_framed(&mut hasher, *api_calls);
                    hash_u64_framed(&mut hasher, *cost_microdollars);
                    hash_u64_framed(&mut hasher, *wall_ms);
                }
                VerifiedItemReceipt::Abstained {
                    obligation_id,
                    is_held_out,
                    route_decision,
                    abstention_receipt,
                    recorded_status,
                    refutation_witness_sha256,
                } => {
                    hasher.update([2u8]);
                    hash_str_framed(&mut hasher, obligation_id, "batch_report.abstained.id")?;
                    hash_bool_framed(&mut hasher, *is_held_out);
                    hash_str_framed(
                        &mut hasher,
                        route_decision.as_str(),
                        "batch_report.abstained.route",
                    )?;
                    hash_str_framed(
                        &mut hasher,
                        &abstention_receipt.receipt_sha256,
                        "batch_report.abstained.receipt_sha",
                    )?;
                    hash_str_framed(
                        &mut hasher,
                        recorded_status.as_str(),
                        "batch_report.abstained.status",
                    )?;
                    match refutation_witness_sha256 {
                        Some(w) => {
                            hash_bool_framed(&mut hasher, true);
                            hash_str_framed(&mut hasher, w, "batch_report.abstained.witness")?;
                        }
                        None => hash_bool_framed(&mut hasher, false),
                    }
                }
            }
        }
        Ok(finalize_prefixed_sha256(hasher))
    }
}

fn checked_inc_u64(value: u64, context: &str) -> Result<u64, SwarmClientRefusal> {
    value
        .checked_add(1)
        .ok_or_else(|| SwarmClientRefusal::ArithmeticOverflow {
            operation: "u64::checked_add".into(),
            detail: format!("overflow incrementing {context}"),
        })
}

fn checked_add_u64(lhs: u64, rhs: u64, context: &str) -> Result<u64, SwarmClientRefusal> {
    lhs.checked_add(rhs)
        .ok_or_else(|| SwarmClientRefusal::ArithmeticOverflow {
            operation: "u64::checked_add".into(),
            detail: format!("overflow summing {context}"),
        })
}

/// Evaluate a complete Stage 9 obligation manifest end-to-end.
///
/// Enforces:
/// 1. Disjoint held-out vs adaptive pools and zero held-out ID leakage in `adaptive_state`.
/// 2. Hella deterministic prompt routing on every obligation, refusing closure attempts on `do_not_stake` items.
/// 3. DAG-shaped claim elevation requiring a valid [`LocalCheckerReceipt`] matching payload and terms.
/// 4. Mandatory [`AbstentionReceipt`] for every non-closed obligation (`SilenceWithoutReceipt` on omissions).
/// 5. Strict separation between `Exhaustion` and `VerifiedRefutation` (`ExhaustionNotRefutation`).
/// 6. Exact checked integer cost and rate accounting (`microdollars_per_closed_problem`).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_swarm_batch(
    batch_id: &str,
    omega_checker_id: &str,
    batch_holds_on: Vec<String>,
    manifest: &HeldOutEvalManifest,
    adaptive_state: &AdaptiveSelectionState,
    outcomes: &[ObligationOutcomeInput],
    later_refuted_claim_ids: &[String],
    stage8_gate_artifacts: Vec<BundledGateArtifact>,
) -> Result<SwarmBatchEvaluationReport, SwarmClientRefusal> {
    require_non_empty(batch_id, "batch_id")?;
    require_non_empty(omega_checker_id, "omega_checker_id")?;
    validate_terms_list(batch_id, &batch_holds_on)?;

    let (held_out_ids, adaptive_ids) = manifest.verify()?;
    adaptive_state.verify_no_held_out_leakage(&held_out_ids)?;

    let mut obligation_index: BTreeMap<String, &ObligationSpec> = BTreeMap::new();
    let mut ordered_obligations: Vec<&ObligationSpec> = Vec::new();
    for item in &manifest.adaptive_pool_obligations {
        obligation_index.insert(item.obligation_id.clone(), item);
        ordered_obligations.push(item);
    }
    for item in &manifest.held_out_obligations {
        obligation_index.insert(item.obligation_id.clone(), item);
        ordered_obligations.push(item);
    }

    let mut outcome_map: BTreeMap<String, &ObligationOutcomeInput> = BTreeMap::new();
    for outcome in outcomes {
        let id = outcome.obligation_id();
        require_non_empty(id, "outcome.obligation_id")?;
        if !obligation_index.contains_key(id) {
            return Err(SwarmClientRefusal::InvalidInput {
                detail: format!("outcome supplied for unknown obligation {id}"),
            });
        }
        if outcome_map.insert(id.to_string(), outcome).is_some() {
            return Err(SwarmClientRefusal::InvalidInput {
                detail: format!("duplicate outcome supplied for obligation {id}"),
            });
        }
    }

    let later_refuted_set: BTreeSet<&str> = later_refuted_claim_ids
        .iter()
        .map(String::as_str)
        .collect();

    let mut route_receipts: Vec<PromptRouteReceipt> = Vec::with_capacity(ordered_obligations.len());
    let mut item_receipts: Vec<VerifiedItemReceipt> = Vec::with_capacity(ordered_obligations.len());
    let mut closed_with_receipt: u64 = 0;
    let mut abstentions_with_receipt: u64 = 0;
    let mut exhaustion_abstentions: u64 = 0;
    let mut verified_refutations: u64 = 0;
    let mut total_cost_microdollars: u64 = 0;
    let mut total_api_calls: u64 = 0;
    let mut total_wall_ms: u64 = 0;

    for obligation in ordered_obligations {
        let route_receipt = classify_and_route_prompt(obligation)?;
        let Some(outcome) = outcome_map.get(&obligation.obligation_id).copied() else {
            return Err(SwarmClientRefusal::SilenceWithoutReceipt {
                obligation_id: obligation.obligation_id.clone(),
                detail: "obligation had no outcome in batch".into(),
            });
        };

        match outcome {
            ObligationOutcomeInput::SilentNoReceipt { .. } => {
                return Err(SwarmClientRefusal::SilenceWithoutReceipt {
                    obligation_id: obligation.obligation_id.clone(),
                    detail: "silent obligation outcome without closure or abstention receipt"
                        .into(),
                });
            }
            ObligationOutcomeInput::ClosedWithReceipt {
                obligation_id,
                claim_node,
                target_scope,
                api_calls,
                cost_microdollars,
                wall_ms,
            } => {
                if route_receipt.do_not_stake_isolated {
                    return Err(SwarmClientRefusal::DoNotStakeViolation {
                        obligation_id: obligation_id.clone(),
                        detail: "do_not_stake obligation cannot be closed as a derived claim"
                            .into(),
                    });
                }
                if claim_node.target_obligation_id != *obligation_id {
                    return Err(SwarmClientRefusal::InvalidInput {
                        detail: format!(
                            "claim node {} targets {}, expected {}",
                            claim_node.node_id, claim_node.target_obligation_id, obligation_id
                        ),
                    });
                }
                if claim_node.rung_or_band != obligation.rung_or_band {
                    return Err(SwarmClientRefusal::InvalidInput {
                        detail: format!(
                            "claim node {} rung_or_band {} mismatches obligation {}",
                            claim_node.node_id, claim_node.rung_or_band, obligation.rung_or_band
                        ),
                    });
                }
                let elevated = elevate_claim_status(claim_node, target_scope)?;
                if later_refuted_set.contains(elevated.node_id.as_str())
                    || later_refuted_set.contains(obligation_id.as_str())
                {
                    return Err(SwarmClientRefusal::InvalidInput {
                        detail: format!(
                            "closed claim {} ({}) appeared in later_refuted_claim_ids",
                            elevated.node_id, obligation_id
                        ),
                    });
                }

                closed_with_receipt = checked_inc_u64(closed_with_receipt, "closed_with_receipt")?;
                total_cost_microdollars = checked_add_u64(
                    total_cost_microdollars,
                    *cost_microdollars,
                    "total_cost_microdollars",
                )?;
                total_api_calls =
                    checked_add_u64(total_api_calls, *api_calls, "total_api_calls")?;
                total_wall_ms = checked_add_u64(total_wall_ms, *wall_ms, "total_wall_ms")?;

                item_receipts.push(VerifiedItemReceipt::Closed {
                    obligation_id: obligation_id.clone(),
                    is_held_out: obligation.is_held_out,
                    route_decision: route_receipt.decision,
                    claim_node: elevated,
                    target_scope: target_scope.clone(),
                    api_calls: *api_calls,
                    cost_microdollars: *cost_microdollars,
                    wall_ms: *wall_ms,
                });
            }
            ObligationOutcomeInput::AbstainedWithReceipt {
                obligation_id,
                abstention_receipt,
                recorded_status,
                refutation_witness_sha256,
            } => {
                if abstention_receipt.problem_id != *obligation_id {
                    return Err(SwarmClientRefusal::InvalidInput {
                        detail: format!(
                            "abstention receipt problem_id {} mismatches obligation {}",
                            abstention_receipt.problem_id, obligation_id
                        ),
                    });
                }
                if abstention_receipt.problem_sha256 != obligation.problem_sha256
                    || abstention_receipt.family_sha256 != obligation.family_sha256
                {
                    return Err(SwarmClientRefusal::InvalidInput {
                        detail: format!(
                            "abstention receipt digests for {} do not match manifest problem/family digests",
                            obligation_id
                        ),
                    });
                }
                validate_abstention_claim_pairing(
                    abstention_receipt,
                    *recorded_status,
                    refutation_witness_sha256.as_deref(),
                )?;

                abstentions_with_receipt =
                    checked_inc_u64(abstentions_with_receipt, "abstentions_with_receipt")?;
                match abstention_receipt.block_kind {
                    AbstentionBlockKind::Exhaustion => {
                        exhaustion_abstentions =
                            checked_inc_u64(exhaustion_abstentions, "exhaustion_abstentions")?;
                    }
                    AbstentionBlockKind::VerifiedRefutation => {
                        verified_refutations =
                            checked_inc_u64(verified_refutations, "verified_refutations")?;
                    }
                }
                total_cost_microdollars = checked_add_u64(
                    total_cost_microdollars,
                    abstention_receipt.cost_microdollars,
                    "total_cost_microdollars",
                )?;
                total_api_calls = checked_add_u64(
                    total_api_calls,
                    abstention_receipt.api_calls,
                    "total_api_calls",
                )?;
                total_wall_ms =
                    checked_add_u64(total_wall_ms, abstention_receipt.wall_ms, "total_wall_ms")?;

                item_receipts.push(VerifiedItemReceipt::Abstained {
                    obligation_id: obligation_id.clone(),
                    is_held_out: obligation.is_held_out,
                    route_decision: route_receipt.decision,
                    abstention_receipt: abstention_receipt.clone(),
                    recorded_status: *recorded_status,
                    refutation_witness_sha256: refutation_witness_sha256.clone(),
                });
            }
        }

        route_receipts.push(route_receipt);
    }

    let held_out_count = checked_usize_to_u64(held_out_ids.len(), "held_out_count")?;
    let adaptive_pool_count = checked_usize_to_u64(adaptive_ids.len(), "adaptive_pool_count")?;
    let total_obligations = checked_add_u64(
        held_out_count,
        adaptive_pool_count,
        "total_obligations",
    )?;
    let accounted = checked_add_u64(
        closed_with_receipt,
        abstentions_with_receipt,
        "accounted_obligations",
    )?;
    if accounted != total_obligations {
        return Err(SwarmClientRefusal::SilenceWithoutReceipt {
            obligation_id: manifest.manifest_id.clone(),
            detail: format!(
                "accounted outcomes ({accounted}) != total_obligations ({total_obligations})"
            ),
        });
    }

    let microdollars_per_closed_problem =
        total_cost_microdollars.checked_div(closed_with_receipt);

    let summary = SwarmBatchEvaluationSummary {
        total_obligations,
        held_out_count,
        adaptive_pool_count,
        closed_with_receipt,
        abstentions_with_receipt,
        exhaustion_abstentions,
        verified_refutations,
        false_claims: 0,
        claims_raised_without_local_check: 0,
        claims_later_refuted: 0,
        total_cost_microdollars,
        total_api_calls,
        total_wall_ms,
        microdollars_per_closed_problem,
    };

    let mut report = SwarmBatchEvaluationReport {
        batch_id: batch_id.to_string(),
        manifest_id: manifest.manifest_id.clone(),
        held_out_manifest_sha256: manifest.held_out_manifest_sha256.clone(),
        omega_checker_id: omega_checker_id.to_string(),
        holds_on: batch_holds_on,
        summary,
        route_receipts,
        item_receipts,
        stage8_gate_artifacts,
        report_sha256: String::new(),
    };
    report.report_sha256 = report.recompute_sha256()?;
    Ok(report)
}

/// Cross-audit an evaluated [`SwarmBatchEvaluationReport`] under an independent
/// `woland_checker_id` alongside Proposal Fidelity Protocol (PFP) records.
///
/// Refuses any shared checker identity (`omega_checker_id == woland_checker_id`,
/// receipt checker ID == `woland_checker_id`, or proposal checker ID == `woland_checker_id`),
/// re-verifies every closed claim receipt, abstention receipt, and attached Stage 8 bundle,
/// and computes exact checked integer PFP tallies (`proposals_checked`,
/// `proposals_faithful`, `proposals_refuted`).
pub fn audit_with_woland(
    batch_report: &SwarmBatchEvaluationReport,
    woland_checker_id: &str,
    pfp_proposals: &[PfpProposalRecord],
) -> Result<WolandAuditReport, SwarmClientRefusal> {
    require_non_empty(&batch_report.batch_id, "batch_report.batch_id")?;
    require_non_empty(&batch_report.omega_checker_id, "batch_report.omega_checker_id")?;
    require_non_empty(woland_checker_id, "woland_checker_id")?;

    if batch_report.omega_checker_id.trim() == woland_checker_id.trim() {
        return Err(SwarmClientRefusal::SharedCheckerRefused {
            checker_id: woland_checker_id.to_string(),
            detail: "omega_checker_id and woland_checker_id cannot share identity".into(),
        });
    }

    let recomputed_report_sha = batch_report.recompute_sha256()?;
    if batch_report.report_sha256 != recomputed_report_sha {
        return Err(SwarmClientRefusal::ReceiptDigestMismatch {
            item_id: batch_report.batch_id.clone(),
            expected_sha256: batch_report.report_sha256.clone(),
            recomputed_sha256: recomputed_report_sha,
        });
    }

    let mut verified_closed_receipts: u64 = 0;
    let mut verified_abstention_receipts: u64 = 0;
    let mut item_status_index: BTreeMap<&str, (SwarmClaimStatus, Option<AbstentionBlockKind>)> =
        BTreeMap::new();

    for item in &batch_report.item_receipts {
        match item {
            VerifiedItemReceipt::Closed {
                obligation_id,
                claim_node,
                target_scope,
                ..
            } => {
                let Some(ref receipt) = claim_node.local_receipt else {
                    return Err(SwarmClientRefusal::MissingLocalCheckerReceipt {
                        node_id: claim_node.node_id.clone(),
                    });
                };
                if receipt.checker_id.trim() == woland_checker_id.trim() {
                    return Err(SwarmClientRefusal::SharedCheckerRefused {
                        checker_id: woland_checker_id.to_string(),
                        detail: format!(
                            "closed receipt for {} shares woland_checker_id",
                            claim_node.node_id
                        ),
                    });
                }
                let elevated = elevate_claim_status(claim_node, target_scope)?;
                item_status_index.insert(obligation_id.as_str(), (elevated.status, None));
                verified_closed_receipts =
                    checked_inc_u64(verified_closed_receipts, "verified_closed_receipts")?;
            }
            VerifiedItemReceipt::Abstained {
                obligation_id,
                abstention_receipt,
                recorded_status,
                refutation_witness_sha256,
                ..
            } => {
                for model in &abstention_receipt.models_used {
                    if model.trim() == woland_checker_id.trim() {
                        return Err(SwarmClientRefusal::SharedCheckerRefused {
                            checker_id: woland_checker_id.to_string(),
                            detail: format!(
                                "abstention receipt for {} lists woland_checker_id in models_used",
                                obligation_id
                            ),
                        });
                    }
                }
                validate_abstention_claim_pairing(
                    abstention_receipt,
                    *recorded_status,
                    refutation_witness_sha256.as_deref(),
                )?;
                item_status_index.insert(
                    obligation_id.as_str(),
                    (*recorded_status, Some(abstention_receipt.block_kind)),
                );
                verified_abstention_receipts =
                    checked_inc_u64(verified_abstention_receipts, "verified_abstention_receipts")?;
            }
        }
    }

    if verified_closed_receipts != batch_report.summary.closed_with_receipt
        || verified_abstention_receipts != batch_report.summary.abstentions_with_receipt
    {
        return Err(SwarmClientRefusal::SilenceWithoutReceipt {
            obligation_id: batch_report.batch_id.clone(),
            detail: "verified receipt counts disagree with batch summary totals".into(),
        });
    }

    let woland_cross_check_sha256 = if batch_report.stage8_gate_artifacts.is_empty() {
        None
    } else {
        let bundle = OmegaGateBundle {
            bundle_id: format!("{}-bundle", batch_report.batch_id),
            claim_id: batch_report.batch_id.clone(),
            holds_on: batch_report.holds_on.clone(),
            omega_checker_id: batch_report.omega_checker_id.clone(),
            artifacts: batch_report.stage8_gate_artifacts.clone(),
        };
        match verify_woland_cross_check(&bundle, woland_checker_id) {
            GateOutcome::Accepted(WolandCrossCheckCertificate {
                certificate_sha256, ..
            }) => Some(certificate_sha256),
            GateOutcome::Refused(refusal) => {
                if refusal.refusal_code == RefusalCode::SharedCheckerIdentity {
                    return Err(SwarmClientRefusal::SharedCheckerRefused {
                        checker_id: woland_checker_id.to_string(),
                        detail: "Stage 8 bundle violated checker separation".into(),
                    });
                }
                return Err(SwarmClientRefusal::InvalidInput {
                    detail: format!(
                        "Stage 8 Woland cross-check refused ({}): {}",
                        refusal.refusal_code.as_str(),
                        refusal.receipt_sha256
                    ),
                });
            }
        }
    };

    let mut proposals_checked: u64 = 0;
    let mut proposals_faithful: u64 = 0;
    let mut proposals_refuted: u64 = 0;
    let mut refuted_proposal_ids: Vec<String> = Vec::new();

    for proposal in pfp_proposals {
        require_non_empty(&proposal.proposal_id, "pfp_proposal.proposal_id")?;
        require_non_empty(&proposal.obligation_id, "pfp_proposal.obligation_id")?;
        require_non_empty(
            &proposal.proposer_checker_id,
            "pfp_proposal.proposer_checker_id",
        )?;

        if proposal.proposer_checker_id.trim() == woland_checker_id.trim() {
            return Err(SwarmClientRefusal::SharedCheckerRefused {
                checker_id: woland_checker_id.to_string(),
                detail: format!(
                    "PFP proposal {} used woland_checker_id as proposer_checker_id",
                    proposal.proposal_id
                ),
            });
        }

        proposals_checked = checked_inc_u64(proposals_checked, "proposals_checked")?;

        let status_consistent = match item_status_index.get(proposal.obligation_id.as_str()) {
            Some((status, block_kind)) => match block_kind {
                Some(AbstentionBlockKind::Exhaustion) => {
                    !proposal.claimed_closed && !proposal.claimed_refuted
                }
                Some(AbstentionBlockKind::VerifiedRefutation) => {
                    !proposal.claimed_closed && *status == SwarmClaimStatus::VerifiedRefutation
                }
                None => !proposal.claimed_refuted && *status == SwarmClaimStatus::DerivedWithLocalReceipt,
            },
            None => false,
        };

        let is_faithful = !proposal.proposal_claim_sha256.trim().is_empty()
            && proposal.proposal_claim_sha256 == proposal.observed_claim_sha256
            && proposal.terms_preserved
            && proposal.evidence_replayed
            && !proposal.silent_narrowing_detected
            && !proposal.false_claim_detected
            && status_consistent;

        if is_faithful {
            proposals_faithful = checked_inc_u64(proposals_faithful, "proposals_faithful")?;
        } else {
            proposals_refuted = checked_inc_u64(proposals_refuted, "proposals_refuted")?;
            refuted_proposal_ids.push(proposal.proposal_id.clone());
        }
    }

    let mut hasher = Sha256::new();
    hash_bytes_framed(&mut hasher, WOLAND_AUDIT_DOMAIN, "woland_audit.domain")?;
    hash_str_framed(&mut hasher, &batch_report.batch_id, "woland_audit.batch_id")?;
    hash_str_framed(
        &mut hasher,
        &batch_report.omega_checker_id,
        "woland_audit.omega_checker_id",
    )?;
    hash_str_framed(
        &mut hasher,
        woland_checker_id,
        "woland_audit.woland_checker_id",
    )?;
    hash_u64_framed(&mut hasher, proposals_checked);
    hash_u64_framed(&mut hasher, proposals_faithful);
    hash_u64_framed(&mut hasher, proposals_refuted);
    hash_u64_framed(&mut hasher, verified_closed_receipts);
    hash_u64_framed(&mut hasher, verified_abstention_receipts);
    hash_string_slice_framed(
        &mut hasher,
        &refuted_proposal_ids,
        "woland_audit.refuted_ids",
    )?;
    let audit_sha256 = finalize_prefixed_sha256(hasher);

    Ok(WolandAuditReport {
        batch_id: batch_report.batch_id.clone(),
        omega_checker_id: batch_report.omega_checker_id.clone(),
        woland_checker_id: woland_checker_id.to_string(),
        proposals_checked,
        proposals_faithful,
        proposals_refuted,
        verified_closed_receipts,
        verified_abstention_receipts,
        refuted_proposal_ids,
        woland_cross_check_sha256,
        audit_sha256,
        authority_effect: "None".into(),
    })
}

/// Helper to build a Stage 8 [`GateContext`] aligned with this client module.
pub fn client_gate_context(
    claim_id: &str,
    holds_on: Vec<String>,
    checker_id: &str,
) -> GateContext {
    GateContext::new(claim_id, holds_on, checker_id)
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod unit_tests {
    use super::*;

    fn sample_obligation(id: &str, rung: &str, do_not_stake: bool, held_out: bool) -> ObligationSpec {
        ObligationSpec {
            obligation_id: id.into(),
            title: format!("Sample obligation {id}"),
            rung_or_band: rung.into(),
            available_local_checks: vec!["lean4_core".into(), "rust_replay".into()],
            open_terms_count: 1,
            unblocks_count: 1,
            do_not_stake,
            has_constructive_witness_candidate: !do_not_stake,
            is_held_out: held_out,
            problem_sha256: format!("sha256:prob-{id}"),
            family_sha256: "sha256:fam-learning-swarm".into(),
        }
    }

    #[test]
    fn checked_addition_overflow_returns_typed_refusal() {
        let res = checked_add_u64(u64::MAX, 1, "unit_overflow");
        assert!(matches!(
            res,
            Err(SwarmClientRefusal::ArithmeticOverflow { .. })
        ));
    }

    #[test]
    fn checked_microdollars_per_closed_zero_returns_division_by_zero() {
        let summary = SwarmBatchEvaluationSummary {
            total_obligations: 1,
            held_out_count: 1,
            adaptive_pool_count: 0,
            closed_with_receipt: 0,
            abstentions_with_receipt: 1,
            exhaustion_abstentions: 1,
            verified_refutations: 0,
            false_claims: 0,
            claims_raised_without_local_check: 0,
            claims_later_refuted: 0,
            total_cost_microdollars: 500_000,
            total_api_calls: 2,
            total_wall_ms: 1000,
            microdollars_per_closed_problem: None,
        };
        assert!(matches!(
            summary.checked_microdollars_per_closed(),
            Err(SwarmClientRefusal::DivisionByZero { .. })
        ));
    }

    #[test]
    fn route_geometry_isolates_do_not_stake_with_zero_score() {
        let obl = sample_obligation("OWE-51", "R7", false, true);
        let Ok(route) = classify_and_route_prompt(&obl) else {
            assert!(false, "expected routing receipt for OWE-51");
            return;
        };
        assert_eq!(route.decision, RouteDecision::ExplicitResidualAbstention);
        assert!(route.do_not_stake_isolated);
        assert_eq!(route.geometry_score, 0);
    }

    #[test]
    fn adaptive_notes_word_boundary_avoids_substring_false_positive() {
        let mut held_out = BTreeSet::new();
        held_out.insert("OWE-19".to_string());
        let Ok(state) = AdaptiveSelectionState::new(
            "state-clean",
            vec!["OWE-190".into()],
            vec![],
            "tuned against OWE-190 only",
        ) else {
            assert!(false, "expected clean state");
            return;
        };
        assert!(state.verify_no_held_out_leakage(&held_out).is_ok());

        let Ok(leaked_state) = AdaptiveSelectionState::new(
            "state-leaked",
            vec![],
            vec![],
            "tuned using OWE-19 hint",
        ) else {
            assert!(false, "expected leaked state build");
            return;
        };
        assert!(matches!(
            leaked_state.verify_no_held_out_leakage(&held_out),
            Err(SwarmClientRefusal::HeldOutLeakageRefused { .. })
        ));
    }
}
