//! Finite reasoning gate checks and typed refusal receipts for Stage 8.
//!
//! Implements finite checks corresponding to:
//! - `DER-13002` (`descends_iff_fibre_constant`): report-fibre descent gate.
//! - `DER-13004` (`closure_iff` and `residue_iff`): joint report-family closure gate.
//! - `DER-13003` (`exact_iff_closed_zero`): closed-walk and spanning-forest cycle holonomy gate.
//! - `DER-160` + `DER-13000` + `DER-13001`: pointwise forall-along-the-record fiber determination
//!   (a pointwise operator on propositions relative to a supplied record map, not an agent mental
//!   state), claim-terms-receipt binding, and observation-origin custody deduplication, together
//!   with Woland cross-engine receipt verification.
//!
//! All arithmetic uses integer types (`usize`, `u64`, `i64`, `i128`) with checked operations.
//! Every refusal produces a deterministic SHA-256-bound [`GateRefusalReceipt`].
//!
//! AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

// Origin: omega_engine/crates_rs/omega_solvers/src/cert_reasoning_gates.rs
// Claim: urn:omega:crates_rs:omega-solvers:cert-reasoning-gates:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

const REFUSAL_HASH_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.refusal.v1";
const DESCENT_CERT_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.descent_cert.v1";
const CLOSURE_CERT_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.closure_cert.v1";
const HOLONOMY_CERT_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.holonomy_cert.v1";
const DETERMINATION_CERT_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.determination_cert.v1";
const WOLAND_CROSS_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.woland_cross_cert.v1";
const CLAIM_SPEC_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.claim_spec.v1";
const RECORD_FIBER_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.record_fiber.v1";
const LOCAL_RECEIPT_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.local_receipt.v1";
const ORIGIN_DIGEST_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.origin_digest.v1";
const CUSTODY_HOP_DOMAIN: &[u8] = b"omega.solvers.reasoning_gates.custody_hop.v1";
const OBSERVATIONS_COMMITMENT_DOMAIN: &[u8] =
    b"omega.solvers.reasoning_gates.observations_commitment.v1";
const WOLAND_BUNDLE_ARTIFACTS_DOMAIN: &[u8] =
    b"omega.solvers.reasoning_gates.woland_bundle_artifacts.v1";

/// Maximum finite place count accepted by [`check_holonomy_gate`] before bounded refusal.
pub const MAX_HOLONOMY_PLACES: usize = 65_536;
/// Maximum directed link count accepted by [`check_holonomy_gate`] before bounded refusal.
pub const MAX_HOLONOMY_LINKS: usize = 262_144;
/// Maximum explicit closed walk count accepted by [`check_holonomy_gate`] before bounded refusal.
pub const MAX_HOLONOMY_CLOSED_WALKS: usize = 65_536;
/// Maximum step count of any single explicit closed walk accepted by [`check_holonomy_gate`]
/// before a [`RefusalCode::DomainBoundExceeded`] refusal.
pub const MAX_HOLONOMY_WALK_STEPS: usize = 65_536;
/// Maximum step count summed (with `checked_add`) over every explicit closed walk accepted by
/// [`check_holonomy_gate`] before a [`RefusalCode::DomainBoundExceeded`] refusal.
pub const MAX_HOLONOMY_TOTAL_WALK_STEPS: usize = 262_144;

// ---------------------------------------------------------------------------
// Canonical deterministic byte-framed SHA-256 helpers (infallible, zero float)
// ---------------------------------------------------------------------------

fn hash_bytes_framed(hasher: &mut Sha256, bytes: &[u8]) {
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(len_u64.to_be_bytes());
    hasher.update(bytes);
}

fn hash_str_framed(hasher: &mut Sha256, text: &str) {
    hash_bytes_framed(hasher, text.as_bytes());
}

fn hash_usize_framed(hasher: &mut Sha256, value: usize) {
    let as_u64 = u64::try_from(value).unwrap_or(u64::MAX);
    hasher.update(as_u64.to_be_bytes());
}

fn hash_u64_framed(hasher: &mut Sha256, value: u64) {
    hasher.update(value.to_be_bytes());
}

fn hash_i64_framed(hasher: &mut Sha256, value: i64) {
    hasher.update(value.to_be_bytes());
}

fn hash_bool_framed(hasher: &mut Sha256, value: bool) {
    hasher.update([u8::from(value)]);
}

fn hash_string_slice_framed(hasher: &mut Sha256, items: &[String]) {
    hash_usize_framed(hasher, items.len());
    for item in items {
        hash_str_framed(hasher, item);
    }
}

fn finalize_prefixed_sha256(hasher: Sha256) -> String {
    let digest = hex::encode(hasher.finalize());
    format!("sha256:{digest}")
}

// ---------------------------------------------------------------------------
// Shared gate taxonomy, refusal codes, witness payloads, and outcomes
// ---------------------------------------------------------------------------

/// Identifier of the Stage 8 reasoning gate emitting a certificate or refusal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum GateKind {
    /// `DER-13002`: report-fibre descent check (`descends_iff_fibre_constant`).
    Descent,
    /// `DER-13004`: joint report-family closure check (`closure_iff` / `residue_iff`).
    Closure,
    /// `DER-13003`: closed-walk and spanning-forest cycle holonomy check (`exact_iff_closed_zero`).
    Holonomy,
    /// `DER-160` + `DER-13000` + `DER-13001`: record-fiber determination, claim-receipt, and custody gate.
    DeterminationClaimCustody,
    /// Cross-engine verification of an Omega gate bundle under an independent Woland checker ID.
    WolandCrossCheck,
}

impl GateKind {
    /// Canonical stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Descent => "DER-13002:descent",
            Self::Closure => "DER-13004:closure",
            Self::Holonomy => "DER-13003:holonomy",
            Self::DeterminationClaimCustody => "DER-160+13000+13001:determination_claim_custody",
            Self::WolandCrossCheck => "woland_cross_check",
        }
    }
}

/// Governed refusal code carried by [`GateRefusalReceipt`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RefusalCode {
    /// `claim_id` was empty.
    EmptyClaimId,
    /// `checker_id` was empty.
    EmptyCheckerId,
    /// `holds_on` term list was empty (`DER-13000` `no_terms_refused`).
    EmptyHoldsOnTerms,
    /// An entry inside `holds_on` was empty.
    EmptyTermEntry,
    /// Finite state or record carrier was empty.
    EmptyCarrier,
    /// Slice lengths or duplicate record identifiers violated input shape constraints.
    ShapeMismatch,
    /// State, place, or link index lay outside declared carrier bounds.
    IndexOutOfBounds,
    /// Checked integer operation overflowed (`checked_add`, `checked_sub`, `checked_neg`, `checked_mul`, `try_from`).
    ArithmeticOverflow,
    /// `DER-13002`: two records shared one report while differing in readout.
    FibreCollision,
    /// `DER-13004`: two records agreed on every report in the family while differing in readout.
    JointReportResidue,
    /// `DER-13003`: a supplied walk had discontinuous step endpoints or did not close at its base place.
    WalkEndpointDiscontinuity,
    /// `DER-13003`: an explicit closed walk evaluated to a nonzero tally.
    NonzeroClosedWalkTally,
    /// `DER-13003`: spanning-forest cycle check detected a chord cycle with nonzero tally.
    NonzeroCycleTally,
    /// `DER-160`: a supplied record-level gate accepted a record whose fiber contained a state where `P` failed.
    UnsoundRecordGate,
    /// `DER-160`: `holds_p` failed at the evaluated state `x` (`determined_factive` contrapositive).
    FactivityViolation,
    /// `DER-160`: another state `y` in the same record fiber satisfied `record(y) == record(x)` with `holds_p(y) == false`.
    UndeterminedFiberCounterwitness,
    /// `DER-13000`: a `Derived` claim was submitted without a local checker receipt (`derived_without_receipt_refused`).
    MissingDerivedReceipt,
    /// `DER-13000`: recomputed `claim_sha256` differed from the receipt's bound `claim_sha256`.
    ChangedClaimDigest,
    /// `DER-13000`: receipt's bound `(claim_id, record_sha256, scope_tag)` or digest failed target evaluation binding.
    TransplantedCheckerEvidence,
    /// `DER-13000`: term catalog resolution, provider bucket rule, or `supplies_terms` link correspondence failed.
    UnknownOrInvalidTermProvider,
    /// `DER-13001`: empty lineage, invalid span, `relay_unbound` spoofing, or broken `parent_digest -> child_digest` hop.
    InterruptedCustody,
    /// `DER-13001`: distinct canonical observation origins fell short of `required_independent_witnesses`.
    InsufficientIndependentWitnesses,
    /// Woland cross-check refused because Omega and Woland shared the same `checker_id` (or artifact checker mismatched).
    SharedCheckerIdentity,
    /// Woland cross-check refused because the bundle held no gate artifacts.
    EmptyBundle,
    /// Woland cross-check detected a tampered or invalid accepted certificate digest.
    CertificateDigestMismatch,
    /// Woland cross-check detected a tampered refusal receipt digest.
    RefusalDigestMismatch,
    /// Stage A domain-bound refusal: a declared input size ceiling (for example
    /// [`MAX_HOLONOMY_WALK_STEPS`] or [`MAX_HOLONOMY_TOTAL_WALK_STEPS`]) was exceeded.
    DomainBoundExceeded,
}

impl RefusalCode {
    /// Canonical stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::EmptyClaimId => "EMPTY_CLAIM_ID",
            Self::EmptyCheckerId => "EMPTY_CHECKER_ID",
            Self::EmptyHoldsOnTerms => "EMPTY_HOLDS_ON_TERMS",
            Self::EmptyTermEntry => "EMPTY_TERM_ENTRY",
            Self::EmptyCarrier => "EMPTY_CARRIER",
            Self::ShapeMismatch => "SHAPE_MISMATCH",
            Self::IndexOutOfBounds => "INDEX_OUT_OF_BOUNDS",
            Self::ArithmeticOverflow => "ARITHMETIC_OVERFLOW",
            Self::FibreCollision => "FIBRE_COLLISION",
            Self::JointReportResidue => "JOINT_REPORT_RESIDUE",
            Self::WalkEndpointDiscontinuity => "WALK_ENDPOINT_DISCONTINUITY",
            Self::NonzeroClosedWalkTally => "NONZERO_CLOSED_WALK_TALLY",
            Self::NonzeroCycleTally => "NONZERO_CYCLE_TALLY",
            Self::UnsoundRecordGate => "UNSOUND_RECORD_GATE",
            Self::FactivityViolation => "FACTIVITY_VIOLATION",
            Self::UndeterminedFiberCounterwitness => "UNDETERMINED_FIBER_COUNTERWITNESS",
            Self::MissingDerivedReceipt => "MISSING_DERIVED_RECEIPT",
            Self::ChangedClaimDigest => "CHANGED_CLAIM_DIGEST",
            Self::TransplantedCheckerEvidence => "TRANSPLANTED_CHECKER_EVIDENCE",
            Self::UnknownOrInvalidTermProvider => "UNKNOWN_OR_INVALID_TERM_PROVIDER",
            Self::InterruptedCustody => "INTERRUPTED_CUSTODY",
            Self::InsufficientIndependentWitnesses => "INSUFFICIENT_INDEPENDENT_WITNESSES",
            Self::SharedCheckerIdentity => "SHARED_CHECKER_IDENTITY",
            Self::EmptyBundle => "EMPTY_BUNDLE",
            Self::CertificateDigestMismatch => "CERTIFICATE_DIGEST_MISMATCH",
            Self::RefusalDigestMismatch => "REFUSAL_DIGEST_MISMATCH",
            Self::DomainBoundExceeded => "DOMAIN_BOUND_EXCEEDED",
        }
    }
}

/// Direction in which a formal walk traverses a [`DirectedLink`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WalkDirection {
    /// Traverse from `src` to `dst`, adding `+tally`.
    Forward,
    /// Traverse formal reverse from `dst` to `src`, adding `-tally`.
    Backward,
}

impl WalkDirection {
    const fn tag_byte(self) -> u8 {
        match self {
            Self::Forward => 1,
            Self::Backward => 2,
        }
    }

    const fn flipped(self) -> Self {
        match self {
            Self::Forward => Self::Backward,
            Self::Backward => Self::Forward,
        }
    }
}

/// One directed step along a link in a comparison graph (`DER-13003`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct WalkStep {
    /// Index into `HolonomyGateInput::links`.
    pub link_index: usize,
    /// Forward (`+tally`) or formal reverse (`-tally`) orientation.
    pub direction: WalkDirection,
}

/// Structured witness payload bound inside a [`GateRefusalReceipt`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RefusalWitnessPayload {
    /// Explicit fibre-collision residue pair for `DER-13002`.
    DescentResidue {
        record_left: usize,
        record_right: usize,
        shared_report: i64,
        readout_left: i64,
        readout_right: i64,
    },
    /// Explicit joint-report residue pair for `DER-13004`.
    ClosureResidue {
        record_left: usize,
        record_right: usize,
        joint_reports: Vec<i64>,
        readout_left: i64,
        readout_right: i64,
    },
    /// Explicit closed walk and nonzero tally for `DER-13003`.
    HolonomyResidue {
        base_place: usize,
        closed_walk: Vec<WalkStep>,
        nonzero_tally: i64,
    },
    /// Checked integer arithmetic overflow witness.
    ArithmeticOverflow {
        operation: String,
        detail: String,
    },
    /// Explicit fiber counter-witness for `DER-160`.
    FiberCounterwitness {
        evaluated_state: usize,
        counterwitness_state: usize,
        shared_record: i64,
        holds_at_evaluated: bool,
        holds_at_counterwitness: bool,
    },
    /// Missing local checker receipt on a `Derived` claim (`DER-13000`).
    MissingReceipt {
        claim_id: String,
        status_tag: String,
    },
    /// Changed claim digest or transplanted checker evidence witness (`DER-13000`).
    ClaimReceiptMismatch {
        expected_claim_id: String,
        actual_claim_id: String,
        expected_claim_sha256: String,
        actual_claim_sha256: String,
        expected_record_sha256: String,
        actual_record_sha256: String,
        expected_scope_tag: String,
        actual_scope_tag: String,
        detail: String,
    },
    /// Term catalog / provider / `supplies_terms` link witness (`DER-13000`).
    TermBookMismatch {
        claim_id: String,
        detail: String,
    },
    /// Interrupted observation custody or unbound relay witness (`DER-13001`).
    CustodyBreach {
        observation_tag: String,
        origin_id: Option<String>,
        hop_index: Option<usize>,
        detail: String,
    },
    /// Deduplicated origin witness count shortfall (`DER-13001`).
    InsufficientOrigins {
        subject: String,
        predicate: String,
        bound_report_count: usize,
        distinct_origin_count: usize,
        required_independent_witnesses: usize,
        distinct_origins: Vec<String>,
    },
    /// Cross-engine verification mismatch or shared checker ID witness.
    CrossCheckMismatch {
        item_index: usize,
        expected_sha256: String,
        recomputed_sha256: String,
        detail: String,
    },
    /// Input validation or structural shape refusal witness.
    InvalidInput {
        detail: String,
    },
}

impl RefusalWitnessPayload {
    fn hash_into(&self, hasher: &mut Sha256) {
        match self {
            Self::DescentResidue {
                record_left,
                record_right,
                shared_report,
                readout_left,
                readout_right,
            } => {
                hasher.update([1u8]);
                hash_usize_framed(hasher, *record_left);
                hash_usize_framed(hasher, *record_right);
                hash_i64_framed(hasher, *shared_report);
                hash_i64_framed(hasher, *readout_left);
                hash_i64_framed(hasher, *readout_right);
            }
            Self::ClosureResidue {
                record_left,
                record_right,
                joint_reports,
                readout_left,
                readout_right,
            } => {
                hasher.update([2u8]);
                hash_usize_framed(hasher, *record_left);
                hash_usize_framed(hasher, *record_right);
                hash_usize_framed(hasher, joint_reports.len());
                for val in joint_reports {
                    hash_i64_framed(hasher, *val);
                }
                hash_i64_framed(hasher, *readout_left);
                hash_i64_framed(hasher, *readout_right);
            }
            Self::HolonomyResidue {
                base_place,
                closed_walk,
                nonzero_tally,
            } => {
                hasher.update([3u8]);
                hash_usize_framed(hasher, *base_place);
                hash_usize_framed(hasher, closed_walk.len());
                for step in closed_walk {
                    hash_usize_framed(hasher, step.link_index);
                    hasher.update([step.direction.tag_byte()]);
                }
                hash_i64_framed(hasher, *nonzero_tally);
            }
            Self::ArithmeticOverflow { operation, detail } => {
                hasher.update([4u8]);
                hash_str_framed(hasher, operation);
                hash_str_framed(hasher, detail);
            }
            Self::FiberCounterwitness {
                evaluated_state,
                counterwitness_state,
                shared_record,
                holds_at_evaluated,
                holds_at_counterwitness,
            } => {
                hasher.update([5u8]);
                hash_usize_framed(hasher, *evaluated_state);
                hash_usize_framed(hasher, *counterwitness_state);
                hash_i64_framed(hasher, *shared_record);
                hash_bool_framed(hasher, *holds_at_evaluated);
                hash_bool_framed(hasher, *holds_at_counterwitness);
            }
            Self::MissingReceipt {
                claim_id,
                status_tag,
            } => {
                hasher.update([6u8]);
                hash_str_framed(hasher, claim_id);
                hash_str_framed(hasher, status_tag);
            }
            Self::ClaimReceiptMismatch {
                expected_claim_id,
                actual_claim_id,
                expected_claim_sha256,
                actual_claim_sha256,
                expected_record_sha256,
                actual_record_sha256,
                expected_scope_tag,
                actual_scope_tag,
                detail,
            } => {
                hasher.update([7u8]);
                hash_str_framed(hasher, expected_claim_id);
                hash_str_framed(hasher, actual_claim_id);
                hash_str_framed(hasher, expected_claim_sha256);
                hash_str_framed(hasher, actual_claim_sha256);
                hash_str_framed(hasher, expected_record_sha256);
                hash_str_framed(hasher, actual_record_sha256);
                hash_str_framed(hasher, expected_scope_tag);
                hash_str_framed(hasher, actual_scope_tag);
                hash_str_framed(hasher, detail);
            }
            Self::TermBookMismatch { claim_id, detail } => {
                hasher.update([8u8]);
                hash_str_framed(hasher, claim_id);
                hash_str_framed(hasher, detail);
            }
            Self::CustodyBreach {
                observation_tag,
                origin_id,
                hop_index,
                detail,
            } => {
                hasher.update([9u8]);
                hash_str_framed(hasher, observation_tag);
                match origin_id {
                    Some(origin) => {
                        hasher.update([1u8]);
                        hash_str_framed(hasher, origin);
                    }
                    None => hasher.update([0u8]),
                }
                match hop_index {
                    Some(idx) => {
                        hasher.update([1u8]);
                        hash_usize_framed(hasher, *idx);
                    }
                    None => hasher.update([0u8]),
                }
                hash_str_framed(hasher, detail);
            }
            Self::InsufficientOrigins {
                subject,
                predicate,
                bound_report_count,
                distinct_origin_count,
                required_independent_witnesses,
                distinct_origins,
            } => {
                hasher.update([10u8]);
                hash_str_framed(hasher, subject);
                hash_str_framed(hasher, predicate);
                hash_usize_framed(hasher, *bound_report_count);
                hash_usize_framed(hasher, *distinct_origin_count);
                hash_usize_framed(hasher, *required_independent_witnesses);
                hash_string_slice_framed(hasher, distinct_origins);
            }
            Self::CrossCheckMismatch {
                item_index,
                expected_sha256,
                recomputed_sha256,
                detail,
            } => {
                hasher.update([11u8]);
                hash_usize_framed(hasher, *item_index);
                hash_str_framed(hasher, expected_sha256);
                hash_str_framed(hasher, recomputed_sha256);
                hash_str_framed(hasher, detail);
            }
            Self::InvalidInput { detail } => {
                hasher.update([12u8]);
                hash_str_framed(hasher, detail);
            }
        }
    }
}

/// Deterministic SHA-256-bound refusal receipt emitted whenever any Stage 8 gate refuses.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateRefusalReceipt {
    /// Canonical SHA-256 digest binding all fields of this refusal receipt.
    pub receipt_sha256: String,
    /// Gate family that issued this refusal.
    pub gate_kind: GateKind,
    /// Specific governed refusal reason.
    pub refusal_code: RefusalCode,
    /// Claim identifier evaluated by the gate.
    pub claim_id: String,
    /// Terms (`holds_on`) declared on the evaluated claim.
    pub holds_on: Vec<String>,
    /// Identifier of the checker engine emitting this refusal.
    pub checker_id: String,
    /// Structured counter-witness or mismatch payload.
    pub witness_payload: RefusalWitnessPayload,
}

impl GateRefusalReceipt {
    /// Construct a SHA-256-bound refusal receipt.
    pub fn new(
        gate_kind: GateKind,
        refusal_code: RefusalCode,
        claim_id: impl Into<String>,
        holds_on: Vec<String>,
        checker_id: impl Into<String>,
        witness_payload: RefusalWitnessPayload,
    ) -> Self {
        let mut receipt = Self {
            receipt_sha256: String::new(),
            gate_kind,
            refusal_code,
            claim_id: claim_id.into(),
            holds_on,
            checker_id: checker_id.into(),
            witness_payload,
        };
        receipt.receipt_sha256 = receipt.recompute_sha256();
        receipt
    }

    /// Recompute the canonical SHA-256 digest of this receipt's fields.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, REFUSAL_HASH_DOMAIN);
        hash_str_framed(&mut hasher, self.gate_kind.as_str());
        hash_str_framed(&mut hasher, self.refusal_code.as_str());
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.checker_id);
        self.witness_payload.hash_into(&mut hasher);
        finalize_prefixed_sha256(hasher)
    }

    /// Check that `receipt_sha256` matches the recomputed canonical digest.
    pub fn verify_digest(&self) -> bool {
        !self.receipt_sha256.is_empty() && self.receipt_sha256 == self.recompute_sha256()
    }

    /// Static authority ceiling (`"None"`).
    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }
}

/// Outcome of evaluating a Stage 8 reasoning gate: either a verified certificate or a refusal receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateOutcome<C> {
    /// Gate check succeeded and produced a SHA-256-bound certificate.
    Accepted(C),
    /// Gate check refused and produced a SHA-256-bound refusal receipt.
    Refused(GateRefusalReceipt),
}

impl<C> GateOutcome<C> {
    /// Returns `true` when the gate accepted.
    pub const fn is_accepted(&self) -> bool {
        matches!(self, Self::Accepted(_))
    }

    /// Returns `true` when the gate refused.
    pub const fn is_refused(&self) -> bool {
        matches!(self, Self::Refused(_))
    }

    /// Borrows the accepted certificate if present.
    pub const fn accepted(&self) -> Option<&C> {
        match self {
            Self::Accepted(cert) => Some(cert),
            Self::Refused(_) => None,
        }
    }

    /// Borrows the refusal receipt if present.
    pub const fn refused(&self) -> Option<&GateRefusalReceipt> {
        match self {
            Self::Accepted(_) => None,
            Self::Refused(receipt) => Some(receipt),
        }
    }
}

/// Evaluation metadata (`claim_id`, `holds_on` terms, `checker_id`) supplied to a gate check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateContext {
    /// Identifier of the claim under check.
    pub claim_id: String,
    /// Non-empty list of terms on which the claim holds.
    pub holds_on: Vec<String>,
    /// Identifier of the local engine running the gate check.
    pub checker_id: String,
}

impl GateContext {
    /// Build a [`GateContext`] from string slices or owned strings.
    pub fn new(
        claim_id: impl Into<String>,
        holds_on: Vec<String>,
        checker_id: impl Into<String>,
    ) -> Self {
        Self {
            claim_id: claim_id.into(),
            holds_on,
            checker_id: checker_id.into(),
        }
    }

    fn validate(&self, gate_kind: GateKind) -> Result<(), GateRefusalReceipt> {
        if self.claim_id.trim().is_empty() {
            return Err(self.refuse(
                gate_kind,
                RefusalCode::EmptyClaimId,
                RefusalWitnessPayload::InvalidInput {
                    detail: "claim_id must be non-empty".into(),
                },
            ));
        }
        if self.checker_id.trim().is_empty() {
            return Err(self.refuse(
                gate_kind,
                RefusalCode::EmptyCheckerId,
                RefusalWitnessPayload::InvalidInput {
                    detail: "checker_id must be non-empty".into(),
                },
            ));
        }
        if self.holds_on.is_empty() {
            return Err(self.refuse(
                gate_kind,
                RefusalCode::EmptyHoldsOnTerms,
                RefusalWitnessPayload::InvalidInput {
                    detail: "holds_on terms list must be non-empty".into(),
                },
            ));
        }
        for term in &self.holds_on {
            if term.trim().is_empty() {
                return Err(self.refuse(
                    gate_kind,
                    RefusalCode::EmptyTermEntry,
                    RefusalWitnessPayload::InvalidInput {
                        detail: "holds_on contains an empty term identifier".into(),
                    },
                ));
            }
        }
        Ok(())
    }

    fn refuse(
        &self,
        gate_kind: GateKind,
        refusal_code: RefusalCode,
        witness_payload: RefusalWitnessPayload,
    ) -> GateRefusalReceipt {
        GateRefusalReceipt::new(
            gate_kind,
            refusal_code,
            self.claim_id.clone(),
            self.holds_on.clone(),
            self.checker_id.clone(),
            witness_payload,
        )
    }
}

fn check_distinct_records(
    context: &GateContext,
    gate_kind: GateKind,
    records: &[usize],
) -> Result<(), GateRefusalReceipt> {
    if records.is_empty() {
        return Err(context.refuse(
            gate_kind,
            RefusalCode::EmptyCarrier,
            RefusalWitnessPayload::InvalidInput {
                detail: "records carrier must be non-empty".into(),
            },
        ));
    }
    let mut seen = BTreeSet::new();
    for &rec in records {
        if !seen.insert(rec) {
            return Err(context.refuse(
                gate_kind,
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("duplicate record identifier {rec}"),
                },
            ));
        }
    }
    Ok(())
}

// ===========================================================================
// 1. Descent Gate (`DER-13002`: `descends_iff_fibre_constant`)
// ===========================================================================

/// Finite input for the `DER-13002` report-descent gate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DescentGateInput {
    /// Claim, `holds_on` terms, and checker metadata.
    pub context: GateContext,
    /// Explicit finite record identifiers.
    pub records: Vec<usize>,
    /// Report value `report_of[i]` at `records[i]`.
    pub report_of: Vec<i64>,
    /// Readout value `readout_of[i]` at `records[i]`.
    pub readout_of: Vec<i64>,
}

impl DescentGateInput {
    /// Construct from parallel `report_of` and `readout_of` slices over `0..n`.
    pub fn from_maps(context: GateContext, report_of: Vec<i64>, readout_of: Vec<i64>) -> Self {
        let records = (0..report_of.len()).collect();
        Self {
            context,
            records,
            report_of,
            readout_of,
        }
    }
}

/// SHA-256-bound descent certificate (`DER-13002`) carrying the deterministic factor table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DescentCertificate {
    /// Canonical SHA-256 digest of this certificate.
    pub certificate_sha256: String,
    /// Claim identifier.
    pub claim_id: String,
    /// Declared `holds_on` terms.
    pub holds_on: Vec<String>,
    /// Checker engine identifier.
    pub checker_id: String,
    /// Number of checked records.
    pub record_count: usize,
    /// Deterministic sorted factor table `(report, readout)` verified across all records.
    pub factor_table: Vec<(i64, i64)>,
}

impl DescentCertificate {
    /// Recompute the canonical SHA-256 digest of this certificate.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, DESCENT_CERT_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.checker_id);
        hash_usize_framed(&mut hasher, self.record_count);
        hash_usize_framed(&mut hasher, self.factor_table.len());
        for &(rep, ro) in &self.factor_table {
            hash_i64_framed(&mut hasher, rep);
            hash_i64_framed(&mut hasher, ro);
        }
        finalize_prefixed_sha256(hasher)
    }

    /// Check digest integrity and strictly sorted unique keys in `factor_table`.
    pub fn verify_digest_and_shape(&self) -> bool {
        if self.claim_id.trim().is_empty()
            || self.checker_id.trim().is_empty()
            || self.holds_on.is_empty()
            || self.holds_on.iter().any(|t| t.trim().is_empty())
            || self.record_count == 0
            || self.factor_table.is_empty()
        {
            return false;
        }
        let mut prev_rep: Option<i64> = None;
        for &(rep, _) in &self.factor_table {
            if let Some(prev) = prev_rep {
                if rep <= prev {
                    return false;
                }
            }
            prev_rep = Some(rep);
        }
        self.certificate_sha256 == self.recompute_sha256()
    }
}

/// Evaluate the `DER-13002` Descent Gate (`descends_iff_fibre_constant`).
///
/// Checks whether `readout_of` is constant on every fibre of `report_of` across `records`.
/// Emits [`DescentCertificate`] with the verified factor table `report -> readout`, or
/// [`GateRefusalReceipt`] carrying the explicit fibre-collision residue pair.
pub fn check_descent_gate(input: &DescentGateInput) -> GateOutcome<DescentCertificate> {
    if let Err(receipt) = input.context.validate(GateKind::Descent) {
        return GateOutcome::Refused(receipt);
    }
    if let Err(receipt) =
        check_distinct_records(&input.context, GateKind::Descent, &input.records)
    {
        return GateOutcome::Refused(receipt);
    }
    if input.report_of.len() != input.records.len()
        || input.readout_of.len() != input.records.len()
    {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Descent,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: "records, report_of, and readout_of must have equal length".into(),
            },
        ));
    }

    let mut first_seen: BTreeMap<i64, (usize, i64)> = BTreeMap::new();
    for (idx, &record_id) in input.records.iter().enumerate() {
        let Some(&rep) = input.report_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Descent,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("report_of missing index {idx}"),
                },
            ));
        };
        let Some(&ro) = input.readout_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Descent,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("readout_of missing index {idx}"),
                },
            ));
        };
        if let Some(&(rec_left, ro_left)) = first_seen.get(&rep) {
            if ro_left != ro {
                return GateOutcome::Refused(input.context.refuse(
                    GateKind::Descent,
                    RefusalCode::FibreCollision,
                    RefusalWitnessPayload::DescentResidue {
                        record_left: rec_left,
                        record_right: record_id,
                        shared_report: rep,
                        readout_left: ro_left,
                        readout_right: ro,
                    },
                ));
            }
        } else {
            first_seen.insert(rep, (record_id, ro));
        }
    }

    let factor_map: BTreeMap<i64, i64> = first_seen
        .into_iter()
        .map(|(rep, (_rec, ro))| (rep, ro))
        .collect();

    // Verify factor table across every record before certifying.
    for (idx, _record_id) in input.records.iter().enumerate() {
        let Some(&rep) = input.report_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Descent,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("report_of missing index {idx} on replay"),
                },
            ));
        };
        let Some(&ro) = input.readout_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Descent,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("readout_of missing index {idx} on replay"),
                },
            ));
        };
        if factor_map.get(&rep).copied() != Some(ro) {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Descent,
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: "factor table verification failed".into(),
                },
            ));
        }
    }

    let factor_table: Vec<(i64, i64)> = factor_map.into_iter().collect();
    let mut cert = DescentCertificate {
        certificate_sha256: String::new(),
        claim_id: input.context.claim_id.clone(),
        holds_on: input.context.holds_on.clone(),
        checker_id: input.context.checker_id.clone(),
        record_count: input.records.len(),
        factor_table,
    };
    cert.certificate_sha256 = cert.recompute_sha256();
    GateOutcome::Accepted(cert)
}

// ===========================================================================
// 2. Closure Gate (`DER-13004`: `closure_iff` / `residue_iff`)
// ===========================================================================

/// Finite input for the `DER-13004` joint report-family closure gate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureGateInput {
    /// Claim, `holds_on` terms, and checker metadata.
    pub context: GateContext,
    /// Explicit finite record identifiers.
    pub records: Vec<usize>,
    /// Finite family of reports `F_0 .. F_{k-1}`, each of length `records.len()`.
    pub report_family: Vec<Vec<i64>>,
    /// Readout value `readout_of[i]` at `records[i]`.
    pub readout_of: Vec<i64>,
}

impl ClosureGateInput {
    /// Construct from `report_family` and `readout_of` over `0..n`.
    pub fn from_family(
        context: GateContext,
        report_family: Vec<Vec<i64>>,
        readout_of: Vec<i64>,
    ) -> Self {
        let records = (0..readout_of.len()).collect();
        Self {
            context,
            records,
            report_family,
            readout_of,
        }
    }
}

/// SHA-256-bound closure certificate (`DER-13004`) carrying the joint factor table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosureCertificate {
    /// Canonical SHA-256 digest of this certificate.
    pub certificate_sha256: String,
    /// Claim identifier.
    pub claim_id: String,
    /// Declared `holds_on` terms.
    pub holds_on: Vec<String>,
    /// Checker engine identifier.
    pub checker_id: String,
    /// Number of checked records.
    pub record_count: usize,
    /// Number of reports `k` in the evaluated family.
    pub report_count: usize,
    /// Deterministic sorted joint factor table `([F_0(x), .., F_{k-1}(x)], readout(x))`.
    pub joint_factor_table: Vec<(Vec<i64>, i64)>,
}

impl ClosureCertificate {
    /// Recompute the canonical SHA-256 digest of this certificate.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, CLOSURE_CERT_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.checker_id);
        hash_usize_framed(&mut hasher, self.record_count);
        hash_usize_framed(&mut hasher, self.report_count);
        hash_usize_framed(&mut hasher, self.joint_factor_table.len());
        for (joint_rep, ro) in &self.joint_factor_table {
            hash_usize_framed(&mut hasher, joint_rep.len());
            for &val in joint_rep {
                hash_i64_framed(&mut hasher, val);
            }
            hash_i64_framed(&mut hasher, *ro);
        }
        finalize_prefixed_sha256(hasher)
    }

    /// Check digest integrity and sorted unique joint-report keys of width `report_count`.
    pub fn verify_digest_and_shape(&self) -> bool {
        if self.claim_id.trim().is_empty()
            || self.checker_id.trim().is_empty()
            || self.holds_on.is_empty()
            || self.holds_on.iter().any(|t| t.trim().is_empty())
            || self.record_count == 0
            || self.joint_factor_table.is_empty()
        {
            return false;
        }
        let mut prev_key: Option<&Vec<i64>> = None;
        for (joint_rep, _) in &self.joint_factor_table {
            if joint_rep.len() != self.report_count {
                return false;
            }
            if let Some(prev) = prev_key {
                if joint_rep <= prev {
                    return false;
                }
            }
            prev_key = Some(joint_rep);
        }
        self.certificate_sha256 == self.recompute_sha256()
    }
}

/// Evaluate the `DER-13004` Closure Gate (`closure_iff` / `residue_iff`).
///
/// Checks whether `readout_of` is recoverable from the joint report tuple
/// `(F_0(x), .., F_{k-1}(x))`. Emits [`ClosureCertificate`] or [`GateRefusalReceipt`]
/// carrying the explicit joint-report residue pair where every `F_j` agrees and `readout` differs.
pub fn check_closure_gate(input: &ClosureGateInput) -> GateOutcome<ClosureCertificate> {
    if let Err(receipt) = input.context.validate(GateKind::Closure) {
        return GateOutcome::Refused(receipt);
    }
    if let Err(receipt) =
        check_distinct_records(&input.context, GateKind::Closure, &input.records)
    {
        return GateOutcome::Refused(receipt);
    }
    if input.readout_of.len() != input.records.len() {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Closure,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: "records and readout_of must have equal length".into(),
            },
        ));
    }
    for (report_idx, report_map) in input.report_family.iter().enumerate() {
        if report_map.len() != input.records.len() {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Closure,
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "report_family[{report_idx}] length {} differs from records length {}",
                        report_map.len(),
                        input.records.len()
                    ),
                },
            ));
        }
    }

    let mut first_seen: BTreeMap<Vec<i64>, (usize, i64)> = BTreeMap::new();
    let mut record_joint_tuples: Vec<Vec<i64>> = Vec::with_capacity(input.records.len());

    for (idx, &record_id) in input.records.iter().enumerate() {
        let mut joint_tuple: Vec<i64> = Vec::with_capacity(input.report_family.len());
        for (report_idx, report_map) in input.report_family.iter().enumerate() {
            let Some(&val) = report_map.get(idx) else {
                return GateOutcome::Refused(input.context.refuse(
                    GateKind::Closure,
                    RefusalCode::IndexOutOfBounds,
                    RefusalWitnessPayload::InvalidInput {
                        detail: format!("report_family[{report_idx}] missing index {idx}"),
                    },
                ));
            };
            joint_tuple.push(val);
        }
        let Some(&ro) = input.readout_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Closure,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("readout_of missing index {idx}"),
                },
            ));
        };

        if let Some(&(rec_left, ro_left)) = first_seen.get(&joint_tuple) {
            if ro_left != ro {
                return GateOutcome::Refused(input.context.refuse(
                    GateKind::Closure,
                    RefusalCode::JointReportResidue,
                    RefusalWitnessPayload::ClosureResidue {
                        record_left: rec_left,
                        record_right: record_id,
                        joint_reports: joint_tuple,
                        readout_left: ro_left,
                        readout_right: ro,
                    },
                ));
            }
        } else {
            first_seen.insert(joint_tuple.clone(), (record_id, ro));
        }
        record_joint_tuples.push(joint_tuple);
    }

    let factor_map: BTreeMap<Vec<i64>, i64> = first_seen
        .into_iter()
        .map(|(tuple, (_rec, ro))| (tuple, ro))
        .collect();

    for (idx, joint_tuple) in record_joint_tuples.iter().enumerate() {
        let Some(&ro) = input.readout_of.get(idx) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Closure,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("readout_of missing index {idx} on replay"),
                },
            ));
        };
        if factor_map.get(joint_tuple).copied() != Some(ro) {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Closure,
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: "joint factor table verification failed".into(),
                },
            ));
        }
    }

    let joint_factor_table: Vec<(Vec<i64>, i64)> = factor_map.into_iter().collect();
    let mut cert = ClosureCertificate {
        certificate_sha256: String::new(),
        claim_id: input.context.claim_id.clone(),
        holds_on: input.context.holds_on.clone(),
        checker_id: input.context.checker_id.clone(),
        record_count: input.records.len(),
        report_count: input.report_family.len(),
        joint_factor_table,
    };
    cert.certificate_sha256 = cert.recompute_sha256();
    GateOutcome::Accepted(cert)
}

// ===========================================================================
// 3. Holonomy Gate (`DER-13003`: `exact_iff_closed_zero` + spanning forest)
// ===========================================================================

/// One directed comparison link carrying an integer tally in one common unit (`DER-13003`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct DirectedLink {
    /// Source place index in `0..place_count`.
    pub src: usize,
    /// Destination place index in `0..place_count`.
    pub dst: usize,
    /// Signed integer tally along `src -> dst`.
    pub tally: i64,
}

/// Explicit closed walk over directed links (`DER-13003`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClosedWalkSpec {
    /// Starting and ending place index in `0..place_count`.
    pub base_place: usize,
    /// Ordered sequence of forward or backward steps returning to `base_place`.
    pub steps: Vec<WalkStep>,
}

/// Finite input for the `DER-13003` holonomy gate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HolonomyGateInput {
    /// Claim, `holds_on` terms, and checker metadata.
    pub context: GateContext,
    /// Number of places in the comparison graph (`>= 1`).
    pub place_count: usize,
    /// Directed comparison links with integer tallies.
    pub links: Vec<DirectedLink>,
    /// Explicit closed walks to tally alongside the spanning-forest cycle check.
    pub closed_walks: Vec<ClosedWalkSpec>,
}

/// SHA-256-bound exact-potential certificate (`DER-13003`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HolonomyExactCertificate {
    /// Canonical SHA-256 digest of this certificate.
    pub certificate_sha256: String,
    /// Claim identifier.
    pub claim_id: String,
    /// Declared `holds_on` terms.
    pub holds_on: Vec<String>,
    /// Checker engine identifier.
    pub checker_id: String,
    /// Explicit place potential `phi` satisfying `phi[dst] - phi[src] == tally` on every link.
    pub phi: Vec<i64>,
    /// Count of verified directed links.
    pub verified_link_count: usize,
    /// Count of verified explicit closed walks.
    pub verified_closed_walk_count: usize,
    /// Verified closed-walk tally (`0`).
    pub walk_tally: i64,
}

impl HolonomyExactCertificate {
    /// Recompute the canonical SHA-256 digest of this certificate.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, HOLONOMY_CERT_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.checker_id);
        hash_usize_framed(&mut hasher, self.phi.len());
        for &potential in &self.phi {
            hash_i64_framed(&mut hasher, potential);
        }
        hash_usize_framed(&mut hasher, self.verified_link_count);
        hash_usize_framed(&mut hasher, self.verified_closed_walk_count);
        hash_i64_framed(&mut hasher, self.walk_tally);
        finalize_prefixed_sha256(hasher)
    }

    /// Check digest integrity and exactness invariants on the certificate fields.
    pub fn verify_digest_and_shape(&self) -> bool {
        if self.claim_id.trim().is_empty()
            || self.checker_id.trim().is_empty()
            || self.holds_on.is_empty()
            || self.holds_on.iter().any(|t| t.trim().is_empty())
            || self.phi.is_empty()
            || self.walk_tally != 0
        {
            return false;
        }
        self.certificate_sha256 == self.recompute_sha256()
    }

    /// Re-verify `phi[dst] - phi[src] == link.tally` across every supplied link using `checked_sub`.
    pub fn verify_links(&self, links: &[DirectedLink]) -> bool {
        if links.len() != self.verified_link_count {
            return false;
        }
        for link in links {
            let Some(&phi_src) = self.phi.get(link.src) else {
                return false;
            };
            let Some(&phi_dst) = self.phi.get(link.dst) else {
                return false;
            };
            let Some(diff) = phi_dst.checked_sub(phi_src) else {
                return false;
            };
            if diff != link.tally {
                return false;
            }
        }
        true
    }
}

fn evaluate_closed_walk_tally(
    context: &GateContext,
    place_count: usize,
    links: &[DirectedLink],
    walk: &ClosedWalkSpec,
) -> Result<i64, GateRefusalReceipt> {
    if walk.base_place >= place_count {
        return Err(context.refuse(
            GateKind::Holonomy,
            RefusalCode::IndexOutOfBounds,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "walk base_place {} out of bounds for place_count {}",
                    walk.base_place, place_count
                ),
            },
        ));
    }

    let mut current = walk.base_place;
    let mut acc_tally: i64 = 0;

    for (step_pos, step) in walk.steps.iter().enumerate() {
        let Some(link) = links.get(step.link_index) else {
            return Err(context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "walk step {step_pos} references out-of-bounds link_index {}",
                        step.link_index
                    ),
                },
            ));
        };

        let (expected_start, next_place, step_delta) = match step.direction {
            WalkDirection::Forward => (link.src, link.dst, link.tally),
            WalkDirection::Backward => {
                let Some(neg_tally) = link.tally.checked_neg() else {
                    return Err(context.refuse(
                        GateKind::Holonomy,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "i64::checked_neg".into(),
                            detail: format!("overflow negating link tally {}", link.tally),
                        },
                    ));
                };
                (link.dst, link.src, neg_tally)
            }
        };

        if current != expected_start {
            return Err(context.refuse(
                GateKind::Holonomy,
                RefusalCode::WalkEndpointDiscontinuity,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "walk step {step_pos} expected start place {expected_start}, found {current}"
                    ),
                },
            ));
        }

        let Some(next_acc) = acc_tally.checked_add(step_delta) else {
            return Err(context.refuse(
                GateKind::Holonomy,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "i64::checked_add".into(),
                    detail: format!(
                        "overflow accumulating walk tally at step {step_pos}: {acc_tally} + {step_delta}"
                    ),
                },
            ));
        };
        acc_tally = next_acc;
        current = next_place;
    }

    if current != walk.base_place {
        return Err(context.refuse(
            GateKind::Holonomy,
            RefusalCode::WalkEndpointDiscontinuity,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "walk started at place {} and ended at place {} without closing",
                    walk.base_place, current
                ),
            },
        ));
    }

    Ok(acc_tally)
}

fn build_tree_path_from_root(
    context: &GateContext,
    parent_step: &[Option<(usize, WalkStep)>],
    place_count: usize,
    target: usize,
) -> Result<Vec<WalkStep>, GateRefusalReceipt> {
    let mut rev_steps: Vec<WalkStep> = Vec::new();
    let mut cursor = target;
    let mut hops: usize = 0;

    while let Some(entry) = parent_step.get(cursor).and_then(|opt| *opt) {
        let (parent_place, step_from_parent) = entry;
        rev_steps.push(step_from_parent);
        cursor = parent_place;
        let Some(next_hops) = hops.checked_add(1) else {
            return Err(context.refuse(
                GateKind::Holonomy,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "usize::checked_add".into(),
                    detail: "overflow counting spanning-tree hops".into(),
                },
            ));
        };
        hops = next_hops;
        if hops > place_count {
            return Err(context.refuse(
                GateKind::Holonomy,
                RefusalCode::ShapeMismatch,
                RefusalWitnessPayload::InvalidInput {
                    detail: "spanning-tree parent chain exceeded place_count".into(),
                },
            ));
        }
    }

    rev_steps.reverse();
    Ok(rev_steps)
}

/// Evaluate the `DER-13003` Holonomy Gate (`exact_iff_closed_zero` + spanning-forest cycle check).
///
/// Computes closed-walk tallies for every supplied walk AND spanning-forest chord-cycle tallies
/// across the comparison graph using `checked_*` integer arithmetic. Emits
/// [`HolonomyExactCertificate`] with an explicit potential `phi` (`phi[dst] - phi[src] == tally`),
/// or [`GateRefusalReceipt`] on any nonzero closed-walk or cycle tally or arithmetic overflow.
pub fn check_holonomy_gate(input: &HolonomyGateInput) -> GateOutcome<HolonomyExactCertificate> {
    if let Err(receipt) = input.context.validate(GateKind::Holonomy) {
        return GateOutcome::Refused(receipt);
    }
    if input.place_count == 0 {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::EmptyCarrier,
            RefusalWitnessPayload::InvalidInput {
                detail: "place_count must be at least 1".into(),
            },
        ));
    }
    if input.place_count > MAX_HOLONOMY_PLACES {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "place_count {} exceeds bounded ceiling {MAX_HOLONOMY_PLACES}",
                    input.place_count
                ),
            },
        ));
    }
    if input.links.len() > MAX_HOLONOMY_LINKS {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "links count {} exceeds bounded ceiling {MAX_HOLONOMY_LINKS}",
                    input.links.len()
                ),
            },
        ));
    }
    if input.closed_walks.len() > MAX_HOLONOMY_CLOSED_WALKS {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "closed_walks count {} exceeds bounded ceiling {MAX_HOLONOMY_CLOSED_WALKS}",
                    input.closed_walks.len()
                ),
            },
        ));
    }

    // Stage A domain bounds: per-walk and summed step counts, checked before any walk is evaluated.
    let mut total_walk_steps: usize = 0;
    for (walk_idx, walk) in input.closed_walks.iter().enumerate() {
        let step_count = walk.steps.len();
        if step_count > MAX_HOLONOMY_WALK_STEPS {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::DomainBoundExceeded,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "closed_walks[{walk_idx}] step count {step_count} exceeds per-walk ceiling {MAX_HOLONOMY_WALK_STEPS}"
                    ),
                },
            ));
        }
        let Some(next_total) = total_walk_steps.checked_add(step_count) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::DomainBoundExceeded,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "summed closed-walk step count overflowed usize at closed_walks[{walk_idx}]"
                    ),
                },
            ));
        };
        total_walk_steps = next_total;
        if total_walk_steps > MAX_HOLONOMY_TOTAL_WALK_STEPS {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::DomainBoundExceeded,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "summed closed-walk step count {total_walk_steps} at closed_walks[{walk_idx}] exceeds total ceiling {MAX_HOLONOMY_TOTAL_WALK_STEPS}"
                    ),
                },
            ));
        }
    }

    for (link_idx, link) in input.links.iter().enumerate() {
        if link.src >= input.place_count || link.dst >= input.place_count {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!(
                        "link {link_idx} endpoints ({}, {}) out of bounds for place_count {}",
                        link.src, link.dst, input.place_count
                    ),
                },
            ));
        }
    }

    // Step 1: evaluate every explicit closed walk first.
    for walk in &input.closed_walks {
        let tally = match evaluate_closed_walk_tally(
            &input.context,
            input.place_count,
            &input.links,
            walk,
        ) {
            Ok(val) => val,
            Err(receipt) => return GateOutcome::Refused(receipt),
        };
        if tally != 0 {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::NonzeroClosedWalkTally,
                RefusalWitnessPayload::HolonomyResidue {
                    base_place: walk.base_place,
                    closed_walk: walk.steps.clone(),
                    nonzero_tally: tally,
                },
            ));
        }
    }

    // Step 2: construct undirected adjacency list for spanning-forest synthesis with fallible reserve.
    let mut adj: Vec<Vec<(usize, WalkStep, i64)>> = Vec::new();
    if adj.try_reserve_exact(input.place_count).is_err() {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "failed fallible adjacency allocation for place_count {}",
                    input.place_count
                ),
            },
        ));
    }
    adj.resize_with(input.place_count, Vec::new);
    for (link_idx, link) in input.links.iter().enumerate() {
        let fwd_delta = link.tally;
        let Some(bwd_delta) = fwd_delta.checked_neg() else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "i64::checked_neg".into(),
                    detail: format!("overflow negating link {link_idx} tally {}", link.tally),
                },
            ));
        };

        let Some(src_list) = adj.get_mut(link.src) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("missing adjacency slot for src {}", link.src),
                },
            ));
        };
        src_list.push((
            link.dst,
            WalkStep {
                link_index: link_idx,
                direction: WalkDirection::Forward,
            },
            fwd_delta,
        ));

        let Some(dst_list) = adj.get_mut(link.dst) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("missing adjacency slot for dst {}", link.dst),
                },
            ));
        };
        dst_list.push((
            link.src,
            WalkStep {
                link_index: link_idx,
                direction: WalkDirection::Backward,
            },
            bwd_delta,
        ));
    }

    // Step 3: BFS spanning forest across all connected components with fallible reserves.
    let mut visited: Vec<bool> = Vec::new();
    let mut phi: Vec<i64> = Vec::new();
    let mut parent_step: Vec<Option<(usize, WalkStep)>> = Vec::new();
    let mut component_root: Vec<usize> = Vec::new();
    if visited.try_reserve_exact(input.place_count).is_err()
        || phi.try_reserve_exact(input.place_count).is_err()
        || parent_step.try_reserve_exact(input.place_count).is_err()
        || component_root.try_reserve_exact(input.place_count).is_err()
    {
        return GateOutcome::Refused(input.context.refuse(
            GateKind::Holonomy,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "failed fallible spanning-forest allocation for place_count {}",
                    input.place_count
                ),
            },
        ));
    }
    visited.resize(input.place_count, false);
    phi.resize(input.place_count, 0);
    parent_step.resize(input.place_count, None);
    component_root.resize(input.place_count, 0);

    for root in 0..input.place_count {
        if visited.get(root).copied().unwrap_or(false) {
            continue;
        }
        if let Some(slot) = visited.get_mut(root) {
            *slot = true;
        }
        if let Some(slot) = component_root.get_mut(root) {
            *slot = root;
        }

        let mut queue: VecDeque<usize> = VecDeque::new();
        queue.push_back(root);

        while let Some(u) = queue.pop_front() {
            let Some(&phi_u) = phi.get(u) else {
                return GateOutcome::Refused(input.context.refuse(
                    GateKind::Holonomy,
                    RefusalCode::IndexOutOfBounds,
                    RefusalWitnessPayload::InvalidInput {
                        detail: format!("missing potential slot for place {u}"),
                    },
                ));
            };
            let Some(neighbors) = adj.get(u) else {
                return GateOutcome::Refused(input.context.refuse(
                    GateKind::Holonomy,
                    RefusalCode::IndexOutOfBounds,
                    RefusalWitnessPayload::InvalidInput {
                        detail: format!("missing neighbors for place {u}"),
                    },
                ));
            };

            for &(v, step, delta) in neighbors {
                if !visited.get(v).copied().unwrap_or(true) {
                    let Some(cand_phi) = phi_u.checked_add(delta) else {
                        return GateOutcome::Refused(input.context.refuse(
                            GateKind::Holonomy,
                            RefusalCode::ArithmeticOverflow,
                            RefusalWitnessPayload::ArithmeticOverflow {
                                operation: "i64::checked_add".into(),
                                detail: format!(
                                    "overflow computing spanning-forest potential: {phi_u} + {delta}"
                                ),
                            },
                        ));
                    };
                    if let Some(slot) = visited.get_mut(v) {
                        *slot = true;
                    }
                    if let Some(slot) = phi.get_mut(v) {
                        *slot = cand_phi;
                    }
                    if let Some(slot) = parent_step.get_mut(v) {
                        *slot = Some((u, step));
                    }
                    if let Some(slot) = component_root.get_mut(v) {
                        *slot = root;
                    }
                    queue.push_back(v);
                }
            }
        }
    }

    // Step 4: verify every link against `phi`; reconstruct explicit closed cycle walk on failure.
    for (link_idx, link) in input.links.iter().enumerate() {
        let Some(&phi_src) = phi.get(link.src) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("missing phi for src {}", link.src),
                },
            ));
        };
        let Some(&phi_dst) = phi.get(link.dst) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::IndexOutOfBounds,
                RefusalWitnessPayload::InvalidInput {
                    detail: format!("missing phi for dst {}", link.dst),
                },
            ));
        };
        let Some(diff) = phi_dst.checked_sub(phi_src) else {
            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "i64::checked_sub".into(),
                    detail: format!(
                        "overflow computing potential difference phi[{}] - phi[{}]",
                        link.dst, link.src
                    ),
                },
            ));
        };

        if diff != link.tally {
            let root = component_root.get(link.src).copied().unwrap_or(link.src);
            let path_root_to_src = match build_tree_path_from_root(
                &input.context,
                &parent_step,
                input.place_count,
                link.src,
            ) {
                Ok(steps) => steps,
                Err(receipt) => return GateOutcome::Refused(receipt),
            };
            let path_root_to_dst = match build_tree_path_from_root(
                &input.context,
                &parent_step,
                input.place_count,
                link.dst,
            ) {
                Ok(steps) => steps,
                Err(receipt) => return GateOutcome::Refused(receipt),
            };

            // Strip any shared prefix from `root` down to the lowest common ancestor `lca`
            // so the emitted witness is a concise closed cycle based at `lca`.
            let mut shared_prefix: usize = 0;
            while let (Some(left), Some(right)) = (
                path_root_to_src.get(shared_prefix),
                path_root_to_dst.get(shared_prefix),
            ) {
                if left == right {
                    let Some(next_prefix) = shared_prefix.checked_add(1) else {
                        return GateOutcome::Refused(input.context.refuse(
                            GateKind::Holonomy,
                            RefusalCode::ArithmeticOverflow,
                            RefusalWitnessPayload::ArithmeticOverflow {
                                operation: "usize::checked_add".into(),
                                detail: "overflow advancing shared tree prefix".into(),
                            },
                        ));
                    };
                    shared_prefix = next_prefix;
                } else {
                    break;
                }
            }

            // Determine `lca` place by walking `shared_prefix` steps from `root`.
            let mut lca_place = root;
            for step in path_root_to_src.iter().take(shared_prefix) {
                if let Some(step_link) = input.links.get(step.link_index) {
                    lca_place = match step.direction {
                        WalkDirection::Forward => step_link.dst,
                        WalkDirection::Backward => step_link.src,
                    };
                }
            }

            let mut cycle_steps: Vec<WalkStep> = Vec::new();
            for &step in path_root_to_src.iter().skip(shared_prefix) {
                cycle_steps.push(step);
            }
            cycle_steps.push(WalkStep {
                link_index: link_idx,
                direction: WalkDirection::Forward,
            });
            let mut suffix_to_reverse: Vec<WalkStep> =
                path_root_to_dst.iter().skip(shared_prefix).copied().collect();
            suffix_to_reverse.reverse();
            for step in suffix_to_reverse {
                cycle_steps.push(WalkStep {
                    link_index: step.link_index,
                    direction: step.direction.flipped(),
                });
            }

            let cycle_spec = ClosedWalkSpec {
                base_place: lca_place,
                steps: cycle_steps,
            };
            let cycle_tally = match evaluate_closed_walk_tally(
                &input.context,
                input.place_count,
                &input.links,
                &cycle_spec,
            ) {
                Ok(val) => val,
                Err(receipt) => return GateOutcome::Refused(receipt),
            };

            return GateOutcome::Refused(input.context.refuse(
                GateKind::Holonomy,
                RefusalCode::NonzeroCycleTally,
                RefusalWitnessPayload::HolonomyResidue {
                    base_place: cycle_spec.base_place,
                    closed_walk: cycle_spec.steps,
                    nonzero_tally: cycle_tally,
                },
            ));
        }
    }

    let mut cert = HolonomyExactCertificate {
        certificate_sha256: String::new(),
        claim_id: input.context.claim_id.clone(),
        holds_on: input.context.holds_on.clone(),
        checker_id: input.context.checker_id.clone(),
        phi,
        verified_link_count: input.links.len(),
        verified_closed_walk_count: input.closed_walks.len(),
        walk_tally: 0,
    };
    cert.certificate_sha256 = cert.recompute_sha256();
    GateOutcome::Accepted(cert)
}

// ===========================================================================
// 4. Record-Relative Determination, Claim-Receipt, and Custody Gate
//    (`DER-160` + `DER-13000` + `DER-13001`)
// ===========================================================================

/// Claim status bucket matching `DER-13000` (`ClaimTerms.Bucket`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ClaimBucket {
    /// Derived claim: requires a bound local checker receipt.
    Derived,
    /// Owed claim: open obligation or declared term provider.
    Owed,
    /// Imagined claim: exploratory node that may lean on imagined providers.
    Imagined,
}

impl ClaimBucket {
    /// Stable wire tag used in digest framing.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Derived => "DERIVED",
            Self::Owed => "OWED",
            Self::Imagined => "IMAGINED",
        }
    }
}

/// Claim specification evaluated by `DER-13000`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimSpec {
    /// Canonical claim identifier.
    pub claim_id: String,
    /// Claim statement text bound into `claim_sha256`.
    pub statement: String,
    /// Claim status bucket (`Derived`, `Owed`, `Imagined`).
    pub bucket: ClaimBucket,
    /// Non-empty list of terms (`holds_on`) on which this claim holds.
    pub holds_on: Vec<String>,
    /// Evaluation scope tag bound into `claim_sha256`.
    pub scope_tag: String,
}

impl ClaimSpec {
    /// Compute the deterministic SHA-256 digest of this claim specification.
    pub fn compute_claim_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, CLAIM_SPEC_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_str_framed(&mut hasher, &self.statement);
        hash_str_framed(&mut hasher, self.bucket.as_str());
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.scope_tag);
        finalize_prefixed_sha256(hasher)
    }
}

/// Optional term-provider book (`DER-13000` `ClaimTerms.Book`) checking term catalog resolution,
/// provider buckets, and `supplies_terms` link correspondence.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TermBookSpec {
    /// Existing provider nodes `(node_id, bucket)`.
    pub provider_nodes: Vec<(String, ClaimBucket)>,
    /// Catalog mapping `(term_name, provider_node_id)`.
    pub term_catalog: Vec<(String, String)>,
    /// Incoming `supplies_terms` links `(src_provider_id, dst_claim_id)`.
    pub supplies_terms_links: Vec<(String, String)>,
}

/// Pointwise forall-along-the-record fiber carrier (`DER-160`).
///
/// Evaluates `Determined r p x := forall y in carrier, record_of[y] == record_of[x] -> holds_p[y]`.
/// This is a pointwise operator on propositions relative to the supplied record map `record_of`
/// (with factivity `holds_p[x]` and fiber-constant positive introspection
/// `forall y in fiber, Determined r p y`), not an agent mental state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecordFiberSpec {
    /// Record value `record_of[y]` for each carrier state `y` in `0..carrier_len`.
    pub record_of: Vec<i64>,
    /// Boolean proposition value `holds_p[y]` for each carrier state `y` in `0..carrier_len`.
    pub holds_p: Vec<bool>,
    /// State `x` at which determination is evaluated.
    pub evaluated_state: usize,
    /// Optional set of record values accepted by a record-level gate `gate(r)`.
    /// When supplied, soundness requires `gate(record_of[z]) -> holds_p[z]` across all `z`
    /// (`DER-160` `gate_sound_determined` / `unsound_gate_not_determined`).
    pub accepted_gate_records: Option<Vec<i64>>,
}

impl RecordFiberSpec {
    /// Compute the deterministic SHA-256 digest of this record carrier and evaluated state.
    pub fn compute_record_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, RECORD_FIBER_DOMAIN);
        hash_usize_framed(&mut hasher, self.record_of.len());
        for &rec in &self.record_of {
            hash_i64_framed(&mut hasher, rec);
        }
        hash_usize_framed(&mut hasher, self.holds_p.len());
        for &flag in &self.holds_p {
            hash_bool_framed(&mut hasher, flag);
        }
        hash_usize_framed(&mut hasher, self.evaluated_state);
        match &self.accepted_gate_records {
            Some(records) => {
                hasher.update([1u8]);
                hash_usize_framed(&mut hasher, records.len());
                for &rec in records {
                    hash_i64_framed(&mut hasher, rec);
                }
            }
            None => hasher.update([0u8]),
        }
        finalize_prefixed_sha256(hasher)
    }
}

/// Local checker receipt binding a [`ClaimSpec`] to a specific [`RecordFiberSpec`] and scope (`DER-13000`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalCheckerReceipt {
    /// Canonical SHA-256 digest binding all fields of this local checker receipt.
    pub receipt_sha256: String,
    /// Bound claim identifier.
    pub claim_id: String,
    /// Bound `ClaimSpec::compute_claim_sha256()` digest at check time.
    pub claim_sha256: String,
    /// Bound `RecordFiberSpec::compute_record_sha256()` digest at check time.
    pub record_sha256: String,
    /// Bound evaluation scope tag.
    pub scope_tag: String,
    /// Identifier of the local checker that produced this receipt.
    pub checker_id: String,
}

impl LocalCheckerReceipt {
    /// Issue a fresh SHA-256-bound local checker receipt for `(claim, record_fiber, checker_id)`.
    pub fn issue(
        claim: &ClaimSpec,
        record_fiber: &RecordFiberSpec,
        checker_id: impl Into<String>,
    ) -> Self {
        let mut receipt = Self {
            receipt_sha256: String::new(),
            claim_id: claim.claim_id.clone(),
            claim_sha256: claim.compute_claim_sha256(),
            record_sha256: record_fiber.compute_record_sha256(),
            scope_tag: claim.scope_tag.clone(),
            checker_id: checker_id.into(),
        };
        receipt.receipt_sha256 = receipt.recompute_sha256();
        receipt
    }

    /// Recompute the canonical SHA-256 digest of this local checker receipt.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, LOCAL_RECEIPT_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_str_framed(&mut hasher, &self.claim_sha256);
        hash_str_framed(&mut hasher, &self.record_sha256);
        hash_str_framed(&mut hasher, &self.scope_tag);
        hash_str_framed(&mut hasher, &self.checker_id);
        finalize_prefixed_sha256(hasher)
    }

    /// Verify that `receipt_sha256` equals `recompute_sha256()`.
    pub fn verify_digest(&self) -> bool {
        !self.receipt_sha256.is_empty() && self.receipt_sha256 == self.recompute_sha256()
    }
}

/// Half-open evidence span `[start, end)` with `start < end` (`DER-13001`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvidenceSpan {
    /// Inclusive start offset.
    pub start: u64,
    /// Exclusive end offset (`start < end` required for a bound observation).
    pub end: u64,
}

impl EvidenceSpan {
    /// Check whether `start < end`.
    pub const fn is_valid(self) -> bool {
        self.start < self.end
    }
}

/// One custody relay step binding `parent_digest -> child_digest` (`DER-13001`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CustodyHop {
    /// Identifier of the relay actor extending custody.
    pub relay_actor_id: String,
    /// Digest received from the parent node (either `origin_digest` or prior `child_digest`).
    pub parent_digest: String,
    /// Digest produced by this relay hop.
    pub child_digest: String,
}

/// Compute the canonical origin root digest for `(origin_id, subject, predicate, span)`.
pub fn compute_origin_digest(
    origin_id: &str,
    subject: &str,
    predicate: &str,
    span: EvidenceSpan,
) -> String {
    let mut hasher = Sha256::new();
    hash_bytes_framed(&mut hasher, ORIGIN_DIGEST_DOMAIN);
    hash_str_framed(&mut hasher, origin_id);
    hash_str_framed(&mut hasher, subject);
    hash_str_framed(&mut hasher, predicate);
    hash_u64_framed(&mut hasher, span.start);
    hash_u64_framed(&mut hasher, span.end);
    finalize_prefixed_sha256(hasher)
}

/// Compute the canonical child digest of a custody relay hop `(relay_actor_id, parent_digest)`.
pub fn compute_custody_hop_digest(relay_actor_id: &str, parent_digest: &str) -> String {
    let mut hasher = Sha256::new();
    hash_bytes_framed(&mut hasher, CUSTODY_HOP_DOMAIN);
    hash_str_framed(&mut hasher, relay_actor_id);
    hash_str_framed(&mut hasher, parent_digest);
    finalize_prefixed_sha256(hasher)
}

/// Observation report carrying subject, predicate, span, lineage, and custody chain (`DER-13001`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ObservationReport {
    /// Report tag, label, or session identifier (renaming leaves origin count invariant).
    pub tag: String,
    /// Observed subject identifier.
    pub subject: String,
    /// Observed predicate identifier.
    pub predicate: String,
    /// Evidence span (`Some(start < end)` required to bind an observation).
    pub span: Option<EvidenceSpan>,
    /// Lineage from newest relay down to canonical origin last (`lineage := relay :: lineage`).
    pub origin_lineage: Vec<String>,
    /// Digest anchored at the canonical origin root.
    pub origin_digest: String,
    /// Ordered custody hops from the origin outward.
    pub relay_hops: Vec<CustodyHop>,
}

impl ObservationReport {
    /// Construct a bound root observation directly from `origin_id`.
    pub fn from_origin(
        tag: impl Into<String>,
        subject: impl Into<String>,
        predicate: impl Into<String>,
        span: EvidenceSpan,
        origin_id: impl Into<String>,
    ) -> Self {
        let subject_str = subject.into();
        let predicate_str = predicate.into();
        let origin_str = origin_id.into();
        let origin_digest = compute_origin_digest(&origin_str, &subject_str, &predicate_str, span);
        Self {
            tag: tag.into(),
            subject: subject_str,
            predicate: predicate_str,
            span: Some(span),
            origin_lineage: vec![origin_str],
            origin_digest,
            relay_hops: Vec::new(),
        }
    }

    /// Return a copy of this report under a renamed `tag` (`DER-13001` `tag_invariant`).
    pub fn retag(&self, new_tag: impl Into<String>) -> Self {
        let mut copy = self.clone();
        copy.tag = new_tag.into();
        copy
    }

    /// Relay this report through `relay_actor_id`, prepending to `origin_lineage` and
    /// appending a custody hop (`DER-13001` `relay_invariant`).
    ///
    /// Note: if called on an unbound report with an empty `origin_lineage`, the resulting
    /// report has broken custody (`origin_lineage.len() != relay_hops.len() + 1` and invalid
    /// `origin_digest`), which Gate 4 refuses as `RefusalCode::InterruptedCustody`!
    pub fn relay(&self, relay_actor_id: impl Into<String>) -> Self {
        let actor = relay_actor_id.into();
        let parent_digest = self
            .relay_hops
            .last()
            .map(|hop| hop.child_digest.clone())
            .unwrap_or_else(|| self.origin_digest.clone());
        let child_digest = compute_custody_hop_digest(&actor, &parent_digest);

        let mut next_lineage = Vec::new();
        next_lineage.push(actor.clone());
        next_lineage.extend(self.origin_lineage.iter().cloned());

        let mut next_hops = self.relay_hops.clone();
        next_hops.push(CustodyHop {
            relay_actor_id: actor,
            parent_digest,
            child_digest,
        });

        Self {
            tag: self.tag.clone(),
            subject: self.subject.clone(),
            predicate: self.predicate.clone(),
            span: self.span,
            origin_lineage: next_lineage,
            origin_digest: self.origin_digest.clone(),
            relay_hops: next_hops,
        }
    }

    /// Canonical origin identifier (`origin_lineage.last()`), if non-empty.
    pub fn canonical_origin(&self) -> Option<&str> {
        self.origin_lineage.last().map(String::as_str)
    }
}

/// Finite input for Gate 4 (`DER-160` + `DER-13000` + `DER-13001`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeterminationGateInput {
    /// Claim specification (`claim_id`, `statement`, `bucket`, `holds_on`, `scope_tag`).
    pub claim: ClaimSpec,
    /// Target evaluation claim identifier (must match receipt binding).
    pub target_claim_id: String,
    /// Target evaluation scope tag (must match receipt binding).
    pub target_scope_tag: String,
    /// Checker engine identifier running Gate 4.
    pub checker_id: String,
    /// Local checker receipt (required when `claim.bucket == ClaimBucket::Derived`).
    pub receipt: Option<LocalCheckerReceipt>,
    /// Optional term-provider catalog book (`DER-13000`).
    pub term_book: Option<TermBookSpec>,
    /// Pointwise record-fiber carrier (`DER-160`).
    pub record_fiber: RecordFiberSpec,
    /// Target subject for observation-origin counting (`DER-13001`).
    pub target_subject: String,
    /// Target predicate for observation-origin counting (`DER-13001`).
    pub target_predicate: String,
    /// Submitted observation reports (`DER-13001`).
    pub observations: Vec<ObservationReport>,
    /// Minimum distinct canonical observation origins required (`DER-13001`).
    pub required_independent_witnesses: usize,
}

/// SHA-256-bound certificate emitted when Gate 4 (`DER-160` + `DER-13000` + `DER-13001`) accepts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeterminationCustodyCertificate {
    /// Canonical SHA-256 digest of this certificate.
    pub certificate_sha256: String,
    /// Verified claim identifier.
    pub claim_id: String,
    /// Recomputed `ClaimSpec` digest.
    pub claim_sha256: String,
    /// Recomputed `RecordFiberSpec` digest.
    pub record_sha256: String,
    /// Verified evaluation scope tag.
    pub scope_tag: String,
    /// Non-empty `holds_on` terms.
    pub holds_on: Vec<String>,
    /// Checker engine identifier.
    pub checker_id: String,
    /// Size of the record fiber `{ y | record_of[y] == record_of[x] }`.
    pub fiber_size: usize,
    /// Whether `holds_p[x]` held at the evaluated state (`DER-160` factivity).
    pub factivity_verified: bool,
    /// Whether `Determined r p y` held at every `y` in the record fiber (`DER-160` introspection).
    pub positive_introspection_verified: bool,
    /// Count of bound reports matching `(target_subject, target_predicate)`.
    pub bound_report_count: usize,
    /// Deduplicated count of distinct canonical origins (`DER-13001` `witnessCount`).
    pub distinct_origin_count: usize,
    /// Required minimum distinct origins configured on the check.
    pub required_independent_witnesses: usize,
    /// Deterministic sorted list of distinct canonical origin identifiers.
    pub distinct_origins: Vec<String>,
    /// Domain-separated SHA-256 commitment over all verified bound matching observations
    /// (binding canonical origin, origin digest, span `[start, end)`, and final custody digest).
    pub observations_commitment_sha256: String,
}

impl DeterminationCustodyCertificate {
    /// Recompute the canonical SHA-256 digest of this certificate.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, DETERMINATION_CERT_DOMAIN);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_str_framed(&mut hasher, &self.claim_sha256);
        hash_str_framed(&mut hasher, &self.record_sha256);
        hash_str_framed(&mut hasher, &self.scope_tag);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.checker_id);
        hash_usize_framed(&mut hasher, self.fiber_size);
        hash_bool_framed(&mut hasher, self.factivity_verified);
        hash_bool_framed(&mut hasher, self.positive_introspection_verified);
        hash_usize_framed(&mut hasher, self.bound_report_count);
        hash_usize_framed(&mut hasher, self.distinct_origin_count);
        hash_usize_framed(&mut hasher, self.required_independent_witnesses);
        hash_string_slice_framed(&mut hasher, &self.distinct_origins);
        hash_str_framed(&mut hasher, &self.observations_commitment_sha256);
        finalize_prefixed_sha256(hasher)
    }

    /// Check digest integrity and internal certificate invariants.
    pub fn verify_digest_and_shape(&self) -> bool {
        if self.claim_id.trim().is_empty()
            || self.claim_sha256.trim().is_empty()
            || self.record_sha256.trim().is_empty()
            || self.scope_tag.trim().is_empty()
            || self.checker_id.trim().is_empty()
            || self.holds_on.is_empty()
            || self.holds_on.iter().any(|t| t.trim().is_empty())
            || self.fiber_size == 0
            || !self.factivity_verified
            || !self.positive_introspection_verified
            || self.distinct_origin_count != self.distinct_origins.len()
            || self.distinct_origin_count < self.required_independent_witnesses
            || self.distinct_origin_count > self.bound_report_count
            || self.observations_commitment_sha256.trim().is_empty()
        {
            return false;
        }
        let mut prev_origin: Option<&str> = None;
        for origin in &self.distinct_origins {
            if origin.trim().is_empty() {
                return false;
            }
            if let Some(prev) = prev_origin {
                if origin.as_str() <= prev {
                    return false;
                }
            }
            prev_origin = Some(origin.as_str());
        }
        self.certificate_sha256 == self.recompute_sha256()
    }
}

fn verify_term_book(
    context: &GateContext,
    claim: &ClaimSpec,
    book: &TermBookSpec,
) -> Result<(), GateRefusalReceipt> {
    let mut node_buckets: BTreeMap<&str, ClaimBucket> = BTreeMap::new();
    for (node_id, bucket) in &book.provider_nodes {
        node_buckets.insert(node_id.as_str(), *bucket);
    }
    node_buckets.insert(claim.claim_id.as_str(), claim.bucket);

    let mut catalog_map: BTreeMap<&str, &str> = BTreeMap::new();
    for (term, provider_id) in &book.term_catalog {
        catalog_map.insert(term.as_str(), provider_id.as_str());
    }

    let mut required_providers: BTreeSet<&str> = BTreeSet::new();
    for term in &claim.holds_on {
        let Some(&provider_id) = catalog_map.get(term.as_str()) else {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::UnknownOrInvalidTermProvider,
                RefusalWitnessPayload::TermBookMismatch {
                    claim_id: claim.claim_id.clone(),
                    detail: format!("unknown term {term:?} in term catalog"),
                },
            ));
        };
        let Some(&provider_bucket) = node_buckets.get(provider_id) else {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::UnknownOrInvalidTermProvider,
                RefusalWitnessPayload::TermBookMismatch {
                    claim_id: claim.claim_id.clone(),
                    detail: format!("absent provider node {provider_id:?} for term {term:?}"),
                },
            ));
        };
        // `DER-13000` `bucketOk`: a non-imagined claim may lean only on an owed provider.
        if claim.bucket != ClaimBucket::Imagined && provider_bucket != ClaimBucket::Owed {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::UnknownOrInvalidTermProvider,
                RefusalWitnessPayload::TermBookMismatch {
                    claim_id: claim.claim_id.clone(),
                    detail: format!(
                        "claim bucket {:?} cannot hold on term {term:?} from {:?} provider {provider_id:?}",
                        claim.bucket, provider_bucket
                    ),
                },
            ));
        }
        if provider_id != claim.claim_id.as_str() && provider_bucket == ClaimBucket::Owed {
            required_providers.insert(provider_id);
        }
    }

    let mut incoming_providers: BTreeSet<&str> = BTreeSet::new();
    for (src, dst) in &book.supplies_terms_links {
        if dst == &claim.claim_id {
            incoming_providers.insert(src.as_str());
        }
    }

    if required_providers != incoming_providers {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::UnknownOrInvalidTermProvider,
            RefusalWitnessPayload::TermBookMismatch {
                claim_id: claim.claim_id.clone(),
                detail: format!(
                    "supplies_terms link set {incoming_providers:?} differs from required providers {required_providers:?}"
                ),
            },
        ));
    }

    Ok(())
}

fn verify_observation_custody(
    context: &GateContext,
    obs: &ObservationReport,
) -> Result<String, GateRefusalReceipt> {
    if obs.tag.trim().is_empty() || obs.subject.trim().is_empty() || obs.predicate.trim().is_empty()
    {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: obs.canonical_origin().map(String::from),
                hop_index: None,
                detail: "observation tag, subject, and predicate must be non-empty".into(),
            },
        ));
    }

    let Some(span) = obs.span else {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: obs.canonical_origin().map(String::from),
                hop_index: None,
                detail: "observation missing evidence span".into(),
            },
        ));
    };
    if !span.is_valid() {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: obs.canonical_origin().map(String::from),
                hop_index: None,
                detail: format!(
                    "observation span [{}..{}) does not satisfy start < end",
                    span.start, span.end
                ),
            },
        ));
    }

    if obs.origin_lineage.is_empty() || obs.origin_lineage.iter().any(|entry| entry.trim().is_empty())
    {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: None,
                hop_index: None,
                detail: "observation origin_lineage is empty or contains blank entries".into(),
            },
        ));
    }

    let Some(expected_lineage_len) = obs.relay_hops.len().checked_add(1) else {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::ArithmeticOverflow,
            RefusalWitnessPayload::ArithmeticOverflow {
                operation: "usize::checked_add".into(),
                detail: "overflow computing expected origin_lineage length".into(),
            },
        ));
    };
    if obs.origin_lineage.len() != expected_lineage_len {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: obs.canonical_origin().map(String::from),
                hop_index: None,
                detail: format!(
                    "origin_lineage length {} does not match relay_hops + 1 ({expected_lineage_len}); unbound relay spoofing refused",
                    obs.origin_lineage.len()
                ),
            },
        ));
    }

    let Some(origin_id) = obs.canonical_origin() else {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: None,
                hop_index: None,
                detail: "canonical origin missing".into(),
            },
        ));
    };

    let expected_origin_digest =
        compute_origin_digest(origin_id, &obs.subject, &obs.predicate, span);
    if obs.origin_digest != expected_origin_digest {
        return Err(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InterruptedCustody,
            RefusalWitnessPayload::CustodyBreach {
                observation_tag: obs.tag.clone(),
                origin_id: Some(origin_id.to_string()),
                hop_index: None,
                detail: "origin_digest does not match canonical origin root digest".into(),
            },
        ));
    }

    // `origin_lineage` stores `[newest_relay, ..., first_relay, origin_id]`, while `relay_hops`
    // is ordered from `first_relay` (index 0) outward to `newest_relay`.
    let mut expected_parent = expected_origin_digest;
    let relay_count = obs.relay_hops.len();
    for (hop_idx, hop) in obs.relay_hops.iter().enumerate() {
        let Some(step_from_end) = hop_idx.checked_add(1) else {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "usize::checked_add".into(),
                    detail: "overflow indexing relay lineage".into(),
                },
            ));
        };
        let Some(lineage_idx) = relay_count.checked_sub(step_from_end) else {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::ArithmeticOverflow,
                RefusalWitnessPayload::ArithmeticOverflow {
                    operation: "usize::checked_sub".into(),
                    detail: "underflow indexing relay lineage".into(),
                },
            ));
        };
        let Some(lineage_actor) = obs.origin_lineage.get(lineage_idx) else {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::InterruptedCustody,
                RefusalWitnessPayload::CustodyBreach {
                    observation_tag: obs.tag.clone(),
                    origin_id: Some(origin_id.to_string()),
                    hop_index: Some(hop_idx),
                    detail: "missing lineage actor for relay hop".into(),
                },
            ));
        };
        if hop.relay_actor_id.trim().is_empty() || &hop.relay_actor_id != lineage_actor {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::InterruptedCustody,
                RefusalWitnessPayload::CustodyBreach {
                    observation_tag: obs.tag.clone(),
                    origin_id: Some(origin_id.to_string()),
                    hop_index: Some(hop_idx),
                    detail: format!(
                        "relay hop actor {:?} disagrees with lineage actor {:?}",
                        hop.relay_actor_id, lineage_actor
                    ),
                },
            ));
        }
        if hop.parent_digest != expected_parent {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::InterruptedCustody,
                RefusalWitnessPayload::CustodyBreach {
                    observation_tag: obs.tag.clone(),
                    origin_id: Some(origin_id.to_string()),
                    hop_index: Some(hop_idx),
                    detail: format!(
                        "broken custody link at hop {hop_idx}: parent_digest {:?} != expected {:?}",
                        hop.parent_digest, expected_parent
                    ),
                },
            ));
        }
        let expected_child = compute_custody_hop_digest(&hop.relay_actor_id, &hop.parent_digest);
        if hop.child_digest != expected_child {
            return Err(context.refuse(
                GateKind::DeterminationClaimCustody,
                RefusalCode::InterruptedCustody,
                RefusalWitnessPayload::CustodyBreach {
                    observation_tag: obs.tag.clone(),
                    origin_id: Some(origin_id.to_string()),
                    hop_index: Some(hop_idx),
                    detail: format!(
                        "tampered child_digest at hop {hop_idx}: {:?} != expected {:?}",
                        hop.child_digest, expected_child
                    ),
                },
            ));
        }
        expected_parent = hop.child_digest.clone();
    }

    Ok(origin_id.to_string())
}

/// Evaluate Gate 4: Record-Relative Determination, Claim-Receipt, and Custody Gate
/// (`DER-160` + `DER-13000` + `DER-13001`).
pub fn check_determination_claim_custody_gate(
    input: &DeterminationGateInput,
) -> GateOutcome<DeterminationCustodyCertificate> {
    let context = GateContext::new(
        input.target_claim_id.clone(),
        input.claim.holds_on.clone(),
        input.checker_id.clone(),
    );
    if let Err(receipt) = context.validate(GateKind::DeterminationClaimCustody) {
        return GateOutcome::Refused(receipt);
    }
    if input.claim.claim_id.trim().is_empty() || input.target_scope_tag.trim().is_empty() {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: "claim.claim_id and target_scope_tag must be non-empty".into(),
            },
        ));
    }

    // --- Part A: `DER-13000` Claim-Terms-Receipt Binding ---
    let recomputed_claim_sha256 = input.claim.compute_claim_sha256();
    let target_record_sha256 = input.record_fiber.compute_record_sha256();

    if input.claim.claim_id != input.target_claim_id || input.claim.scope_tag != input.target_scope_tag
    {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::TransplantedCheckerEvidence,
            RefusalWitnessPayload::ClaimReceiptMismatch {
                expected_claim_id: input.target_claim_id.clone(),
                actual_claim_id: input.claim.claim_id.clone(),
                expected_claim_sha256: recomputed_claim_sha256.clone(),
                actual_claim_sha256: recomputed_claim_sha256,
                expected_record_sha256: target_record_sha256.clone(),
                actual_record_sha256: target_record_sha256,
                expected_scope_tag: input.target_scope_tag.clone(),
                actual_scope_tag: input.claim.scope_tag.clone(),
                detail: "claim specification (claim_id, scope_tag) does not match target context"
                    .into(),
            },
        ));
    }

    match &input.receipt {
        None => {
            if input.claim.bucket == ClaimBucket::Derived {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::MissingDerivedReceipt,
                    RefusalWitnessPayload::MissingReceipt {
                        claim_id: input.claim.claim_id.clone(),
                        status_tag: input.claim.bucket.as_str().into(),
                    },
                ));
            }
        }
        Some(local_receipt) => {
            if !local_receipt.verify_digest() {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::TransplantedCheckerEvidence,
                    RefusalWitnessPayload::ClaimReceiptMismatch {
                        expected_claim_id: input.target_claim_id.clone(),
                        actual_claim_id: local_receipt.claim_id.clone(),
                        expected_claim_sha256: recomputed_claim_sha256,
                        actual_claim_sha256: local_receipt.claim_sha256.clone(),
                        expected_record_sha256: target_record_sha256,
                        actual_record_sha256: local_receipt.record_sha256.clone(),
                        expected_scope_tag: input.target_scope_tag.clone(),
                        actual_scope_tag: local_receipt.scope_tag.clone(),
                        detail: "local checker receipt_sha256 failed integrity verification".into(),
                    },
                ));
            }
            if local_receipt.claim_id != input.target_claim_id
                || local_receipt.record_sha256 != target_record_sha256
                || local_receipt.scope_tag != input.target_scope_tag
            {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::TransplantedCheckerEvidence,
                    RefusalWitnessPayload::ClaimReceiptMismatch {
                        expected_claim_id: input.target_claim_id.clone(),
                        actual_claim_id: local_receipt.claim_id.clone(),
                        expected_claim_sha256: recomputed_claim_sha256,
                        actual_claim_sha256: local_receipt.claim_sha256.clone(),
                        expected_record_sha256: target_record_sha256,
                        actual_record_sha256: local_receipt.record_sha256.clone(),
                        expected_scope_tag: input.target_scope_tag.clone(),
                        actual_scope_tag: local_receipt.scope_tag.clone(),
                        detail:
                            "receipt (claim_id, record_sha256, scope_tag) transplanted from another evaluation context"
                                .into(),
                    },
                ));
            }
            if local_receipt.claim_sha256 != recomputed_claim_sha256 {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::ChangedClaimDigest,
                    RefusalWitnessPayload::ClaimReceiptMismatch {
                        expected_claim_id: input.target_claim_id.clone(),
                        actual_claim_id: local_receipt.claim_id.clone(),
                        expected_claim_sha256: local_receipt.claim_sha256.clone(),
                        actual_claim_sha256: recomputed_claim_sha256,
                        expected_record_sha256: target_record_sha256,
                        actual_record_sha256: local_receipt.record_sha256.clone(),
                        expected_scope_tag: input.target_scope_tag.clone(),
                        actual_scope_tag: local_receipt.scope_tag.clone(),
                        detail: "claim statement or holds_on terms changed after receipt issuance"
                            .into(),
                    },
                ));
            }
        }
    }

    if let Some(ref book) = input.term_book {
        if let Err(receipt) = verify_term_book(&context, &input.claim, book) {
            return GateOutcome::Refused(receipt);
        }
    }

    // --- Part B: `DER-13001` Custody Continuity & Origin Deduplication ---
    if input.target_subject.trim().is_empty() || input.target_predicate.trim().is_empty() {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: "target_subject and target_predicate must be non-empty".into(),
            },
        ));
    }

    let mut distinct_origins_set: BTreeSet<String> = BTreeSet::new();
    let mut bound_report_count: usize = 0;
    let mut obs_commit_hasher = Sha256::new();
    hash_bytes_framed(&mut obs_commit_hasher, OBSERVATIONS_COMMITMENT_DOMAIN);
    hash_str_framed(&mut obs_commit_hasher, &input.target_subject);
    hash_str_framed(&mut obs_commit_hasher, &input.target_predicate);

    for obs in &input.observations {
        let origin_id = match verify_observation_custody(&context, obs) {
            Ok(origin) => origin,
            Err(receipt) => return GateOutcome::Refused(receipt),
        };
        if obs.subject == input.target_subject && obs.predicate == input.target_predicate {
            let Some(next_bound) = bound_report_count.checked_add(1) else {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::ArithmeticOverflow,
                    RefusalWitnessPayload::ArithmeticOverflow {
                        operation: "usize::checked_add".into(),
                        detail: "overflow counting bound observation reports".into(),
                    },
                ));
            };
            bound_report_count = next_bound;
            if let Some(span) = obs.span {
                let terminal_digest = obs
                    .relay_hops
                    .last()
                    .map(|hop| hop.child_digest.as_str())
                    .unwrap_or(obs.origin_digest.as_str());
                hash_str_framed(&mut obs_commit_hasher, &origin_id);
                hash_str_framed(&mut obs_commit_hasher, &obs.origin_digest);
                hash_u64_framed(&mut obs_commit_hasher, span.start);
                hash_u64_framed(&mut obs_commit_hasher, span.end);
                hash_str_framed(&mut obs_commit_hasher, terminal_digest);
            }
            distinct_origins_set.insert(origin_id);
        }
    }
    hash_usize_framed(&mut obs_commit_hasher, bound_report_count);
    let observations_commitment_sha256 = finalize_prefixed_sha256(obs_commit_hasher);

    let distinct_origins: Vec<String> = distinct_origins_set.into_iter().collect();
    let distinct_origin_count = distinct_origins.len();
    if distinct_origin_count < input.required_independent_witnesses {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::InsufficientIndependentWitnesses,
            RefusalWitnessPayload::InsufficientOrigins {
                subject: input.target_subject.clone(),
                predicate: input.target_predicate.clone(),
                bound_report_count,
                distinct_origin_count,
                required_independent_witnesses: input.required_independent_witnesses,
                distinct_origins,
            },
        ));
    }

    // --- Part C: `DER-160` Pointwise Record-Fiber Determination ---
    if input.record_fiber.record_of.is_empty() {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::EmptyCarrier,
            RefusalWitnessPayload::InvalidInput {
                detail: "record_fiber carrier must be non-empty".into(),
            },
        ));
    }
    if input.record_fiber.record_of.len() != input.record_fiber.holds_p.len() {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::ShapeMismatch,
            RefusalWitnessPayload::InvalidInput {
                detail: "record_of and holds_p must have equal length".into(),
            },
        ));
    }
    let state_x = input.record_fiber.evaluated_state;
    let Some(&record_x) = input.record_fiber.record_of.get(state_x) else {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::IndexOutOfBounds,
            RefusalWitnessPayload::InvalidInput {
                detail: format!(
                    "evaluated_state {state_x} out of bounds for carrier length {}",
                    input.record_fiber.record_of.len()
                ),
            },
        ));
    };
    let Some(&holds_at_x) = input.record_fiber.holds_p.get(state_x) else {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::IndexOutOfBounds,
            RefusalWitnessPayload::InvalidInput {
                detail: format!("holds_p missing evaluated_state {state_x}"),
            },
        ));
    };

    // Optional record-level gate soundness check (`DER-160` `unsound_gate_not_determined`).
    if let Some(ref accepted_records) = input.record_fiber.accepted_gate_records {
        let accepted_set: BTreeSet<i64> = accepted_records.iter().copied().collect();
        for (state_z, &rec_z) in input.record_fiber.record_of.iter().enumerate() {
            let Some(&holds_z) = input.record_fiber.holds_p.get(state_z) else {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::IndexOutOfBounds,
                    RefusalWitnessPayload::InvalidInput {
                        detail: format!("holds_p missing state {state_z}"),
                    },
                ));
            };
            if accepted_set.contains(&rec_z) && !holds_z {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::UnsoundRecordGate,
                    RefusalWitnessPayload::FiberCounterwitness {
                        evaluated_state: state_x,
                        counterwitness_state: state_z,
                        shared_record: rec_z,
                        holds_at_evaluated: holds_at_x,
                        holds_at_counterwitness: false,
                    },
                ));
            }
        }
    }

    // Factivity (`DER-160` `determined_factive`): `Determined r p x -> p x`.
    if !holds_at_x {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::FactivityViolation,
            RefusalWitnessPayload::FiberCounterwitness {
                evaluated_state: state_x,
                counterwitness_state: state_x,
                shared_record: record_x,
                holds_at_evaluated: false,
                holds_at_counterwitness: false,
            },
        ));
    }

    // Pointwise forall-along-the-record fiber check: `forall y, record(y) == record(x) -> holds_p(y)`.
    let mut fiber_states: Vec<usize> = Vec::new();
    for (state_y, &rec_y) in input.record_fiber.record_of.iter().enumerate() {
        if rec_y == record_x {
            let Some(&holds_y) = input.record_fiber.holds_p.get(state_y) else {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::IndexOutOfBounds,
                    RefusalWitnessPayload::InvalidInput {
                        detail: format!("holds_p missing state {state_y}"),
                    },
                ));
            };
            if !holds_y {
                return GateOutcome::Refused(context.refuse(
                    GateKind::DeterminationClaimCustody,
                    RefusalCode::UndeterminedFiberCounterwitness,
                    RefusalWitnessPayload::FiberCounterwitness {
                        evaluated_state: state_x,
                        counterwitness_state: state_y,
                        shared_record: record_x,
                        holds_at_evaluated: holds_at_x,
                        holds_at_counterwitness: false,
                    },
                ));
            }
            fiber_states.push(state_y);
        }
    }

    // Explicit positive introspection verification (`DER-160` `determined_positive_introspection`):
    // for every `y` in the fiber of `x`, verify `forall z, record(z) == record(y) -> holds_p(z)`.
    let mut positive_introspection_verified = true;
    for &state_y in &fiber_states {
        let Some(&rec_y) = input.record_fiber.record_of.get(state_y) else {
            positive_introspection_verified = false;
            break;
        };
        for (state_z, &rec_z) in input.record_fiber.record_of.iter().enumerate() {
            if rec_z == rec_y {
                let holds_z = input
                    .record_fiber
                    .holds_p
                    .get(state_z)
                    .copied()
                    .unwrap_or(false);
                if !holds_z {
                    positive_introspection_verified = false;
                    break;
                }
            }
        }
    }

    if !positive_introspection_verified || fiber_states.is_empty() {
        return GateOutcome::Refused(context.refuse(
            GateKind::DeterminationClaimCustody,
            RefusalCode::UndeterminedFiberCounterwitness,
            RefusalWitnessPayload::InvalidInput {
                detail: "positive introspection check failed on record fiber".into(),
            },
        ));
    }

    let mut cert = DeterminationCustodyCertificate {
        certificate_sha256: String::new(),
        claim_id: input.claim.claim_id.clone(),
        claim_sha256: recomputed_claim_sha256,
        record_sha256: target_record_sha256,
        scope_tag: input.target_scope_tag.clone(),
        holds_on: input.claim.holds_on.clone(),
        checker_id: input.checker_id.clone(),
        fiber_size: fiber_states.len(),
        factivity_verified: true,
        positive_introspection_verified,
        bound_report_count,
        distinct_origin_count,
        required_independent_witnesses: input.required_independent_witnesses,
        distinct_origins,
        observations_commitment_sha256,
    };
    cert.certificate_sha256 = cert.recompute_sha256();
    GateOutcome::Accepted(cert)
}

// ===========================================================================
// 5. Woland Cross-Engine Receipt Verification (`verify_woland_cross_check`)
// ===========================================================================

/// Certificate or refusal artifact packaged inside an [`OmegaGateBundle`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BundledGateArtifact {
    /// Accepted `DER-13002` descent certificate.
    DescentAccepted(DescentCertificate),
    /// Accepted `DER-13004` closure certificate.
    ClosureAccepted(ClosureCertificate),
    /// Accepted `DER-13003` holonomy exact-potential certificate.
    HolonomyAccepted(HolonomyExactCertificate),
    /// Accepted `DER-160` + `DER-13000` + `DER-13001` certificate.
    DeterminationAccepted(DeterminationCustodyCertificate),
    /// SHA-256-bound refusal receipt from any Stage 8 gate.
    GateRefused(GateRefusalReceipt),
}

impl BundledGateArtifact {
    fn checker_id(&self) -> &str {
        match self {
            Self::DescentAccepted(c) => &c.checker_id,
            Self::ClosureAccepted(c) => &c.checker_id,
            Self::HolonomyAccepted(c) => &c.checker_id,
            Self::DeterminationAccepted(c) => &c.checker_id,
            Self::GateRefused(r) => &r.checker_id,
        }
    }

    fn kind_and_digest(&self) -> (&'static str, &str) {
        match self {
            Self::DescentAccepted(c) => ("descent_accepted", &c.certificate_sha256),
            Self::ClosureAccepted(c) => ("closure_accepted", &c.certificate_sha256),
            Self::HolonomyAccepted(c) => ("holonomy_accepted", &c.certificate_sha256),
            Self::DeterminationAccepted(c) => ("determination_accepted", &c.certificate_sha256),
            Self::GateRefused(r) => ("gate_refused", &r.receipt_sha256),
        }
    }

    fn formatted_digest_entry(&self) -> String {
        let (kind, digest) = self.kind_and_digest();
        format!("{kind}:{digest}")
    }

    fn verify_internal(&self) -> bool {
        match self {
            Self::DescentAccepted(c) => c.verify_digest_and_shape(),
            Self::ClosureAccepted(c) => c.verify_digest_and_shape(),
            Self::HolonomyAccepted(c) => c.verify_digest_and_shape(),
            Self::DeterminationAccepted(c) => c.verify_digest_and_shape(),
            Self::GateRefused(r) => r.verify_digest(),
        }
    }
}

fn compute_bundle_artifacts_sha256(artifact_digests: &[String]) -> String {
    let mut hasher = Sha256::new();
    hash_bytes_framed(&mut hasher, WOLAND_BUNDLE_ARTIFACTS_DOMAIN);
    hash_string_slice_framed(&mut hasher, artifact_digests);
    finalize_prefixed_sha256(hasher)
}

/// Shared header check for Woland cross-check producers and verifiers.
///
/// Requires a non-blank `bundle_id` and `claim_id`, a non-empty `holds_on` list with no blank
/// term, non-blank and distinct `omega_checker_id` / `woland_checker_id`, and at least one
/// artifact (`artifact_count > 0`). Returns the refusal code and detail of the first failed check.
fn validate_cross_check_header(
    bundle_id: &str,
    claim_id: &str,
    holds_on: &[String],
    omega_checker_id: &str,
    woland_checker_id: &str,
    artifact_count: usize,
) -> Result<(), (RefusalCode, String)> {
    if claim_id.trim().is_empty() {
        return Err((RefusalCode::EmptyClaimId, "claim_id must be non-empty".into()));
    }
    if holds_on.is_empty() {
        return Err((
            RefusalCode::EmptyHoldsOnTerms,
            "holds_on terms list must be non-empty".into(),
        ));
    }
    if holds_on.iter().any(|term| term.trim().is_empty()) {
        return Err((
            RefusalCode::EmptyTermEntry,
            "holds_on contains an empty term identifier".into(),
        ));
    }
    if omega_checker_id.trim().is_empty() {
        return Err((
            RefusalCode::EmptyCheckerId,
            "omega_checker_id must be non-empty".into(),
        ));
    }
    if woland_checker_id.trim().is_empty() {
        return Err((
            RefusalCode::EmptyCheckerId,
            "woland_checker_id must be non-empty".into(),
        ));
    }
    if bundle_id.trim().is_empty() {
        return Err((RefusalCode::ShapeMismatch, "bundle_id must be non-empty".into()));
    }
    if omega_checker_id == woland_checker_id {
        return Err((
            RefusalCode::SharedCheckerIdentity,
            format!("omega_checker_id and woland_checker_id share identity {woland_checker_id:?}"),
        ));
    }
    if artifact_count == 0 {
        return Err((RefusalCode::EmptyBundle, "artifact list must be non-empty".into()));
    }
    Ok(())
}

/// Bundle of Stage 8 gate certificates and refusal receipts emitted by an Omega checker.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaGateBundle {
    /// Bundle identifier.
    pub bundle_id: String,
    /// Claim identifier governing the bundle.
    pub claim_id: String,
    /// Non-empty `holds_on` terms carried by the bundle.
    pub holds_on: Vec<String>,
    /// Checker identifier of the Omega engine that produced this bundle.
    pub omega_checker_id: String,
    /// Ordered list of certificates and refusal receipts to cross-verify.
    pub artifacts: Vec<BundledGateArtifact>,
}

/// SHA-256-bound cross-engine verification certificate emitted by Woland.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WolandCrossCheckCertificate {
    /// Canonical SHA-256 digest of this cross-check certificate.
    pub certificate_sha256: String,
    /// Verified bundle identifier.
    pub bundle_id: String,
    /// Verified claim identifier.
    pub claim_id: String,
    /// Verified `holds_on` terms.
    pub holds_on: Vec<String>,
    /// Omega checker identifier (distinct from `woland_checker_id`).
    pub omega_checker_id: String,
    /// Woland checker identifier performing the independent replay.
    pub woland_checker_id: String,
    /// Number of accepted certificates whose SHA-256 digests and shapes verified.
    pub verified_certificate_count: usize,
    /// Number of refusal receipts whose SHA-256 digests verified.
    pub verified_refusal_count: usize,
    /// Ordered `<kind>:<sha256>` entries committing to every verified bundle artifact.
    pub artifact_digests: Vec<String>,
    /// Domain-separated canonical SHA-256 commitment over `artifact_digests`.
    pub bundle_artifacts_sha256: String,
}

impl WolandCrossCheckCertificate {
    /// Recompute the canonical SHA-256 digest of this cross-check certificate.
    pub fn recompute_sha256(&self) -> String {
        let mut hasher = Sha256::new();
        hash_bytes_framed(&mut hasher, WOLAND_CROSS_DOMAIN);
        hash_str_framed(&mut hasher, &self.bundle_id);
        hash_str_framed(&mut hasher, &self.claim_id);
        hash_string_slice_framed(&mut hasher, &self.holds_on);
        hash_str_framed(&mut hasher, &self.omega_checker_id);
        hash_str_framed(&mut hasher, &self.woland_checker_id);
        hash_usize_framed(&mut hasher, self.verified_certificate_count);
        hash_usize_framed(&mut hasher, self.verified_refusal_count);
        hash_string_slice_framed(&mut hasher, &self.artifact_digests);
        hash_str_framed(&mut hasher, &self.bundle_artifacts_sha256);
        finalize_prefixed_sha256(hasher)
    }

    /// Check header fields, digest integrity, artifact commitment, and distinct checker identities.
    pub fn verify_digest(&self) -> bool {
        if validate_cross_check_header(
            &self.bundle_id,
            &self.claim_id,
            &self.holds_on,
            &self.omega_checker_id,
            &self.woland_checker_id,
            self.artifact_digests.len(),
        )
        .is_err()
        {
            return false;
        }
        let Some(total_count) = self
            .verified_certificate_count
            .checked_add(self.verified_refusal_count)
        else {
            return false;
        };
        total_count > 0
            && self.artifact_digests.len() == total_count
            && !self.artifact_digests.iter().any(|entry| entry.trim().is_empty())
            && self.bundle_artifacts_sha256 == compute_bundle_artifacts_sha256(&self.artifact_digests)
            && self.certificate_sha256 == self.recompute_sha256()
    }

    /// Verify that this cross-check certificate matches `bundle` exactly, including every
    /// ordered artifact digest and internal artifact check.
    pub fn verify_against_bundle(&self, bundle: &OmegaGateBundle) -> bool {
        if validate_cross_check_header(
            &self.bundle_id,
            &self.claim_id,
            &self.holds_on,
            &self.omega_checker_id,
            &self.woland_checker_id,
            self.artifact_digests.len(),
        )
        .is_err()
        {
            return false;
        }
        if !self.verify_digest() {
            return false;
        }
        if self.bundle_id != bundle.bundle_id
            || self.claim_id != bundle.claim_id
            || self.holds_on != bundle.holds_on
            || self.omega_checker_id != bundle.omega_checker_id
            || bundle.artifacts.len() != self.artifact_digests.len()
        {
            return false;
        }
        let mut cert_count: usize = 0;
        let mut refusal_count: usize = 0;
        for (idx, artifact) in bundle.artifacts.iter().enumerate() {
            let checker = artifact.checker_id();
            if checker != bundle.omega_checker_id || checker == self.woland_checker_id {
                return false;
            }
            if !artifact.verify_internal() {
                return false;
            }
            let expected_entry = artifact.formatted_digest_entry();
            if self.artifact_digests.get(idx).map(String::as_str) != Some(expected_entry.as_str()) {
                return false;
            }
            match artifact {
                BundledGateArtifact::GateRefused(_) => {
                    let Some(next) = refusal_count.checked_add(1) else {
                        return false;
                    };
                    refusal_count = next;
                }
                _ => {
                    let Some(next) = cert_count.checked_add(1) else {
                        return false;
                    };
                    cert_count = next;
                }
            }
        }
        cert_count == self.verified_certificate_count
            && refusal_count == self.verified_refusal_count
    }
}

/// Cross-verify an [`OmegaGateBundle`] under an independent `woland_checker_id`.
///
/// Refuses shared checker IDs (`omega_checker_id == woland_checker_id` or any artifact carrying
/// `woland_checker_id`) and re-verifies every certificate and refusal SHA-256 digest.
pub fn verify_woland_cross_check(
    omega_bundle: &OmegaGateBundle,
    woland_checker_id: &str,
) -> GateOutcome<WolandCrossCheckCertificate> {
    let woland_trimmed = woland_checker_id.trim();
    let effective_checker = if woland_trimmed.is_empty() {
        "woland-unspecified"
    } else {
        woland_checker_id
    };

    let context = GateContext::new(
        omega_bundle.claim_id.clone(),
        omega_bundle.holds_on.clone(),
        effective_checker.to_string(),
    );
    if woland_trimmed.is_empty() {
        return GateOutcome::Refused(context.refuse(
            GateKind::WolandCrossCheck,
            RefusalCode::EmptyCheckerId,
            RefusalWitnessPayload::InvalidInput {
                detail: "woland_checker_id must be non-empty".into(),
            },
        ));
    }
    if let Err(receipt) = context.validate(GateKind::WolandCrossCheck) {
        return GateOutcome::Refused(receipt);
    }
    if let Err((refusal_code, detail)) = validate_cross_check_header(
        &omega_bundle.bundle_id,
        &omega_bundle.claim_id,
        &omega_bundle.holds_on,
        &omega_bundle.omega_checker_id,
        woland_checker_id,
        omega_bundle.artifacts.len(),
    ) {
        let witness_payload = if refusal_code == RefusalCode::SharedCheckerIdentity {
            RefusalWitnessPayload::CrossCheckMismatch {
                item_index: 0,
                expected_sha256: String::new(),
                recomputed_sha256: String::new(),
                detail,
            }
        } else {
            RefusalWitnessPayload::InvalidInput {
                detail: format!("omega_bundle header: {detail}"),
            }
        };
        return GateOutcome::Refused(context.refuse(
            GateKind::WolandCrossCheck,
            refusal_code,
            witness_payload,
        ));
    }

    let mut verified_certificate_count: usize = 0;
    let mut verified_refusal_count: usize = 0;
    let mut artifact_digests: Vec<String> = Vec::with_capacity(omega_bundle.artifacts.len());

    for (idx, artifact) in omega_bundle.artifacts.iter().enumerate() {
        let artifact_checker = artifact.checker_id();
        if artifact_checker == woland_checker_id || artifact_checker != omega_bundle.omega_checker_id
        {
            return GateOutcome::Refused(context.refuse(
                GateKind::WolandCrossCheck,
                RefusalCode::SharedCheckerIdentity,
                RefusalWitnessPayload::CrossCheckMismatch {
                    item_index: idx,
                    expected_sha256: String::new(),
                    recomputed_sha256: String::new(),
                    detail: format!(
                        "artifact[{idx}] checker_id {artifact_checker:?} violates distinct-engine separation (omega={:?}, woland={woland_checker_id:?})",
                        omega_bundle.omega_checker_id
                    ),
                },
            ));
        }

        match artifact {
            BundledGateArtifact::DescentAccepted(cert) => {
                let recomputed = cert.recompute_sha256();
                if !cert.verify_digest_and_shape() {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::CertificateDigestMismatch,
                        RefusalWitnessPayload::CrossCheckMismatch {
                            item_index: idx,
                            expected_sha256: cert.certificate_sha256.clone(),
                            recomputed_sha256: recomputed,
                            detail: "descent certificate failed digest or factor-table shape check"
                                .into(),
                        },
                    ));
                }
                let Some(next) = verified_certificate_count.checked_add(1) else {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "usize::checked_add".into(),
                            detail: "overflow counting verified certificates".into(),
                        },
                    ));
                };
                verified_certificate_count = next;
            }
            BundledGateArtifact::ClosureAccepted(cert) => {
                let recomputed = cert.recompute_sha256();
                if !cert.verify_digest_and_shape() {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::CertificateDigestMismatch,
                        RefusalWitnessPayload::CrossCheckMismatch {
                            item_index: idx,
                            expected_sha256: cert.certificate_sha256.clone(),
                            recomputed_sha256: recomputed,
                            detail:
                                "closure certificate failed digest or joint-factor-table shape check"
                                    .into(),
                        },
                    ));
                }
                let Some(next) = verified_certificate_count.checked_add(1) else {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "usize::checked_add".into(),
                            detail: "overflow counting verified certificates".into(),
                        },
                    ));
                };
                verified_certificate_count = next;
            }
            BundledGateArtifact::HolonomyAccepted(cert) => {
                let recomputed = cert.recompute_sha256();
                if !cert.verify_digest_and_shape() {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::CertificateDigestMismatch,
                        RefusalWitnessPayload::CrossCheckMismatch {
                            item_index: idx,
                            expected_sha256: cert.certificate_sha256.clone(),
                            recomputed_sha256: recomputed,
                            detail: "holonomy certificate failed digest or zero-tally check".into(),
                        },
                    ));
                }
                let Some(next) = verified_certificate_count.checked_add(1) else {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "usize::checked_add".into(),
                            detail: "overflow counting verified certificates".into(),
                        },
                    ));
                };
                verified_certificate_count = next;
            }
            BundledGateArtifact::DeterminationAccepted(cert) => {
                let recomputed = cert.recompute_sha256();
                if !cert.verify_digest_and_shape() {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::CertificateDigestMismatch,
                        RefusalWitnessPayload::CrossCheckMismatch {
                            item_index: idx,
                            expected_sha256: cert.certificate_sha256.clone(),
                            recomputed_sha256: recomputed,
                            detail:
                                "determination-custody certificate failed digest or invariant check"
                                    .into(),
                        },
                    ));
                }
                let Some(next) = verified_certificate_count.checked_add(1) else {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "usize::checked_add".into(),
                            detail: "overflow counting verified certificates".into(),
                        },
                    ));
                };
                verified_certificate_count = next;
            }
            BundledGateArtifact::GateRefused(receipt) => {
                let recomputed = receipt.recompute_sha256();
                if !receipt.verify_digest() {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::RefusalDigestMismatch,
                        RefusalWitnessPayload::CrossCheckMismatch {
                            item_index: idx,
                            expected_sha256: receipt.receipt_sha256.clone(),
                            recomputed_sha256: recomputed,
                            detail: "refusal receipt failed SHA-256 verification".into(),
                        },
                    ));
                }
                let Some(next) = verified_refusal_count.checked_add(1) else {
                    return GateOutcome::Refused(context.refuse(
                        GateKind::WolandCrossCheck,
                        RefusalCode::ArithmeticOverflow,
                        RefusalWitnessPayload::ArithmeticOverflow {
                            operation: "usize::checked_add".into(),
                            detail: "overflow counting verified refusals".into(),
                        },
                    ));
                };
                verified_refusal_count = next;
            }
        }
        artifact_digests.push(artifact.formatted_digest_entry());
    }

    let bundle_artifacts_sha256 = compute_bundle_artifacts_sha256(&artifact_digests);
    let mut cross_cert = WolandCrossCheckCertificate {
        certificate_sha256: String::new(),
        bundle_id: omega_bundle.bundle_id.clone(),
        claim_id: omega_bundle.claim_id.clone(),
        holds_on: omega_bundle.holds_on.clone(),
        omega_checker_id: omega_bundle.omega_checker_id.clone(),
        woland_checker_id: woland_checker_id.to_string(),
        verified_certificate_count,
        verified_refusal_count,
        artifact_digests,
        bundle_artifacts_sha256,
    };
    cross_cert.certificate_sha256 = cross_cert.recompute_sha256();
    GateOutcome::Accepted(cross_cert)
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
