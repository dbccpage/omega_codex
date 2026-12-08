//! --- Math Contract:
//! Object: finite solver claims, `Terms` (`holds_on`, `supplies_terms`), SHA-256 `Receipt`s,
//!         summary maps, multi-context boolean claim books, rational `2 x 2` joint error tables,
//!         and append-only custody logs.
//! Preconditions: finite inputs; exact integer and `BigRational` arithmetic only (zero `f32`/`f64`).
//! Postconditions: deterministic `Result<T, GateRefusal>` refusing missing/imagined terms,
//!                 unverified or digest-mismatched receipts, insufficient summaries, globally
//!                 inconsistent context books, source-dropping relays, and correlated witness pairs.
//! Authority: None.
//! ---
//!
//! Port of `omega_codex` Milestone 10 (`omega_codex@df6553db`: `DER-13000`, `DER-13001`,
//! `DER-13010..13013`, `OWE-11000`, `OWE-11001`, `OWE-11002`):
//! - `lean4/Reasoning/ClaimTerms.lean` (`DER-13000`)
//! - `lean4/Reasoning/ObservationIdentity.lean` (`DER-13001`)
//! - `lean4/Reasoning/SummarySufficiency.lean` (`DER-13010`, Slice 10.3, `OWE-11002`)
//! - `lean4/Reasoning/ContextualInconsistency.lean` (`DER-13011`, Slice 10.4)
//! - `lean4/Reasoning/JointErrorLineage.lean` (`DER-13012`, `DER-13013`, `OWE-11001`)

// Origin: omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs
// Claim: urn:omega:crates_rs:omega-solvers:cert-claim-terms-gate:v1
// AuthorityEffect: None
// Scope Fence: Finite exact checks on submitted terms, receipts, summaries, contexts, and custody logs only.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bucket {
    Derived,
    Owed,
    Imagined,
}

/// Shared terms entry (`Terms`, `holds_on`, `supplies_terms`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    pub term_id: String,
    pub provider_node: String,
    pub provider_bucket: Bucket,
}

/// SHA-256 bound receipt of what was checked against the terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub check_id: String,
    pub expected_sha256: String,
    pub actual_bytes: Vec<u8>,
    pub passed: bool,
}

/// Solver-emitted claim carrying its bucket, `holds_on` term list, `supplies_terms` links, and receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub claim_id: String,
    pub bucket: Bucket,
    pub holds_on: Vec<String>,
    pub supplies_terms: Vec<Terms>,
    pub receipts: Vec<Receipt>,
}

/// Observation report carrying half-open span and `[relays..., origin]` lineage (`DER-13001`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservationReport {
    pub tag: String,
    pub subject: String,
    pub predicate: String,
    pub span: Option<(u64, u64)>,
    pub lineage: Vec<String>,
}

impl ObservationReport {
    pub fn origin(&self) -> Option<&str> {
        self.lineage.last().map(String::as_str)
    }

    pub fn is_bound(&self) -> bool {
        matches!(self.span, Some((a, b)) if a < b) && !self.lineage.is_empty()
    }
}

/// Append-only custody event (newest event first, matching `JointErrorLineage.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CustodyEvent {
    Emit {
        tag: String,
        origin_actor: String,
    },
    Forward {
        new_tag: String,
        parent_tag: String,
        relay_actor: String,
    },
}

/// Exact `2 x 2` joint error distribution `(p00, p01, p10, p11)` over `BigRational` (`OWE-11001`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointErrorTable {
    pub p00: BigRational,
    pub p01: BigRational,
    pub p10: BigRational,
    pub p11: BigRational,
}

impl JointErrorTable {
    pub fn is_valid(&self) -> bool {
        !self.p00.is_negative()
            && !self.p01.is_negative()
            && !self.p10.is_negative()
            && !self.p11.is_negative()
            && (&self.p00 + &self.p01 + &self.p10 + &self.p11) == BigRational::one()
    }

    pub fn covariance(&self) -> BigRational {
        let ea = &self.p10 + &self.p11;
        let eb = &self.p01 + &self.p11;
        &self.p11 - ea * eb
    }

    pub fn is_stat_independent(&self) -> bool {
        &self.p00 * &self.p11 == &self.p01 * &self.p10
    }
}

pub fn checked_rat_frac(num: i64, den: i64) -> Option<BigRational> {
    if den == 0 {
        None
    } else {
        Some(BigRational::new(BigInt::from(num), BigInt::from(den)))
    }
}

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    checked_rat_frac(num, den).expect("rat_frac requires nonzero denominator")
}

pub fn product_error_dist(qa: &BigRational, qb: &BigRational) -> JointErrorTable {
    let one = BigRational::one();
    let ca = &one - qa;
    let cb = &one - qb;
    JointErrorTable {
        p00: &ca * &cb,
        p01: &ca * qb,
        p10: qa * &cb,
        p11: qa * qb,
    }
}

pub fn shared_upstream_error_dist(
    s: &BigRational,
    a: &BigRational,
    b: &BigRational,
) -> JointErrorTable {
    let one = BigRational::one();
    let cs = &one - s;
    let ca = &one - a;
    let cb = &one - b;
    JointErrorTable {
        p00: &cs * &ca * &cb,
        p01: &cs * &ca * b,
        p10: &cs * a * &cb,
        p11: s + &cs * a * b,
    }
}

/// Finite boolean context over `n_vars <= 6` (`DER-13011`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimContext {
    pub name: String,
    pub accepted_mask: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateRefusal {
    EmptyHoldsOn { claim_id: String },
    ImaginedTermsProvider { provider_node: String, term_id: String },
    UnsuppliedTerm { claim_id: String, term_id: String },
    MissingReceipt { claim_id: String },
    FailedReceipt { check_id: String },
    ReceiptSha256Mismatch { check_id: String },
    InsufficientSummary { witness_left: usize, witness_right: usize },
    UnknownSummaryValue,
    TooManyContextVariables { n_vars: usize, max_vars: usize },
    EmptyContext { context_index: usize },
    ContextualObstruction { pairwise_consistent: bool },
    InsufficientIndependentWitnesses { effective_count: usize, required: usize },
}

impl GateRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            GateRefusal::EmptyHoldsOn { .. } => "REFUSE_EMPTY_HOLDS_ON",
            GateRefusal::ImaginedTermsProvider { .. } => "REFUSE_IMAGINED_TERMS_PROVIDER",
            GateRefusal::UnsuppliedTerm { .. } => "REFUSE_UNSUPPLIED_TERM",
            GateRefusal::MissingReceipt { .. } => "REFUSE_MISSING_RECEIPT",
            GateRefusal::FailedReceipt { .. } => "REFUSE_FAILED_RECEIPT",
            GateRefusal::ReceiptSha256Mismatch { .. } => "REFUSE_RECEIPT_SHA256_MISMATCH",
            GateRefusal::InsufficientSummary { .. } => "REFUSE_INSUFFICIENT_SUMMARY",
            GateRefusal::UnknownSummaryValue => "REFUSE_UNKNOWN_SUMMARY",
            GateRefusal::TooManyContextVariables { .. } => "REFUSE_TOO_MANY_CONTEXT_VARIABLES",
            GateRefusal::EmptyContext { .. } => "REFUSE_EMPTY_CONTEXT",
            GateRefusal::ContextualObstruction { .. } => "REFUSE_CONTEXTUAL_OBSTRUCTION",
            GateRefusal::InsufficientIndependentWitnesses { .. } => {
                "REFUSE_INSUFFICIENT_INDEPENDENT_WITNESSES"
            }
        }
    }
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

/// Verifies `Claim` terms and SHA-256 receipts (`DER-13000`).
pub fn verify_claim(claim: &Claim) -> Result<(), GateRefusal> {
    if claim.holds_on.is_empty() {
        return Err(GateRefusal::EmptyHoldsOn {
            claim_id: claim.claim_id.clone(),
        });
    }
    let mut supplied: BTreeMap<&str, &Terms> = BTreeMap::new();
    for t in &claim.supplies_terms {
        if t.provider_bucket == Bucket::Imagined && claim.bucket != Bucket::Imagined {
            return Err(GateRefusal::ImaginedTermsProvider {
                provider_node: t.provider_node.clone(),
                term_id: t.term_id.clone(),
            });
        }
        supplied.insert(t.term_id.as_str(), t);
    }
    let needed: BTreeSet<&str> = claim.holds_on.iter().map(String::as_str).collect();
    for tid in needed {
        if !supplied.contains_key(tid) {
            return Err(GateRefusal::UnsuppliedTerm {
                claim_id: claim.claim_id.clone(),
                term_id: tid.to_string(),
            });
        }
    }
    if claim.bucket == Bucket::Derived {
        if claim.receipts.is_empty() {
            return Err(GateRefusal::MissingReceipt {
                claim_id: claim.claim_id.clone(),
            });
        }
        for r in &claim.receipts {
            if !r.passed {
                return Err(GateRefusal::FailedReceipt {
                    check_id: r.check_id.clone(),
                });
            }
            if sha256_hex(&r.actual_bytes) != r.expected_sha256 {
                return Err(GateRefusal::ReceiptSha256Mismatch {
                    check_id: r.check_id.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Reconstructs actual `[relays..., origin]` lineage from `log` (`DER-13012`).
pub fn actual_lineage(log: &[CustodyEvent], query_tag: &str) -> Option<Vec<String>> {
    let (head, rest) = log.split_first()?;
    match head {
        CustodyEvent::Emit { tag, origin_actor } => {
            if tag == query_tag {
                Some(vec![origin_actor.clone()])
            } else {
                actual_lineage(rest, query_tag)
            }
        }
        CustodyEvent::Forward {
            new_tag,
            parent_tag,
            relay_actor,
        } => {
            if new_tag == query_tag {
                let mut lin = actual_lineage(rest, parent_tag)?;
                lin.insert(0, relay_actor.clone());
                Some(lin)
            } else {
                actual_lineage(rest, query_tag)
            }
        }
    }
}

pub fn custody_verified_origins<'a>(
    log: &[CustodyEvent],
    subject: &str,
    predicate: &str,
    reports: &'a [ObservationReport],
) -> BTreeSet<&'a str> {
    reports
        .iter()
        .filter(|r| {
            r.subject == subject
                && r.predicate == predicate
                && r.is_bound()
                && actual_lineage(log, &r.tag).as_ref() == Some(&r.lineage)
        })
        .filter_map(ObservationReport::origin)
        .collect()
}

/// Effective witness count combining custody-log verification and `2 x 2` statistical independence (`OWE-11001`).
pub fn effective_witness_count(
    log: &[CustodyEvent],
    subject: &str,
    predicate: &str,
    reports: &[ObservationReport],
    joint_errors: &JointErrorTable,
) -> usize {
    let raw = custody_verified_origins(log, subject, predicate, reports).len();
    if raw == 2 {
        if joint_errors.is_valid() && joint_errors.is_stat_independent() {
            2
        } else {
            1
        }
    } else {
        raw
    }
}

/// Checks global consistency of a finite boolean context book (`DER-13011`).
pub fn check_context_book(n_vars: usize, contexts: &[ClaimContext]) -> Result<usize, GateRefusal> {
    if n_vars > 6 {
        return Err(GateRefusal::TooManyContextVariables {
            n_vars,
            max_vars: 6,
        });
    }
    let u = if n_vars == 6 {
        u64::MAX
    } else {
        (1u64 << (1usize << n_vars)) - 1
    };
    for (idx, c) in contexts.iter().enumerate() {
        if (c.accepted_mask & u) == 0 {
            return Err(GateRefusal::EmptyContext { context_index: idx });
        }
    }
    let mut inter = u;
    for c in contexts {
        inter &= c.accepted_mask;
    }
    if inter != 0 {
        return Ok(inter.trailing_zeros() as usize);
    }
    let mut pairwise = true;
    for i in 0..contexts.len() {
        for j in (i + 1)..contexts.len() {
            if (contexts[i].accepted_mask & contexts[j].accepted_mask & u) == 0 {
                pairwise = false;
            }
        }
    }
    Err(GateRefusal::ContextualObstruction {
        pairwise_consistent: pairwise,
    })
}

/// Evaluates `query` from summary `summary_val` only when `sigma` is answer-preserving (`DER-13010`).
pub fn evaluate_sufficient_summary<S, Q, Sum, Ans>(
    n_raw: usize,
    sigma: S,
    query: Q,
    summary_val: &Sum,
) -> Result<Ans, GateRefusal>
where
    S: Fn(usize) -> Sum,
    Q: Fn(usize) -> Ans,
    Sum: Eq,
    Ans: Eq,
{
    for x in 0..n_raw {
        for y in (x + 1)..n_raw {
            if sigma(x) == sigma(y) && query(x) != query(y) {
                return Err(GateRefusal::InsufficientSummary {
                    witness_left: x,
                    witness_right: y,
                });
            }
        }
    }
    for x in 0..n_raw {
        if &sigma(x) == summary_val {
            return Ok(query(x));
        }
    }
    Err(GateRefusal::UnknownSummaryValue)
}

/// Full guarded solver evaluation pipeline (`OWE-11000`): refuses every dishonest/lossy mode before
/// returning a summary-derived answer.
#[allow(clippy::too_many_arguments)]
pub fn run_non_lying_solver_gate(
    claim: &Claim,
    custody_log: &[CustodyEvent],
    subject: &str,
    predicate: &str,
    reports: &[ObservationReport],
    joint_errors: &JointErrorTable,
    required_witnesses: usize,
    n_vars: usize,
    contexts: &[ClaimContext],
    n_raw: usize,
    sigma: impl Fn(usize) -> usize,
    query: impl Fn(usize) -> usize,
    summary_val: usize,
) -> Result<usize, GateRefusal> {
    verify_claim(claim)?;
    let eff = effective_witness_count(custody_log, subject, predicate, reports, joint_errors);
    if eff < required_witnesses {
        return Err(GateRefusal::InsufficientIndependentWitnesses {
            effective_count: eff,
            required: required_witnesses,
        });
    }
    let _witness = check_context_book(n_vars, contexts)?;
    evaluate_sufficient_summary(n_raw, sigma, query, &summary_val)
}
