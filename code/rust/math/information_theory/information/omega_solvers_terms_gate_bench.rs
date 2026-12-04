//! Engine-facing Claim/Terms/Receipt gate and local non-lying solver benchmark (`DER-13005`, `OWE-11000`).
//!
//! Mirrors `fm/lean/Reasoning/ClaimTerms.lean`, `SummarySufficiency.lean`, `ContextualInconsistency.lean`,
//! and `JointErrorLineage.lean`, and shares the exact contract ported into
//! `anomalon/omega_engine/crates_rs/omega_solvers/src/cert_claim_terms_gate.rs`.
//! Zero floating point; deterministic SHA-256 receipt checking and explicit refusal codes.

use super::contextual_inconsistency::{decide_claim_book, BookDecision, ClaimContext};
use super::joint_error_lineage::{
    custody_verified_witness_count, effective_pair_witness_count, CustodyEvent, JointErrorTable,
};
use super::observation_identity::Report;
use super::summary_sufficiency::{evaluate_from_summary, SummaryRefusal};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeBucket {
    Derived,
    Owed,
    Imagined,
}

/// Shared terms item between parties (`AGENTS.md`: `Terms`, `holds_on`, `supplies_terms`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    pub term_id: String,
    pub provider_node: String,
    pub provider_bucket: NodeBucket,
}

/// Cryptographically bound receipt of what was checked against the terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub artifact_id: String,
    pub expected_sha256: String,
    pub actual_payload: Vec<u8>,
    pub checks_passed: bool,
}

/// Engine claim carrying explicit `holds_on` terms, incoming `supplies_terms` links, and receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub claim_id: String,
    pub bucket: NodeBucket,
    pub holds_on: Vec<String>,
    pub supplied_terms: Vec<Terms>,
    pub receipts: Vec<Receipt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateRefusal {
    ImaginedCannotSupplyTerms { provider_node: String, term_id: String },
    EmptyTermsList { claim_id: String },
    UnsuppliedTerm { claim_id: String, term_id: String },
    MissingReceipt { claim_id: String },
    FailedCheckReceipt { artifact_id: String },
    ReceiptDigestMismatch { artifact_id: String },
    SummaryLoss(SummaryRefusal),
    ContextualConflict(BookDecision),
    InsufficientIndependentWitnesses { effective_count: usize, required: usize },
}

impl GateRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            GateRefusal::ImaginedCannotSupplyTerms { .. } => "REFUSE_IMAGINED_TERMS_PROVIDER",
            GateRefusal::EmptyTermsList { .. } => "REFUSE_EMPTY_HOLDS_ON",
            GateRefusal::UnsuppliedTerm { .. } => "REFUSE_UNSUPPLIED_TERM",
            GateRefusal::MissingReceipt { .. } => "REFUSE_MISSING_RECEIPT",
            GateRefusal::FailedCheckReceipt { .. } => "REFUSE_FAILED_RECEIPT",
            GateRefusal::ReceiptDigestMismatch { .. } => "REFUSE_RECEIPT_SHA256_MISMATCH",
            GateRefusal::SummaryLoss(r) => r.code(),
            GateRefusal::ContextualConflict(b) => b.code(),
            GateRefusal::InsufficientIndependentWitnesses { .. } => {
                "REFUSE_INSUFFICIENT_INDEPENDENT_WITNESSES"
            }
        }
    }
}

/// Pure-`std` FIPS 180-4 SHA-256 lowercase hex digest (zero external crate dependency).
pub fn sha256_hex(bytes: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = u64::try_from(bytes.len())
        .ok()
        .and_then(|n| n.checked_mul(8))
        .expect("sha256 payload bit length overflow");
    let mut msg = bytes.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0x00);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

/// Verifies a `Claim` against the Codex non-lying contract (`DER-13000` + `OWE-11000`):
/// 1. Non-empty `holds_on`;
/// 2. Every term in `holds_on` is supplied by an `Owed` or `Derived` provider (never `Imagined`);
/// 3. For `Derived` claims, non-empty `receipts`, every `checks_passed == true`, and every
///    `sha256_hex(actual_payload) == expected_sha256`.
pub fn verify_claim_terms_and_receipts(claim: &Claim) -> Result<(), GateRefusal> {
    if claim.holds_on.is_empty() {
        return Err(GateRefusal::EmptyTermsList {
            claim_id: claim.claim_id.clone(),
        });
    }
    let mut supplied: BTreeMap<&str, &Terms> = BTreeMap::new();
    for t in &claim.supplied_terms {
        if t.provider_bucket == NodeBucket::Imagined {
            return Err(GateRefusal::ImaginedCannotSupplyTerms {
                provider_node: t.provider_node.clone(),
                term_id: t.term_id.clone(),
            });
        }
        supplied.insert(t.term_id.as_str(), t);
    }
    let seen: BTreeSet<&str> = claim.holds_on.iter().map(String::as_str).collect();
    for term_id in seen {
        if !supplied.contains_key(term_id) {
            return Err(GateRefusal::UnsuppliedTerm {
                claim_id: claim.claim_id.clone(),
                term_id: term_id.to_string(),
            });
        }
    }
    if claim.bucket == NodeBucket::Derived {
        if claim.receipts.is_empty() {
            return Err(GateRefusal::MissingReceipt {
                claim_id: claim.claim_id.clone(),
            });
        }
        for r in &claim.receipts {
            if !r.checks_passed {
                return Err(GateRefusal::FailedCheckReceipt {
                    artifact_id: r.artifact_id.clone(),
                });
            }
            if sha256_hex(&r.actual_payload) != r.expected_sha256 {
                return Err(GateRefusal::ReceiptDigestMismatch {
                    artifact_id: r.artifact_id.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Full multi-gate non-lying evaluation pipeline combining:
/// 1. `verify_claim_terms_and_receipts` (`DER-13000`),
/// 2. custody-verified + statistically independent witness threshold (`DER-13001`, `DER-13004`),
/// 3. contextual consistency across claim contexts (`DER-13003`), and
/// 4. summary sufficiency before answering from a summary (`DER-13002`).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_guarded_query(
    claim: &Claim,
    custody_log: &[CustodyEvent],
    subject: &str,
    predicate: &str,
    reports: &[Report],
    joint_errors: &JointErrorTable,
    required_witnesses: usize,
    n_vars: usize,
    contexts: &[ClaimContext],
    n_raw: usize,
    sigma: impl Fn(usize) -> usize,
    query: impl Fn(usize) -> usize,
    summary_val: usize,
) -> Result<usize, GateRefusal> {
    verify_claim_terms_and_receipts(claim)?;

    let verified_reports: Vec<Report> = reports
        .iter()
        .filter(|r| super::joint_error_lineage::lineage_matches_log(custody_log, r))
        .cloned()
        .collect();
    let eff = if required_witnesses >= 2 {
        let cust = custody_verified_witness_count(custody_log, subject, predicate, reports);
        if joint_errors.is_valid() && joint_errors.is_stat_independent() {
            let stat =
                effective_pair_witness_count(subject, predicate, &verified_reports, joint_errors);
            cust.min(stat)
        } else {
            cust.min(1)
        }
    } else {
        custody_verified_witness_count(custody_log, subject, predicate, reports)
    };
    if eff < required_witnesses {
        return Err(GateRefusal::InsufficientIndependentWitnesses {
            effective_count: eff,
            required: required_witnesses,
        });
    }

    match decide_claim_book(n_vars, contexts) {
        BookDecision::AdmittedGlobalWitness { .. } => {}
        other => return Err(GateRefusal::ContextualConflict(other)),
    }

    evaluate_from_summary(n_raw, sigma, query, &summary_val).map_err(GateRefusal::SummaryLoss)
}
