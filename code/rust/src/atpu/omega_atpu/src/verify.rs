//! Replay verifier: decide whether a serialized `(op, run)` pair is evidence for
//! what its receipt says, using only the pair itself.
//!
//! It never calls a proposing engine and never re-solves anything a certificate
//! covers. It
//!
//! 1. checks the receipt schema and recomputes both SHA-256 digests;
//! 2. recomputes `outcome_kind` and `verification` from the outcome and compares
//!    them with the receipt (these fields sit outside the digests, so they are
//!    checked here rather than trusted);
//! 3. applies the VM's own request admission (`admit_op`: moduli, non-empty
//!    and duplicate-free prime lists, shapes, cell bound) and the cumulative
//!    evidence budget to the pair, before checking any certificate;
//! 4. rebuilds the requested proposition from the op (the matrix, or the face
//!    closure and its boundary matrices) under a budget;
//! 5. re-checks every certificate the outcome carries against that proposition,
//!    including that each answers the requested modulus, and that every derived
//!    number (ranks, Betti numbers, torsion list, persistence pairs) follows
//!    from the checked certificates.
//!
//! `CheckBoundarySquaredZero` carries no certificate: its claim is the exact
//! product over Z, so the verifier recomputes that product. A `Stopped` outcome
//! carries no accepted evidence; the verifier checks only that the receipt
//! reports it consistently, not that the stop was necessary.
//!
//! The receipt's `engine` and `crate_version` are provenance labels. They are
//! not evidence and are not checked.

use crate::complex::SimplicialComplex;
use crate::error::{AtpuError, CertificateRejection, RefusalReason};
use crate::matrix::IntMatrix;
use crate::modp::{admit_entries, check_rank_certificate_for};
use crate::persistence::{boundary_columns, check_persistence};
use crate::rational::{check_rational_rank, check_rational_unresolved};
use crate::receipt::{sha256_json, Verification, RECEIPT_SCHEMA};
use crate::vm::{
    admit_evidence, admit_op, outcome_evidence_entries, outcome_kind, verification_of, AtpuBudget,
    AtpuOp, AtpuOutcome, AtpuResult, AtpuRun, TorsionWitness,
};
use serde::{Deserialize, Serialize};
use std::borrow::Cow;

/// Why a pair is not evidence for its receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifyRejection {
    SchemaMismatch {
        found: String,
    },
    OpDigestMismatch,
    OutcomeDigestMismatch,
    OutcomeKindMismatch {
        recorded: String,
        derived: String,
    },
    VerificationMismatch {
        recorded: Verification,
        derived: Verification,
    },
    /// The result's variant is not an answer to this op.
    ResultDoesNotAnswerOp,
    /// A number in the outcome does not follow from the checked certificates.
    ClaimMismatch {
        what: String,
    },
    /// A certificate failed its check against the rebuilt proposition.
    Certificate {
        rejection: CertificateRejection,
    },
    /// The op is one the host refuses, so no answer to it can be certified.
    InputRefused {
        reason: RefusalReason,
    },
}

/// Outcome of a replay that did not end in acceptance.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerifyError {
    /// The pair is not evidence for its receipt.
    Rejected(VerifyRejection),
    /// The verifier could not finish within its own budget. Says nothing about the pair.
    BudgetExhausted {
        resource: String,
        limit: u64,
        required: u64,
    },
    /// The pair could not be serialized for digesting. Fails closed.
    Serialization { detail: String },
}

fn reject(r: VerifyRejection) -> VerifyError {
    VerifyError::Rejected(r)
}

fn claim(what: &str) -> VerifyError {
    reject(VerifyRejection::ClaimMismatch { what: what.into() })
}

impl From<RefusalReason> for VerifyError {
    fn from(reason: RefusalReason) -> Self {
        reject(VerifyRejection::InputRefused { reason })
    }
}

impl From<AtpuError> for VerifyError {
    fn from(e: AtpuError) -> Self {
        match e {
            AtpuError::CertificateRejected { rejection, .. } => {
                reject(VerifyRejection::Certificate { rejection })
            }
            AtpuError::Refused(reason) => reject(VerifyRejection::InputRefused { reason }),
            AtpuError::BudgetExhausted {
                resource,
                limit,
                required,
            } => VerifyError::BudgetExhausted {
                resource,
                limit,
                required,
            },
        }
    }
}

/// Replay `run` against `op`. `Ok` gives what the pair establishes, which equals
/// the receipt's `verification`.
pub fn verify(
    op: &AtpuOp,
    run: &AtpuRun,
    budget: &AtpuBudget,
) -> Result<Verification, VerifyError> {
    let r = &run.receipt;
    if r.schema != RECEIPT_SCHEMA {
        return Err(reject(VerifyRejection::SchemaMismatch {
            found: r.schema.clone(),
        }));
    }
    let digest = |v: Result<String, serde_json::Error>| {
        v.map_err(|e| VerifyError::Serialization {
            detail: e.to_string(),
        })
    };
    if digest(sha256_json(op))? != r.op_sha256 {
        return Err(reject(VerifyRejection::OpDigestMismatch));
    }
    if digest(sha256_json(&run.outcome))? != r.outcome_sha256 {
        return Err(reject(VerifyRejection::OutcomeDigestMismatch));
    }
    let kind = outcome_kind(&run.outcome);
    if r.outcome_kind != kind {
        return Err(reject(VerifyRejection::OutcomeKindMismatch {
            recorded: r.outcome_kind.clone(),
            derived: kind.into(),
        }));
    }
    let derived = verification_of(&run.outcome);
    if r.verification != derived {
        return Err(reject(VerifyRejection::VerificationMismatch {
            recorded: r.verification,
            derived,
        }));
    }
    if matches!(run.outcome, AtpuOutcome::Stopped(_)) {
        return Ok(derived);
    }
    // An answer or a residual exists only for an admitted request: the VM's own
    // admission Contract (moduli, NoPrimes, DuplicatePrime, shapes, cells).
    admit_op(op, budget)?;
    // The evidence the pair carries, in total, before any of it is checked.
    admit_evidence(outcome_evidence_entries(&run.outcome), budget)?;
    match &run.outcome {
        AtpuOutcome::Certified(result) => verify_certified(op, result, budget)?,
        AtpuOutcome::Unresolved { k, residual } => {
            let (matrix, primes): (Cow<'_, IntMatrix>, &Vec<u32>) = match op {
                AtpuOp::RankQ { matrix, primes } => {
                    if *k != 0 {
                        return Err(claim("RankQ residual degree"));
                    }
                    admit_check(matrix.rows, matrix.cols, false, budget)?;
                    (Cow::Borrowed(matrix), primes)
                }
                AtpuOp::BettiQ { facets, primes } => {
                    let cx = complex_of(facets, budget)?;
                    if *k == 0 || *k >= cx.counts().len() {
                        return Err(claim("BettiQ residual degree"));
                    }
                    (Cow::Owned(boundary(&cx, *k, budget)?), primes)
                }
                _ => return Err(reject(VerifyRejection::ResultDoesNotAnswerOp)),
            };
            // Unresolved means every requested prime was tried and fell short.
            let tried: Vec<u32> = residual.prime_ranks.iter().map(|pr| pr.p).collect();
            if &tried != primes {
                return Err(claim("residual primes differ from the request"));
            }
            admit_kernel_bits(&residual.kernel, budget)?;
            check_rational_unresolved(&matrix, residual)?;
        }
        AtpuOutcome::Stopped(_) => {}
    }
    Ok(derived)
}

/// Entries the verifier itself holds to check one `m x n` matrix: the
/// residues, the sparse column and row views (at most `m n` nonzeros each, plus
/// `n` column headers), and, when it rebuilds a boundary, the matrix itself.
/// It never eliminates, so it is not charged for elimination.
pub fn check_entries(rows: usize, cols: usize, rebuilt: bool) -> u128 {
    let (m, n) = (rows as u128, cols as u128);
    let own = if rebuilt { m * n } else { 0 };
    own + 3 * m * n + n
}

fn admit_check(
    rows: usize,
    cols: usize,
    rebuilt: bool,
    budget: &AtpuBudget,
) -> Result<(), VerifyError> {
    Ok(admit_entries(
        "verify_entries",
        check_entries(rows, cols, rebuilt),
        budget,
    )?)
}

/// The bits of a supplied integer kernel, against `max_rational_bits`.
fn admit_kernel_bits(
    k: &crate::rational::IntegerKernelCertificate,
    budget: &AtpuBudget,
) -> Result<(), VerifyError> {
    let bits: u128 = k
        .vectors
        .iter()
        .flatten()
        .map(|x| u128::from(x.bits()) + 1)
        .sum();
    if bits > u128::from(budget.max_rational_bits) {
        return Err(VerifyError::BudgetExhausted {
            resource: "rational_bits".into(),
            limit: budget.max_rational_bits,
            required: u64::try_from(bits).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

fn complex_of(facets: &[Vec<u32>], budget: &AtpuBudget) -> Result<SimplicialComplex, VerifyError> {
    Ok(SimplicialComplex::from_facets(facets, budget.max_cells)?)
}

/// Rebuild `d_k` for checking, admitted first (matrix plus check workspace).
fn boundary(
    cx: &SimplicialComplex,
    k: usize,
    budget: &AtpuBudget,
) -> Result<IntMatrix, VerifyError> {
    let (rows, cols) = cx.boundary_shape(k);
    admit_check(rows, cols, true, budget)?;
    Ok(cx.boundary(k)?)
}

fn verify_certified(
    op: &AtpuOp,
    result: &AtpuResult,
    budget: &AtpuBudget,
) -> Result<(), VerifyError> {
    match (op, result) {
        (
            AtpuOp::RankModP { matrix, p },
            AtpuResult::Rank {
                p: rp,
                rank,
                certificate,
            },
        ) => {
            if rp != p {
                return Err(claim("result modulus"));
            }
            admit_check(matrix.rows, matrix.cols, false, budget)?;
            if check_rank_certificate_for(matrix, *p, certificate)? != *rank {
                return Err(claim("rank"));
            }
        }
        (AtpuOp::RankQ { matrix, primes }, AtpuResult::RankQ { rank, certificate }) => {
            if !primes.contains(&certificate.lower.p) {
                return Err(claim("lower-bound prime was not requested"));
            }
            admit_check(matrix.rows, matrix.cols, false, budget)?;
            admit_kernel_bits(&certificate.kernel, budget)?;
            if check_rational_rank(matrix, certificate)? != *rank {
                return Err(claim("rank over Q"));
            }
        }
        (
            AtpuOp::BettiModP { facets, p },
            AtpuResult::Betti {
                coefficients,
                counts,
                boundary_ranks,
                betti,
                certificates,
            },
        ) => {
            if *coefficients != format!("GF({p})") {
                return Err(claim("coefficients"));
            }
            let cx = complex_of(facets, budget)?;
            let ranks = check_degrees(&cx, counts, boundary_ranks, certificates.len())?;
            for (i, cert) in certificates.iter().enumerate() {
                let k = i + 1;
                let d = boundary(&cx, k, budget)?;
                if check_rank_certificate_for(&d, *p, cert)? != ranks[k] {
                    return Err(claim("boundary rank"));
                }
            }
            if betti_checked(counts, ranks).as_ref() != Some(betti) {
                return Err(claim("Betti numbers"));
            }
        }
        (
            AtpuOp::BettiQ { facets, primes },
            AtpuResult::BettiQ {
                counts,
                boundary_ranks,
                betti,
                certificates,
                prime_checks,
                torsion,
            },
        ) => {
            let cx = complex_of(facets, budget)?;
            let ranks = check_degrees(&cx, counts, boundary_ranks, certificates.len())?;
            if prime_checks.len() != certificates.len() * primes.len() {
                return Err(claim("one prime check per degree and prime"));
            }
            let mut expected_torsion = Vec::new();
            for (i, cert) in certificates.iter().enumerate() {
                let k = i + 1;
                let d = boundary(&cx, k, budget)?;
                if !primes.contains(&cert.lower.p) {
                    return Err(claim("lower-bound prime was not requested"));
                }
                admit_kernel_bits(&cert.kernel, budget)?;
                if check_rational_rank(&d, cert)? != ranks[k] {
                    return Err(claim("boundary rank over Q"));
                }
                for (j, &p) in primes.iter().enumerate() {
                    let pc = &prime_checks[i * primes.len() + j];
                    if pc.k != k || pc.p != p {
                        return Err(claim("prime check order"));
                    }
                    if check_rank_certificate_for(&d, p, &pc.certificate)? != pc.rank {
                        return Err(claim("rank mod p"));
                    }
                    if pc.rank > ranks[k] {
                        return Err(claim("rank mod p exceeds rank over Q"));
                    }
                    if pc.rank < ranks[k] {
                        expected_torsion.push((k, p, pc.rank, ranks[k], i * primes.len() + j));
                    }
                }
            }
            let same = torsion.len() == expected_torsion.len()
                && torsion.iter().zip(&expected_torsion).all(
                    |(t, &(k, p, rank_mod_p, rank_q, index)): (&TorsionWitness, _)| {
                        t.k == k
                            && t.p == p
                            && t.rank_mod_p == rank_mod_p
                            && t.rank_q == rank_q
                            && t.prime_check == index
                    },
                );
            if !same {
                return Err(claim("torsion list"));
            }
            if betti_checked(counts, ranks).as_ref() != Some(betti) {
                return Err(claim("Betti numbers"));
            }
        }
        (AtpuOp::Persistence { filtration }, AtpuResult::Persistence { pairs, certificate }) => {
            // The cell bound was applied by `admit_op`.
            let n = filtration.len() as u128;
            crate::modp::admit_entries("persistence_entries", n * (n + 1), budget)?;
            let d = boundary_columns(filtration)?;
            if check_persistence(&d, certificate)? != *pairs {
                return Err(claim("persistence pairs"));
            }
        }
        (
            AtpuOp::CheckBoundarySquaredZero { facets },
            AtpuResult::BoundarySquaredZero { degrees_checked },
        ) => {
            let cx = complex_of(facets, budget)?;
            let expected: Vec<usize> = (2..cx.counts().len()).collect();
            if *degrees_checked != expected {
                return Err(claim("degrees checked"));
            }
            for &k in degrees_checked {
                let (a, b) = cx.boundary_shape(k - 1);
                let (_, c) = cx.boundary_shape(k);
                let (a, b, c) = (a as u128, b as u128, c as u128);
                crate::modp::admit_entries("boundary_entries", a * b + b * c + a * c, budget)?;
                let product = cx.boundary(k - 1)?.checked_mul(&cx.boundary(k)?);
                if !product.is_some_and(|m| m.is_zero()) {
                    return Err(claim("boundary squared is not zero"));
                }
            }
        }
        _ => return Err(reject(VerifyRejection::ResultDoesNotAnswerOp)),
    }
    Ok(())
}

/// `beta_k = c_k - r_k - r_{k+1}` without trusting the inputs to keep it
/// non-negative: a forged rank list gives `None`, not an underflow.
fn betti_checked(counts: &[usize], ranks: &[usize]) -> Option<Vec<usize>> {
    (0..counts.len())
        .map(|k| {
            counts[k]
                .checked_sub(ranks[k])?
                .checked_sub(ranks.get(k + 1).copied().unwrap_or(0))
        })
        .collect()
}

/// Counts must be the complex's; one certificate per degree `1..=dim`;
/// `boundary_ranks[0] = 0`. Returns the ranks.
fn check_degrees<'a>(
    cx: &SimplicialComplex,
    counts: &[usize],
    boundary_ranks: &'a [usize],
    n_certificates: usize,
) -> Result<&'a [usize], VerifyError> {
    if counts != cx.counts().as_slice() {
        return Err(claim("cell counts"));
    }
    // The VM always records rank d_0 = 0, even for the empty complex.
    let degrees = counts.len().saturating_sub(1);
    if n_certificates != degrees
        || boundary_ranks.len() != counts.len().max(1)
        || boundary_ranks[0] != 0
    {
        return Err(claim("one certificate per degree"));
    }
    Ok(boundary_ranks)
}
