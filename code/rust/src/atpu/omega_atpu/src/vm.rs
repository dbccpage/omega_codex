//! The software ATPU: a small instruction set (after NF draft section 16.13)
//! executed against a proposing engine, with every result host-checked.

use crate::complex::SimplicialComplex;
use crate::error::{AtpuError, RefusalReason};
use crate::matrix::IntMatrix;
use crate::modp::{
    admit_entries, admit_modulus, check_rank_certificate_for, dense_entries_admitted,
    elimination_entries, ModPRankCertificate, RankEngine,
};
use crate::persistence::{
    boundary_columns, check_persistence, reduce_cpu, PersistenceCertificate, PersistencePairs,
};
use crate::rational::{rational_rank_certificate, RationalRankCertificate, RationalUnresolved};
use crate::receipt::{sha256_json, AtpuReceipt, Verification, RECEIPT_SCHEMA};
use serde::{Deserialize, Serialize};

/// Declared resource bounds. Reaching one yields `BudgetExhausted`, never a guess.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtpuBudget {
    /// Most simplices a face closure may produce.
    pub max_cells: usize,
    /// Most entries any one dense step may hold: an elimination `[A | I_m]` plus
    /// its kernel certificate, a boundary matrix, a rational kernel, or a
    /// persistence `(R, V)` pair. Checked before allocation.
    pub max_dense_entries: u64,
    /// Most bits (numerators plus denominators) the exact rational kernel may
    /// *retain* at once. This is a retained-value limit, not a process-memory
    /// limit: transient copies (one pivot row, one kernel column, one product,
    /// one lcm) are not metered individually, and each is at most the retained
    /// total, so peak rational bits stay below 3x this value. Per-object
    /// overhead (BigInt headers, Vec capacity) is bounded separately, by the
    /// entry count admitted against `max_dense_entries`.
    #[serde(default = "default_rational_bits")]
    pub max_rational_bits: u64,
    /// Most certificate entries one outcome may retain in total, across all its
    /// certificates. Each certificate fits `max_dense_entries` on its own; this
    /// bounds their sum.
    #[serde(default = "default_evidence_entries")]
    pub max_evidence_entries: u64,
}

/// Default cumulative evidence: 2 * 10^8 entries (about 800 MB of `u32`).
pub const DEFAULT_EVIDENCE_ENTRIES: u64 = 200_000_000;

fn default_evidence_entries() -> u64 {
    DEFAULT_EVIDENCE_ENTRIES
}

/// 2^33 bits = 1 GiB of rational numerators and denominators.
pub const DEFAULT_RATIONAL_BITS: u64 = 1 << 33;

fn default_rational_bits() -> u64 {
    DEFAULT_RATIONAL_BITS
}

impl Default for AtpuBudget {
    fn default() -> Self {
        Self {
            max_cells: 200_000,
            max_dense_entries: 50_000_000,
            max_rational_bits: DEFAULT_RATIONAL_BITS,
            max_evidence_entries: DEFAULT_EVIDENCE_ENTRIES,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AtpuOp {
    /// Rank of an integer matrix mod p.
    RankModP { matrix: IntMatrix, p: u32 },
    /// Rank over Q, trying the primes in order.
    RankQ { matrix: IntMatrix, primes: Vec<u32> },
    /// Betti numbers of the face closure of `facets` with GF(p) coefficients.
    BettiModP { facets: Vec<Vec<u32>>, p: u32 },
    /// Betti numbers over Q, and the supplied primes at which a boundary rank drops (torsion).
    BettiQ {
        facets: Vec<Vec<u32>>,
        primes: Vec<u32>,
    },
    /// GF(2) persistence pairs of a filtration.
    Persistence { filtration: Vec<Vec<u32>> },
    /// Check `d_{k-1} d_k = 0` over Z for every k.
    CheckBoundarySquaredZero { facets: Vec<Vec<u32>> },
}

/// Torsion found in `H_{k-1}(Z)` at prime `p`, from `rank(d_k mod p) < rank_Q(d_k)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TorsionWitness {
    pub k: usize,
    pub p: u32,
    pub rank_mod_p: usize,
    pub rank_q: usize,
    /// Index into the result's `prime_checks` of the checked certificate for
    /// `rank(d_k mod p) = rank_mod_p`. Referenced, not copied.
    pub prime_check: usize,
}

/// A checked `rank(d_k mod p)`, kept for every degree and every requested prime
/// so a verifier can confirm the torsion list is complete by comparison alone.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimeRankCheck {
    pub k: usize,
    pub p: u32,
    pub rank: usize,
    pub certificate: ModPRankCertificate,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AtpuResult {
    Rank {
        p: u32,
        rank: usize,
        certificate: ModPRankCertificate,
    },
    RankQ {
        rank: usize,
        certificate: RationalRankCertificate,
    },
    Betti {
        coefficients: String,
        counts: Vec<usize>,
        boundary_ranks: Vec<usize>,
        betti: Vec<usize>,
        certificates: Vec<ModPRankCertificate>,
    },
    BettiQ {
        counts: Vec<usize>,
        boundary_ranks: Vec<usize>,
        betti: Vec<usize>,
        certificates: Vec<RationalRankCertificate>,
        /// One entry per `(k, p)`, degrees ascending, primes in request order.
        prime_checks: Vec<PrimeRankCheck>,
        /// The entries of `prime_checks` whose rank falls below `rank_Q(d_k)`.
        torsion: Vec<TorsionWitness>,
    },
    Persistence {
        pairs: PersistencePairs,
        certificate: PersistenceCertificate,
    },
    BoundarySquaredZero {
        degrees_checked: Vec<usize>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AtpuOutcome {
    Certified(AtpuResult),
    Stopped(AtpuError),
    /// Bounds did not close within the supplied primes: a typed residual, not a failure of the theory.
    /// `residual` is host-checked: its kernel and every mod-p certificate passed.
    Unresolved {
        k: usize,
        residual: RationalUnresolved,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtpuRun {
    pub outcome: AtpuOutcome,
    pub receipt: AtpuReceipt,
}

fn betti_from_ranks(counts: &[usize], ranks: &[usize]) -> Vec<usize> {
    // ranks[k] = rank d_k for k = 0..=dim, ranks[0] = 0; rank d_{dim+1} = 0.
    (0..counts.len())
        .map(|k| counts[k] - ranks[k] - ranks.get(k + 1).copied().unwrap_or(0))
        .collect()
}

/// The request-admission Contract, shared by the VM and the replay verifier:
/// a request refused here has no answer, certified or unresolved.
pub fn admit_op(op: &AtpuOp, budget: &AtpuBudget) -> Result<(), AtpuError> {
    let admit_primes = |primes: &[u32]| -> Result<(), AtpuError> {
        if primes.is_empty() {
            return Err(RefusalReason::NoPrimes.into());
        }
        let mut seen = std::collections::BTreeSet::new();
        for &p in primes {
            admit_modulus(p)?;
            if !seen.insert(p) {
                return Err(RefusalReason::DuplicatePrime { p }.into());
            }
        }
        Ok(())
    };
    match op {
        AtpuOp::RankModP { matrix, p } => {
            matrix.validate()?;
            admit_modulus(*p)?;
        }
        AtpuOp::RankQ { matrix, primes } => {
            matrix.validate()?;
            admit_primes(primes)?;
        }
        AtpuOp::BettiModP { p, .. } => admit_modulus(*p)?,
        AtpuOp::BettiQ { primes, .. } => admit_primes(primes)?,
        AtpuOp::Persistence { filtration } => {
            if filtration.len() > budget.max_cells {
                return Err(AtpuError::BudgetExhausted {
                    resource: "cells".into(),
                    limit: budget.max_cells as u64,
                    required: filtration.len() as u64,
                });
            }
        }
        AtpuOp::CheckBoundarySquaredZero { .. } => {}
    }
    Ok(())
}

/// Entries a mod-p certificate retains.
pub fn modp_evidence_entries(c: &ModPRankCertificate) -> u128 {
    let vecs: usize = c.left.iter().chain(&c.kernel).map(Vec::len).sum();
    (vecs + c.pivot_cols.len()) as u128
}

/// Entries a rational certificate retains (its mod-p half plus its integer kernel).
pub fn rational_evidence_entries(c: &RationalRankCertificate) -> u128 {
    let k: usize = c.kernel.vectors.iter().map(Vec::len).sum();
    modp_evidence_entries(&c.lower) + (k + c.kernel.free_cols.len()) as u128
}

fn residual_evidence_entries(r: &RationalUnresolved) -> u128 {
    let k: usize = r.kernel.vectors.iter().map(Vec::len).sum();
    let certs: u128 = r.prime_certificates.iter().map(modp_evidence_entries).sum();
    certs + (k + r.kernel.free_cols.len()) as u128
}

/// Total certificate entries an outcome retains. Persistence `(R, V)` is
/// bounded by its own admission and counted here too.
pub fn outcome_evidence_entries(o: &AtpuOutcome) -> u128 {
    match o {
        AtpuOutcome::Stopped(_) => 0,
        AtpuOutcome::Unresolved { residual, .. } => residual_evidence_entries(residual),
        AtpuOutcome::Certified(r) => match r {
            AtpuResult::Rank { certificate, .. } => modp_evidence_entries(certificate),
            AtpuResult::RankQ { certificate, .. } => rational_evidence_entries(certificate),
            AtpuResult::Betti { certificates, .. } => {
                certificates.iter().map(modp_evidence_entries).sum()
            }
            AtpuResult::BettiQ {
                certificates,
                prime_checks,
                ..
            } => {
                certificates
                    .iter()
                    .map(rational_evidence_entries)
                    .sum::<u128>()
                    + prime_checks
                        .iter()
                        .map(|pc| modp_evidence_entries(&pc.certificate))
                        .sum::<u128>()
            }
            AtpuResult::Persistence { certificate, .. } => certificate
                .reduced
                .iter()
                .chain(&certificate.transform)
                .map(|c| c.len() as u128)
                .sum(),
            AtpuResult::BoundarySquaredZero { .. } => 0,
        },
    }
}

/// Running total of retained certificate entries for one outcome.
struct EvidenceLedger<'a> {
    total: u128,
    budget: &'a AtpuBudget,
}

impl<'a> EvidenceLedger<'a> {
    fn new(budget: &'a AtpuBudget) -> Self {
        Self { total: 0, budget }
    }

    fn add(&mut self, entries: u128) -> Result<(), AtpuError> {
        self.total += entries;
        admit_evidence(self.total, self.budget)
    }
}

/// Compare a cumulative evidence count with `max_evidence_entries`.
pub fn admit_evidence(total: u128, budget: &AtpuBudget) -> Result<(), AtpuError> {
    if total > u128::from(budget.max_evidence_entries) {
        return Err(AtpuError::BudgetExhausted {
            resource: "evidence_entries".into(),
            limit: budget.max_evidence_entries,
            required: u64::try_from(total).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

fn checked_rank(
    engine: &dyn RankEngine,
    a: &IntMatrix,
    p: u32,
    budget: &AtpuBudget,
) -> Result<ModPRankCertificate, AtpuError> {
    // Host preflight, independent of the engine: a dishonest or careless engine
    // must not be the only thing standing between a request and a panic or an
    // unbounded allocation.
    admit_modulus(p)?;
    dense_entries_admitted(a, budget)?;
    let cert = engine.rank_certificate(a, p, budget)?;
    check_rank_certificate_for(a, p, &cert).map_err(|e| match e {
        AtpuError::CertificateRejected { rejection, .. } => AtpuError::CertificateRejected {
            engine: engine.name(),
            rejection,
        },
        other => other,
    })?;
    Ok(cert)
}

/// Admit building `d_k` and then eliminating it, before either allocates.
/// Shared by the VM and the bench.
pub fn boundary_admitted(
    cx: &SimplicialComplex,
    k: usize,
    budget: &AtpuBudget,
) -> Result<(), AtpuError> {
    let (rows, cols) = cx.boundary_shape(k);
    admit_entries("boundary_entries", elimination_entries(rows, cols), budget)
}

fn run(
    op: &AtpuOp,
    engine: &dyn RankEngine,
    budget: &AtpuBudget,
) -> Result<AtpuOutcome, AtpuError> {
    admit_op(op, budget)?;
    let mut evidence = EvidenceLedger::new(budget);
    match op {
        AtpuOp::RankModP { matrix, p } => {
            let certificate = checked_rank(engine, matrix, *p, budget)?;
            evidence.add(modp_evidence_entries(&certificate))?;
            Ok(AtpuOutcome::Certified(AtpuResult::Rank {
                p: *p,
                rank: certificate.rank,
                certificate,
            }))
        }
        AtpuOp::RankQ { matrix, primes } => {
            match rational_rank_certificate(matrix, primes, engine, budget)? {
                Ok(certificate) => {
                    evidence.add(rational_evidence_entries(&certificate))?;
                    Ok(AtpuOutcome::Certified(AtpuResult::RankQ {
                        rank: certificate.rank,
                        certificate,
                    }))
                }
                Err(residual) => {
                    evidence.add(residual_evidence_entries(&residual))?;
                    Ok(AtpuOutcome::Unresolved { k: 0, residual })
                }
            }
        }
        AtpuOp::BettiModP { facets, p } => {
            admit_modulus(*p)?;
            let cx = SimplicialComplex::from_facets(facets, budget.max_cells)?;
            let counts = cx.counts();
            let mut ranks = vec![0usize];
            let mut certificates = Vec::new();
            for k in 1..counts.len() {
                boundary_admitted(&cx, k, budget)?;
                let cert = checked_rank(engine, &cx.boundary(k)?, *p, budget)?;
                evidence.add(modp_evidence_entries(&cert))?;
                ranks.push(cert.rank);
                certificates.push(cert);
            }
            let betti = betti_from_ranks(&counts, &ranks);
            Ok(AtpuOutcome::Certified(AtpuResult::Betti {
                coefficients: format!("GF({p})"),
                counts,
                boundary_ranks: ranks,
                betti,
                certificates,
            }))
        }
        AtpuOp::BettiQ { facets, primes } => {
            let cx = SimplicialComplex::from_facets(facets, budget.max_cells)?;
            let counts = cx.counts();
            let mut ranks = vec![0usize];
            let mut certificates = Vec::new();
            let mut torsion = Vec::new();
            let mut prime_checks = Vec::new();
            for k in 1..counts.len() {
                boundary_admitted(&cx, k, budget)?;
                let d = cx.boundary(k)?;
                let cert = match rational_rank_certificate(&d, primes, engine, budget)? {
                    Ok(c) => c,
                    Err(residual) => {
                        // An unresolved degree discards the earlier degrees' evidence.
                        admit_evidence(residual_evidence_entries(&residual), budget)?;
                        return Ok(AtpuOutcome::Unresolved { k, residual });
                    }
                };
                evidence.add(rational_evidence_entries(&cert))?;
                for &p in primes {
                    let mp = checked_rank(engine, &d, p, budget)?;
                    evidence.add(modp_evidence_entries(&mp))?;
                    if mp.rank < cert.rank {
                        torsion.push(TorsionWitness {
                            k,
                            p,
                            rank_mod_p: mp.rank,
                            rank_q: cert.rank,
                            prime_check: prime_checks.len(),
                        });
                    }
                    prime_checks.push(PrimeRankCheck {
                        k,
                        p,
                        rank: mp.rank,
                        certificate: mp,
                    });
                }
                ranks.push(cert.rank);
                certificates.push(cert);
            }
            let betti = betti_from_ranks(&counts, &ranks);
            Ok(AtpuOutcome::Certified(AtpuResult::BettiQ {
                counts,
                boundary_ranks: ranks,
                betti,
                certificates,
                prime_checks,
                torsion,
            }))
        }
        AtpuOp::Persistence { filtration } => {
            // R and V each hold at most n(n+1)/2 row indices.
            let n = filtration.len() as u128;
            admit_entries("persistence_entries", n * (n + 1), budget)?;
            let d = boundary_columns(filtration)?;
            let certificate = reduce_cpu(&d);
            evidence.add(
                certificate
                    .reduced
                    .iter()
                    .chain(&certificate.transform)
                    .map(|c| c.len() as u128)
                    .sum(),
            )?;
            let pairs = check_persistence(&d, &certificate)?;
            Ok(AtpuOutcome::Certified(AtpuResult::Persistence {
                pairs,
                certificate,
            }))
        }
        AtpuOp::CheckBoundarySquaredZero { facets } => {
            let cx = SimplicialComplex::from_facets(facets, budget.max_cells)?;
            let mut degrees_checked = Vec::new();
            for k in 2..cx.counts().len() {
                let (a, b) = cx.boundary_shape(k - 1);
                let (_, c) = cx.boundary_shape(k);
                let (a, b, c) = (a as u128, b as u128, c as u128);
                admit_entries("boundary_entries", a * b + b * c + a * c, budget)?;
                let product = cx.boundary(k - 1)?.checked_mul(&cx.boundary(k)?);
                if !product.is_some_and(|m| m.is_zero()) {
                    return Err(AtpuError::CertificateRejected {
                        engine: "host-check".into(),
                        rejection: crate::error::CertificateRejection::ReductionMismatch {
                            column: k,
                        },
                    });
                }
                degrees_checked.push(k);
            }
            Ok(AtpuOutcome::Certified(AtpuResult::BoundarySquaredZero {
                degrees_checked,
            }))
        }
    }
}

/// The receipt's `outcome_kind`, a function of the outcome.
pub fn outcome_kind(outcome: &AtpuOutcome) -> &'static str {
    match outcome {
        AtpuOutcome::Certified(_) => "Certified",
        AtpuOutcome::Unresolved { .. } => "Unresolved",
        AtpuOutcome::Stopped(AtpuError::Refused(_)) => "Refused",
        AtpuOutcome::Stopped(AtpuError::BudgetExhausted { .. }) => "BudgetExhausted",
        AtpuOutcome::Stopped(AtpuError::CertificateRejected { .. }) => "CertificateRejected",
    }
}

/// The receipt's `verification`, a function of the outcome.
pub fn verification_of(outcome: &AtpuOutcome) -> Verification {
    match outcome {
        AtpuOutcome::Certified(_) => Verification::AnswerCertified,
        AtpuOutcome::Unresolved { .. } => Verification::ResidualChecked,
        AtpuOutcome::Stopped(_) => Verification::NoAcceptedEvidence,
    }
}

/// Execute one op. The outcome is `Certified` only if every certificate passed the host check.
pub fn execute(
    op: &AtpuOp,
    engine: &dyn RankEngine,
    budget: &AtpuBudget,
) -> Result<AtpuRun, serde_json::Error> {
    let outcome = run(op, engine, budget).unwrap_or_else(AtpuOutcome::Stopped);
    let receipt = AtpuReceipt {
        schema: RECEIPT_SCHEMA.into(),
        crate_version: env!("CARGO_PKG_VERSION").into(),
        engine: engine.name(),
        op_sha256: sha256_json(op)?,
        outcome_sha256: sha256_json(&outcome)?,
        outcome_kind: outcome_kind(&outcome).into(),
        verification: verification_of(&outcome),
    };
    Ok(AtpuRun { outcome, receipt })
}
