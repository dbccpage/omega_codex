//! Rank over Q, certified by one mod-p certificate plus an integer kernel.
//!
//! Lemma (lower bound). If `rank(A mod p) >= r` then `rank_Q(A) >= r`.
//! Proof: over a field, rank is the largest size of a minor that does not
//! vanish. Some `r x r` minor of `A` is nonzero mod p; it is an integer, so it is
//! nonzero; so `rank_Q(A) >= r`.
//!
//! Upper bound. `n - r` integer vectors `v_t` with `A v_t = 0` over Z, whose
//! restrictions to a set of `n - r` free columns form a diagonal matrix with
//! nonzero diagonal, are independent over Q. So `nullity_Q(A) >= n - r`.
//!
//! Together: `rank_Q(A) = r`. Both halves are checked by comparison.
//!
//! Torsion. With nonzero invariant factors `d_1 | .. | d_r` of `A`,
//! `rank(A mod p) = #{i : p does not divide d_i}`. So `rank(A mod p) < rank_Q(A)`
//! exactly when `p | d_r`, that is when the cokernel of `A` has p-torsion. For
//! `A = d_k` that is p-torsion in `H_{k-1}(Z)`.

use crate::error::{AtpuError, CertificateRejection, RefusalReason};
use crate::matrix::IntMatrix;
use crate::modp::{
    admit_entries, check_rank_certificate, check_rank_certificate_for, ModPRankCertificate,
    RankEngine,
};
use crate::vm::AtpuBudget;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IntegerKernelCertificate {
    pub cols: usize,
    /// Strictly increasing free columns, one per kernel vector.
    pub free_cols: Vec<usize>,
    /// Integer kernel vectors; vector `t` is nonzero on `free_cols[t]` and zero on the other free columns.
    pub vectors: Vec<Vec<BigInt>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RationalRankCertificate {
    pub rank: usize,
    pub lower: ModPRankCertificate,
    pub kernel: IntegerKernelCertificate,
}

/// Mod-p ranks seen while searching for a prime that attains `rank_Q`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimeRank {
    pub p: u32,
    pub rank: usize,
}

/// The supplied primes did not close the bounds. Every field is checkable:
/// `kernel` certifies `rank_Q(A) <= upper_bound`, and each mod-p certificate
/// certifies `rank_Q(A) >= its rank`, which is below `upper_bound`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RationalUnresolved {
    pub upper_bound: usize,
    pub prime_ranks: Vec<PrimeRank>,
    pub prime_certificates: Vec<ModPRankCertificate>,
    pub kernel: IntegerKernelCertificate,
}

/// Entries the host's `BigRational` elimination holds: the `m x n` working
/// matrix, its `m` row containers, and at most `n` kernel vectors of length `n`
/// (plus their `n` containers). Counting containers keeps an `m x 0` request
/// from being admitted for free. This bounds the count of numbers; their bit
/// length is metered separately against `max_rational_bits`.
pub fn integer_kernel_entries(rows: usize, cols: usize) -> u128 {
    let (m, n) = (rows as u128, cols as u128);
    m * n + m + n * n + n
}

/// Bits stored by one rational: numerator plus denominator.
fn rational_bits(x: &BigRational) -> u128 {
    u128::from(x.numer().bits()) + u128::from(x.denom().bits())
}

/// Running total of the bits the rational kernel *retains*: the working matrix
/// and the emitted integer vectors, updated on every write, so the stop comes
/// as soon as the retained total passes the limit.
///
/// Not metered individually, and why each is bounded by the retained total `T`:
/// the pivot row clone and the kernel column `v` copy values already counted;
/// `inv` and `f` are single counted values; a product `f * y` has at most
/// `bits(f) + bits(y)` bits; the lcm of the denominators has at most their
/// summed bits. At most a row copy and one product are live together, so peak
/// rational bits are below `3 T`. The value written is computed before it is
/// metered, so one write may exceed the limit by at most that product. This is
/// a retained-value bound, not a measured peak of process memory.
struct BitLedger {
    total: u128,
    limit: u64,
}

impl BitLedger {
    fn new(limit: u64) -> Self {
        Self { total: 0, limit }
    }

    fn add(&mut self, bits: u128) -> Result<(), AtpuError> {
        self.total += bits;
        self.check()
    }

    fn replace(&mut self, old_bits: u128, new: &BigRational) -> Result<(), AtpuError> {
        self.total = self.total - old_bits + rational_bits(new);
        self.check()
    }

    fn check(&self) -> Result<(), AtpuError> {
        if self.total > u128::from(self.limit) {
            return Err(AtpuError::BudgetExhausted {
                resource: "rational_bits".into(),
                limit: self.limit,
                required: u64::try_from(self.total).unwrap_or(u64::MAX),
            });
        }
        Ok(())
    }
}

/// Integer kernel of `A` over Q via exact Gauss-Jordan in `BigRational`. Host-side
/// work, refused on a malformed matrix and admitted against the dense budget
/// first; the bits it holds are metered against `max_rational_bits` throughout.
pub fn integer_kernel(
    a: &IntMatrix,
    budget: &AtpuBudget,
) -> Result<IntegerKernelCertificate, AtpuError> {
    a.validate()?;
    admit_entries(
        "rational_kernel_entries",
        integer_kernel_entries(a.rows, a.cols),
        budget,
    )?;
    let (rows, cols) = (a.rows, a.cols);
    let mut bits = BitLedger::new(budget.max_rational_bits);
    let mut m: Vec<Vec<BigRational>> = Vec::with_capacity(rows);
    for i in 0..rows {
        let mut row = Vec::with_capacity(cols);
        for j in 0..cols {
            let x = BigRational::from_integer(BigInt::from(a.get(i, j)));
            bits.replace(0, &x)?;
            row.push(x);
        }
        m.push(row);
    }
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(piv) = (r..rows).find(|&i| !m[i][c].is_zero()) else {
            continue;
        };
        m.swap(piv, r);
        let inv = m[r][c].recip();
        for x in m[r].iter_mut() {
            let old = rational_bits(x);
            *x = &*x * &inv;
            bits.replace(old, x)?;
        }
        let pivot_row = m[r].clone();
        for (i, row) in m.iter_mut().enumerate() {
            if i == r || row[c].is_zero() {
                continue;
            }
            let f = row[c].clone();
            for (x, y) in row.iter_mut().zip(pivot_row.iter()) {
                if y.is_zero() {
                    continue;
                }
                let old = rational_bits(x);
                *x = &*x - &f * y;
                bits.replace(old, x)?;
            }
        }
        pivots.push(c);
        r += 1;
    }
    let mut is_pivot = vec![false; cols];
    for &c in &pivots {
        is_pivot[c] = true;
    }
    let free_cols: Vec<usize> = (0..cols).filter(|&c| !is_pivot[c]).collect();
    let mut vectors = Vec::with_capacity(free_cols.len());
    for &f in &free_cols {
        let mut v = vec![BigRational::zero(); cols];
        v[f] = BigRational::one();
        for (i, &c) in pivots.iter().enumerate() {
            v[c] = -m[i][f].clone();
        }
        let lcm = v.iter().fold(BigInt::one(), |acc, x| acc.lcm(x.denom()));
        let mut out = Vec::with_capacity(cols);
        for x in &v {
            let y = (x * BigRational::from_integer(lcm.clone())).to_integer();
            bits.add(u128::from(y.bits()) + 1)?;
            out.push(y);
        }
        vectors.push(out);
    }
    Ok(IntegerKernelCertificate {
        cols,
        free_cols,
        vectors,
    })
}

/// Certify `rank_Q(A)`. The engine proposes mod-p certificates; the first prime
/// whose checked rank reaches `n - nullity` closes the bounds. If no supplied
/// prime does, every prime divides `d_r` and the result is a checked
/// [`RationalUnresolved`] that keeps every certificate it rests on.
pub fn rational_rank_certificate(
    a: &IntMatrix,
    primes: &[u32],
    engine: &dyn RankEngine,
    budget: &AtpuBudget,
) -> Result<Result<RationalRankCertificate, RationalUnresolved>, AtpuError> {
    if primes.is_empty() {
        return Err(RefusalReason::NoPrimes.into());
    }
    let kernel = integer_kernel(a, budget)?;
    let target = a.cols - kernel.free_cols.len();
    let mut prime_ranks = Vec::new();
    let mut prime_certificates = Vec::new();
    for &p in primes {
        crate::modp::admit_modulus(p)?;
        crate::modp::dense_entries_admitted(a, budget)?;
        let cert = engine.rank_certificate(a, p, budget)?;
        let rank = check_rank_certificate_for(a, p, &cert)?;
        if rank == target {
            let out = RationalRankCertificate {
                rank,
                lower: cert,
                kernel,
            };
            check_rational_rank(a, &out)?;
            return Ok(Ok(out));
        }
        prime_ranks.push(PrimeRank { p, rank });
        prime_certificates.push(cert);
    }
    let residual = RationalUnresolved {
        upper_bound: target,
        prime_ranks,
        prime_certificates,
        kernel,
    };
    check_rational_unresolved(a, &residual)?;
    Ok(Err(residual))
}

/// Accept or reject an integer kernel by comparison only. Returns the rank upper
/// bound `n - (number of kernel vectors)`.
pub fn check_integer_kernel(
    a: &IntMatrix,
    k: &IntegerKernelCertificate,
) -> Result<usize, AtpuError> {
    a.validate()?;
    let reject = |r: CertificateRejection| AtpuError::CertificateRejected {
        engine: "host-check".into(),
        rejection: r,
    };
    if k.cols != a.cols
        || k.vectors.len() != k.free_cols.len()
        || k.vectors.iter().any(|v| v.len() != a.cols)
    {
        return Err(reject(CertificateRejection::ShapeMismatch {
            what: "integer kernel".into(),
        }));
    }
    if k.free_cols.windows(2).any(|w| w[0] >= w[1])
        || k.free_cols.last().is_some_and(|&c| c >= a.cols)
    {
        return Err(reject(CertificateRejection::PivotColumnsNotIncreasing));
    }
    for (t, v) in k.vectors.iter().enumerate() {
        let diagonal_ok = k.free_cols.iter().enumerate().all(|(s, &f)| {
            if s == t {
                !v[f].is_zero()
            } else {
                v[f].is_zero()
            }
        });
        if !diagonal_ok {
            return Err(reject(CertificateRejection::KernelNotNormalised {
                vector: t,
            }));
        }
        for row in 0..a.rows {
            let mut acc = BigInt::zero();
            for (j, vj) in v.iter().enumerate() {
                let aij = a.get(row, j);
                if aij != 0 && !vj.is_zero() {
                    acc += BigInt::from(aij) * vj;
                }
            }
            if !acc.is_zero() {
                return Err(reject(CertificateRejection::KernelVectorNotInKernel {
                    vector: t,
                    row,
                }));
            }
        }
    }
    Ok(a.cols - k.free_cols.len())
}

/// Accept or reject an unresolved residual: the kernel must give `upper_bound`,
/// each certificate must answer its own listed prime with its listed rank, and
/// every listed rank must fall short of the bound (else it would have closed).
pub fn check_rational_unresolved(
    a: &IntMatrix,
    residual: &RationalUnresolved,
) -> Result<(), AtpuError> {
    let reject = |r: CertificateRejection| AtpuError::CertificateRejected {
        engine: "host-check".into(),
        rejection: r,
    };
    let upper = check_integer_kernel(a, &residual.kernel)?;
    if upper != residual.upper_bound
        || residual.prime_ranks.len() != residual.prime_certificates.len()
    {
        return Err(reject(CertificateRejection::ShapeMismatch {
            what: "unresolved residual".into(),
        }));
    }
    for (pr, cert) in residual
        .prime_ranks
        .iter()
        .zip(&residual.prime_certificates)
    {
        let rank = check_rank_certificate_for(a, pr.p, cert)?;
        if rank != pr.rank || rank >= upper {
            return Err(reject(CertificateRejection::RankBoundsDisagree {
                lower: rank,
                upper,
            }));
        }
    }
    Ok(())
}

/// Accept or reject a rational rank certificate by comparison only.
pub fn check_rational_rank(
    a: &IntMatrix,
    cert: &RationalRankCertificate,
) -> Result<usize, AtpuError> {
    let reject = |r: CertificateRejection| AtpuError::CertificateRejected {
        engine: "host-check".into(),
        rejection: r,
    };
    let lower = check_rank_certificate(a, &cert.lower)?;
    let upper = check_integer_kernel(a, &cert.kernel)?;
    if lower != upper || cert.rank != lower {
        return Err(reject(CertificateRejection::RankBoundsDisagree {
            lower,
            upper,
        }));
    }
    Ok(lower)
}

/// Largest absolute entry, for reporting.
pub fn max_abs_entry(v: &[Vec<BigInt>]) -> BigInt {
    v.iter()
        .flatten()
        .map(Signed::abs)
        .max()
        .unwrap_or_else(BigInt::zero)
}
