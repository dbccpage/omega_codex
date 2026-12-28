//! Rank over GF(p) with a two-sided certificate.
//!
//! Certificate for `rank(A mod p) = r`, where `A` is `m x n`:
//!
//! * lower bound: an `r x m` matrix `X` and `r` pivot columns `c_1 < .. < c_r`
//!   with `(X A)[i][c_j] = [i = j]` mod p. Then `X A Y = I_r` for the column
//!   selection `Y`, so `r = rank(I_r) <= rank(A)`.
//! * upper bound: `n - r` vectors `v_t` with `A v_t = 0` mod p and `v_t` equal to
//!   the unit vector `e_t` on the free (non-pivot) columns. Their restrictions to
//!   the free columns are the identity, so they are independent, so
//!   `nullity(A) >= n - r` and `rank(A) <= r`.
//!
//! The checker only multiplies and inspects. Producing the certificate is the
//! engine's job; [`CpuEngine`] does it by Gauss-Jordan elimination on `[A | I_m]`,
//! and the CUDA engine runs the same elimination on the device.

use crate::error::{AtpuError, CertificateRejection, RefusalReason};
use crate::matrix::IntMatrix;
use serde::{Deserialize, Serialize};

/// Moduli must be below this, so that `a * b + c < 2^63` for residues `a, b, c`.
pub const MODULUS_BOUND: u32 = 1 << 31;

/// Trial division up to `sqrt(p)`. At most 46,341 divisions for `p < 2^31`; it
/// is a proof of primality, not a probabilistic test.
pub fn is_prime_u32(p: u32) -> bool {
    if p < 2 {
        return false;
    }
    if p.is_multiple_of(2) {
        return p == 2;
    }
    let p64 = u64::from(p);
    let mut d: u64 = 3;
    while d * d <= p64 {
        if p64 % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

/// Refuse moduli that are not primes below [`MODULUS_BOUND`].
pub fn admit_modulus(p: u32) -> Result<(), RefusalReason> {
    if p >= MODULUS_BOUND {
        return Err(RefusalReason::ModulusTooLarge { p });
    }
    if !is_prime_u32(p) {
        return Err(RefusalReason::NotPrime { p });
    }
    Ok(())
}

pub fn mul_mod(a: u32, b: u32, p: u32) -> u32 {
    // a, b < p < 2^31, so a*b < 2^62 and the remainder is below p.
    ((u64::from(a) * u64::from(b)) % u64::from(p)) as u32
}

pub fn pow_mod(mut a: u32, mut e: u32, p: u32) -> u32 {
    let mut acc = 1 % p;
    while e > 0 {
        if e & 1 == 1 {
            acc = mul_mod(acc, a, p);
        }
        a = mul_mod(a, a, p);
        e >>= 1;
    }
    acc
}

/// Inverse of a nonzero residue mod a prime, by Fermat: `a^(p-2)`.
pub fn inv_mod(a: u32, p: u32) -> u32 {
    pow_mod(a, p - 2, p)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModPRankCertificate {
    pub p: u32,
    pub rows: usize,
    pub cols: usize,
    pub rank: usize,
    pub pivot_cols: Vec<usize>,
    /// `X`, `rank` rows of length `rows`.
    pub left: Vec<Vec<u32>>,
    /// `n - rank` kernel vectors of length `cols`, unit on the free columns.
    pub kernel: Vec<Vec<u32>>,
}

/// Something that proposes rank certificates. Its output is never trusted unchecked.
pub trait RankEngine {
    fn name(&self) -> String;
    fn rank_certificate(
        &self,
        a: &IntMatrix,
        p: u32,
        budget: &crate::vm::AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError>;
}

/// Entries an `m x n` elimination needs before it allocates: the augmented
/// matrix `m (n + m)` plus the worst-case kernel certificate `n * n`
/// (`n - r <= n` vectors of length `n`). The left factor `r x m` fits inside the
/// augmented matrix's identity half. Computed in `u128`, so it cannot overflow.
pub fn elimination_entries(rows: usize, cols: usize) -> u128 {
    let (m, n) = (rows as u128, cols as u128);
    m * (n + m) + n * n
}

/// Refuse before allocating: malformed shapes are refused, oversize work is budget-exhausted.
pub fn dense_entries_admitted(
    a: &IntMatrix,
    budget: &crate::vm::AtpuBudget,
) -> Result<(), AtpuError> {
    a.validate()?;
    admit_entries("dense_entries", elimination_entries(a.rows, a.cols), budget)
}

/// Compare a precomputed entry count with the dense budget.
pub fn admit_entries(
    resource: &str,
    required: u128,
    budget: &crate::vm::AtpuBudget,
) -> Result<(), AtpuError> {
    if required > u128::from(budget.max_dense_entries) {
        return Err(AtpuError::BudgetExhausted {
            resource: resource.into(),
            limit: budget.max_dense_entries,
            required: u64::try_from(required).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

/// Build the certificate from the reduced augmented matrix `[E | T]`, where
/// `E = T A` is in reduced row echelon form with pivots in rows `0..r` at
/// `pivot_cols`. Shared by every engine so they emit the same certificate shape.
pub fn certificate_from_rref(
    p: u32,
    rows: usize,
    cols: usize,
    aug: &[u32],
    pivot_cols: Vec<usize>,
) -> ModPRankCertificate {
    let width = cols + rows;
    let rank = pivot_cols.len();
    let left = (0..rank)
        .map(|i| aug[i * width + cols..(i + 1) * width].to_vec())
        .collect();
    let mut is_pivot = vec![false; cols];
    for &c in &pivot_cols {
        is_pivot[c] = true;
    }
    let mut kernel = Vec::with_capacity(cols - rank);
    for f in (0..cols).filter(|&c| !is_pivot[c]) {
        let mut v = vec![0u32; cols];
        v[f] = 1;
        for (i, &c) in pivot_cols.iter().enumerate() {
            let e = aug[i * width + f];
            v[c] = if e == 0 { 0 } else { p - e };
        }
        kernel.push(v);
    }
    ModPRankCertificate {
        p,
        rows,
        cols,
        rank,
        pivot_cols,
        left,
        kernel,
    }
}

/// Gauss-Jordan elimination of `[A | I_m]` mod p, row by row, pivoting on the
/// first row (lowest index) with a nonzero entry. Returns the reduced matrix and pivots.
pub fn reduce_augmented_cpu(a: &IntMatrix, p: u32) -> (Vec<u32>, Vec<usize>) {
    let (rows, cols) = (a.rows, a.cols);
    let width = cols + rows;
    let res = a.residues(p);
    let mut m = vec![0u32; rows * width];
    for r in 0..rows {
        m[r * width..r * width + cols].copy_from_slice(&res[r * cols..(r + 1) * cols]);
        m[r * width + cols + r] = 1 % p;
    }
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(piv) = (r..rows).find(|&i| m[i * width + c] != 0) else {
            continue;
        };
        if piv != r {
            for j in 0..width {
                m.swap(piv * width + j, r * width + j);
            }
        }
        let inv = inv_mod(m[r * width + c], p);
        for j in 0..width {
            m[r * width + j] = mul_mod(m[r * width + j], inv, p);
        }
        let pivot_row: Vec<u32> = m[r * width..(r + 1) * width].to_vec();
        for i in 0..rows {
            if i == r {
                continue;
            }
            let f = m[i * width + c];
            if f == 0 {
                continue;
            }
            let neg = p - f;
            for j in 0..width {
                let v = (u64::from(m[i * width + j]) + u64::from(neg) * u64::from(pivot_row[j]))
                    % u64::from(p);
                m[i * width + j] = v as u32;
            }
        }
        pivots.push(c);
        r += 1;
    }
    (m, pivots)
}

/// The reference engine: exact elimination on the host CPU.
#[derive(Clone, Copy, Debug, Default)]
pub struct CpuEngine;

impl RankEngine for CpuEngine {
    fn name(&self) -> String {
        "cpu".into()
    }

    fn rank_certificate(
        &self,
        a: &IntMatrix,
        p: u32,
        budget: &crate::vm::AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError> {
        admit_modulus(p)?;
        dense_entries_admitted(a, budget)?;
        let (m, pivots) = reduce_augmented_cpu(a, p);
        Ok(certificate_from_rref(p, a.rows, a.cols, &m, pivots))
    }
}

/// Accept or reject a certificate as an answer to the request "rank of `A` mod
/// `requested`". The proposition is bound first: a valid certificate for another
/// modulus answers a different question and is rejected.
pub fn check_rank_certificate_for(
    a: &IntMatrix,
    requested: u32,
    cert: &ModPRankCertificate,
) -> Result<usize, AtpuError> {
    if cert.p != requested {
        return Err(AtpuError::CertificateRejected {
            engine: "host-check".into(),
            rejection: CertificateRejection::ModulusMismatch {
                requested,
                certified: cert.p,
            },
        });
    }
    check_rank_certificate(a, cert)
}

/// Accept or reject a rank certificate for `A` by comparison only. This checks
/// the certificate against its own modulus; callers answering a request use
/// [`check_rank_certificate_for`].
pub fn check_rank_certificate(
    a: &IntMatrix,
    cert: &ModPRankCertificate,
) -> Result<usize, AtpuError> {
    let reject = |r: CertificateRejection| AtpuError::CertificateRejected {
        engine: "host-check".into(),
        rejection: r,
    };
    a.validate()?;
    admit_modulus(cert.p)?;
    let p = cert.p;
    let shape = |what: &str| reject(CertificateRejection::ShapeMismatch { what: what.into() });
    if cert.rows != a.rows || cert.cols != a.cols {
        return Err(shape("matrix"));
    }
    let r = cert.rank;
    if r > a.rows.min(a.cols)
        || cert.pivot_cols.len() != r
        || cert.left.len() != r
        || cert.kernel.len() != a.cols - r
    {
        return Err(shape("rank"));
    }
    if cert.pivot_cols.windows(2).any(|w| w[0] >= w[1])
        || cert.pivot_cols.last().is_some_and(|&c| c >= a.cols)
    {
        return Err(reject(CertificateRejection::PivotColumnsNotIncreasing));
    }
    if cert.left.iter().any(|x| x.len() != a.rows) || cert.kernel.iter().any(|v| v.len() != a.cols)
    {
        return Err(shape("vectors"));
    }
    if cert
        .left
        .iter()
        .chain(cert.kernel.iter())
        .any(|v| v.iter().any(|&e| e >= p))
    {
        return Err(reject(CertificateRejection::EntryNotReduced {
            what: "certificate".into(),
        }));
    }
    // Sparse views of A mod p: boundary matrices have a few nonzeros per column,
    // so the products below cost O(nnz) per certificate vector.
    // Built from the stored entries only, so an empty dimension of any size
    // costs nothing (rows with no nonzero satisfy every kernel equation).
    // `a.cols` is bounded by the certificate: it holds `cols - r` kernel vectors
    // of length `cols`, or `r = cols` pivot columns.
    let res = a.residues(p);
    let mut col_nz: Vec<Vec<(usize, u32)>> = vec![Vec::new(); a.cols];
    let mut row_nz: std::collections::BTreeMap<usize, Vec<(usize, u32)>> =
        std::collections::BTreeMap::new();
    for (idx, &e) in res.iter().enumerate() {
        if e != 0 {
            let (i, j) = (idx / a.cols, idx % a.cols);
            col_nz[j].push((i, e));
            row_nz.entry(i).or_default().push((j, e));
        }
    }

    // Lower bound: (X A)[i][c_j] = [i = j].
    for (i, x) in cert.left.iter().enumerate() {
        for (j, &c) in cert.pivot_cols.iter().enumerate() {
            let mut acc: u64 = 0;
            for &(k, e) in &col_nz[c] {
                acc = (acc + u64::from(x[k]) * u64::from(e)) % u64::from(p);
            }
            if acc != u64::from(i == j) {
                return Err(reject(CertificateRejection::LeftInverseFails { i, j }));
            }
        }
    }

    // Upper bound: kernel vectors are unit on the free columns and in the kernel.
    let mut is_pivot = vec![false; a.cols];
    for &c in &cert.pivot_cols {
        is_pivot[c] = true;
    }
    let free: Vec<usize> = (0..a.cols).filter(|&c| !is_pivot[c]).collect();
    for (t, v) in cert.kernel.iter().enumerate() {
        if free
            .iter()
            .enumerate()
            .any(|(s, &f)| v[f] != u32::from(s == t))
        {
            return Err(reject(CertificateRejection::KernelNotNormalised {
                vector: t,
            }));
        }
        for (&row, nz) in &row_nz {
            let mut acc: u64 = 0;
            for &(j, e) in nz {
                acc = (acc + u64::from(e) * u64::from(v[j])) % u64::from(p);
            }
            if acc != 0 {
                return Err(reject(CertificateRejection::KernelVectorNotInKernel {
                    vector: t,
                    row,
                }));
            }
        }
    }
    Ok(r)
}
