//! Persistent homology over GF(2): column reduction `R = D V` with a checkable certificate.
//!
//! `D` is the full boundary matrix of a filtration (simplices in order, each
//! face before its cofaces). Columns are sparse, as sorted row-index lists.
//! The certificate is `(R, V)` with
//!
//! 1. `V` upper unitriangular: `V_j` contains `j` and only indices `<= j`;
//! 2. `R_j = sum_{i in V_j} D_i` over GF(2);
//! 3. the lowest ones of the nonzero columns of `R` are distinct.
//!
//! These are the standard conditions under which the pairs `(low(R_j), j)` are
//! the persistence pairs of the filtration. The checker verifies 1 to 3 by
//! symmetric differences and a set, and reads the pairs off `R`.

use crate::complex::normalise_simplex;
use crate::error::{AtpuError, CertificateRejection, RefusalReason};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type Column = Vec<usize>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PersistenceCertificate {
    pub reduced: Vec<Column>,
    pub transform: Vec<Column>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PersistencePairs {
    /// `(birth index, death index)` in filtration order.
    pub pairs: Vec<(usize, usize)>,
    /// Indices that are never killed.
    pub essential: Vec<usize>,
}

/// Boundary columns over GF(2), refusing a filtration that is not face-closed in order.
pub fn boundary_columns(filtration: &[Vec<u32>]) -> Result<Vec<Column>, AtpuError> {
    let mut position: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
    let mut cols = Vec::with_capacity(filtration.len());
    for (idx, s) in filtration.iter().enumerate() {
        let s = normalise_simplex(s)?;
        let mut col = Vec::new();
        if s.len() > 1 {
            for i in 0..s.len() {
                let mut face = s.clone();
                face.remove(i);
                match position.get(&face) {
                    Some(&row) => col.push(row),
                    None => {
                        return Err(RefusalReason::FiltrationNotFaceClosed {
                            index: idx,
                            missing_face: face,
                        }
                        .into())
                    }
                }
            }
        }
        col.sort_unstable();
        if position.insert(s.clone(), idx).is_some() {
            return Err(RefusalReason::DuplicateSimplex { simplex: s }.into());
        }
        cols.push(col);
    }
    Ok(cols)
}

/// Symmetric difference of two sorted lists.
pub fn xor_sorted(a: &[usize], b: &[usize]) -> Column {
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::with_capacity(a.len() + b.len());
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Standard left-to-right column reduction on the CPU.
pub fn reduce_cpu(d: &[Column]) -> PersistenceCertificate {
    let mut reduced: Vec<Column> = d.to_vec();
    let mut transform: Vec<Column> = (0..d.len()).map(|j| vec![j]).collect();
    let mut owner: BTreeMap<usize, usize> = BTreeMap::new();
    for j in 0..d.len() {
        while let Some(&low) = reduced[j].last() {
            match owner.get(&low) {
                Some(&i) => {
                    reduced[j] = xor_sorted(&reduced[j], &reduced[i]);
                    transform[j] = xor_sorted(&transform[j], &transform[i]);
                }
                None => {
                    owner.insert(low, j);
                    break;
                }
            }
        }
    }
    PersistenceCertificate { reduced, transform }
}

/// Accept or reject `(R, V)` for `D` by comparison, and read the pairs off `R`.
pub fn check_persistence(
    d: &[Column],
    cert: &PersistenceCertificate,
) -> Result<PersistencePairs, AtpuError> {
    let reject = |r: CertificateRejection| AtpuError::CertificateRejected {
        engine: "host-check".into(),
        rejection: r,
    };
    let n = d.len();
    if cert.reduced.len() != n || cert.transform.len() != n {
        return Err(reject(CertificateRejection::ShapeMismatch {
            what: "persistence columns".into(),
        }));
    }
    let sorted_below = |c: &Column, bound: usize| {
        c.windows(2).all(|w| w[0] < w[1]) && c.last().is_none_or(|&x| x < bound)
    };
    for j in 0..n {
        let v = &cert.transform[j];
        if !sorted_below(v, j + 1) || v.last() != Some(&j) {
            return Err(reject(CertificateRejection::TransformNotUnitriangular {
                column: j,
            }));
        }
        if !sorted_below(&cert.reduced[j], n) {
            return Err(reject(CertificateRejection::ReductionMismatch {
                column: j,
            }));
        }
        let mut acc: Column = Vec::new();
        for &i in v {
            acc = xor_sorted(&acc, &d[i]);
        }
        if acc != cert.reduced[j] {
            return Err(reject(CertificateRejection::ReductionMismatch {
                column: j,
            }));
        }
    }
    let mut lows = BTreeSet::new();
    let mut pairs = Vec::new();
    for (j, col) in cert.reduced.iter().enumerate() {
        if let Some(&low) = col.last() {
            if !lows.insert(low) {
                return Err(reject(CertificateRejection::LowNotUnique { row: low }));
            }
            pairs.push((low, j));
        }
    }
    let essential = (0..n)
        .filter(|&i| cert.reduced[i].is_empty() && !lows.contains(&i))
        .collect();
    pairs.sort_unstable();
    Ok(PersistencePairs { pairs, essential })
}
