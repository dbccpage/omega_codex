//! Rational geometry retained from lggr/streaming.py without its application API.
//! Existing DAG/Atlas records:
//! LGGR-L-LggrVIII-realizable_defect_soundness_kernel_intersection
//! LGGR-L-LggrVIII-centered_gram_kernel_nullspace_obstruction
//! LGGR-L-LggrVIII-discrete_hodge_harmonic_orthogonality_and_decomposition
//! LGGR-L-LggrVIII-hodge_laplacian_energy_sum_of_squares_kernel
//! These algorithms extend finite executable checks, not the scope of Lean proofs.
use crate::{
    linear::{self, Matrix, Vector},
    q, Q,
};
use num_traits::{Signed, Zero};

pub fn dot(a: &[Q], b: &[Q]) -> Result<Q, String> {
    if a.len() != b.len() {
        return Err("dot dimension mismatch".into());
    }
    Ok(a.iter().zip(b).map(|(x, y)| x * y).sum())
}

pub fn nullspace(a: &Matrix) -> Result<Vec<Vector>, String> {
    let (m, n) = linear::shape(a)?;
    let mut w = a.clone();
    let mut pivots = Vec::new();
    for col in 0..n {
        let row = pivots.len();
        let Some(k) = (row..m).find(|i| !w[*i][col].is_zero()) else {
            continue;
        };
        w.swap(row, k);
        let scale = w[row][col].clone();
        for v in &mut w[row] {
            *v /= &scale;
        }
        for i in 0..m {
            if i == row {
                continue;
            }
            let factor = w[i][col].clone();
            for j in 0..n {
                let v = &factor * &w[row][j];
                w[i][j] -= v;
            }
        }
        pivots.push(col);
    }
    Ok((0..n)
        .filter(|j| !pivots.contains(j))
        .map(|j| {
            let mut v = vec![q(0); n];
            v[j] = q(1);
            for (row, col) in pivots.iter().enumerate() {
                v[*col] = -&w[row][j];
            }
            v
        })
        .collect())
}

#[derive(Debug)]
pub struct Soundness {
    pub ambient_blindspot_dimension: usize,
    pub realizable_blindspot_dimension: usize,
    pub stealth_assignment: Option<Vector>,
}

/// Construct an assignment whose nonzero defect is invisible to measurement,
/// normalized to the requested L1 severity; absence means the finite rank test is sound.
pub fn soundness(d: &Matrix, measurement: &Matrix, severity: &Q) -> Result<Soundness, String> {
    if !severity.is_positive() {
        return Err("severity must be positive".into());
    }
    let (m, _) = linear::shape(d)?;
    let (_, k) = linear::shape(measurement)?;
    if m != k {
        return Err("measurement dimension mismatch".into());
    }
    let qd = linear::matmul(measurement, d)?;
    let dimension = linear::rank(d)? - linear::rank(&qd)?;
    let mut witness = None;
    if dimension > 0 {
        for s in nullspace(&qd)? {
            let ds = linear::matvec(d, &s)?;
            let norm: Q = ds.iter().map(Signed::abs).sum();
            if norm.is_positive() {
                witness = Some(s.iter().map(|v| v * severity / &norm).collect());
                break;
            }
        }
        if witness.is_none() {
            return Err("rank loss without a witness".into());
        }
    }
    Ok(Soundness {
        ambient_blindspot_dimension: m - linear::rank(measurement)?,
        realizable_blindspot_dimension: dimension,
        stealth_assignment: witness,
    })
}

#[derive(Debug)]
pub struct Hodge {
    pub exact: Vector,
    pub coexact: Vector,
    pub harmonic: Vector,
}

/// Euclidean orthogonal projections on a finite rational complex; empty D1
/// declares no 2-cells. Malformed complexes are rejected before classification.
pub fn hodge(d0: &Matrix, d1: &Matrix, h: &[Q]) -> Result<Hodge, String> {
    let (m, _) = linear::shape(d0)?;
    if h.len() != m {
        return Err("cochain dimension mismatch".into());
    }
    if !d1.is_empty() && !linear::is_zero(&linear::matmul(d1, d0)?) {
        return Err("D1 D0 is nonzero".into());
    }
    let dt = linear::transpose(d0);
    let phi = linear::solve_exact(&linear::matmul(&dt, d0)?, &linear::matvec(&dt, h)?)?
        .ok_or("inconsistent normal equations")?;
    let exact = linear::matvec(d0, &phi)?;
    let coexact = if d1.is_empty() {
        vec![q(0); m]
    } else {
        let d1t = linear::transpose(d1);
        let psi = linear::solve_exact(&linear::matmul(d1, &d1t)?, &linear::matvec(d1, h)?)?
            .ok_or("inconsistent coexact normal equations")?;
        linear::matvec(&d1t, &psi)?
    };
    let harmonic = h
        .iter()
        .zip(&exact)
        .zip(&coexact)
        .map(|((v, e), c)| v - e - c)
        .collect();
    Ok(Hodge {
        exact,
        coexact,
        harmonic,
    })
}

/// Return (measurement energy, Gram energy) on a supplied finite vector.
pub fn gram_energies(measurement: &Matrix, v: &[Q]) -> Result<(Q, Q), String> {
    let qv = linear::matvec(measurement, v)?;
    let gram = linear::matmul(&linear::transpose(measurement), measurement)?;
    Ok((dot(&qv, &qv)?, dot(v, &linear::matvec(&gram, v)?)?))
}
