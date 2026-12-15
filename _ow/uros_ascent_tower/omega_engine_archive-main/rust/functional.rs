// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l030__functional.rs bytes=3623 sha256=538db18e4a44e1ccd234ba8896680e627b963114e01e3645c65d0b656865e69c
//! --- yaml
//! title: functional
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Functional Analysis
//! substrate: Rust
//! ---
//! # L030 — Functional Analysis
//!
//! Analysis on infinite-dimensional spaces: Banach/Hilbert spaces,
//! linear operators, spectral theory. The mathematical foundation of QM.
//! Connects the finite-dimensional SBE (l097) to its infinite-dim limit.
//!
//! Tower bridges:
//!   down → l010 (norms), l013 (finite-dim linear algebra)
//!   up   → l097 (SBE = linear operators on Hilbert space)

/// A bounded linear functional f: V → ℝ with ‖f‖ = sup{|f(v)| : ‖v‖≤1}.
pub trait BoundedFunctional {
    fn apply(&self, v: &[f64]) -> f64;
    fn norm_bound(&self) -> f64; // upper bound on ‖f‖
}

/// Riesz representation: every bounded linear functional on Hilbert space is
/// inner product with a unique vector. f(x) = ⟨u, x⟩.
#[derive(Debug, Clone)]
pub struct RieszFunctional(pub Vec<f64>);

impl BoundedFunctional for RieszFunctional {
    fn apply(&self, v: &[f64]) -> f64 {
        self.0.iter().zip(v).map(|(a, b)| a * b).sum()
    }
    fn norm_bound(&self) -> f64 {
        self.0.iter().map(|x| x * x).sum::<f64>().sqrt()
    }
}

/// Operator norm ‖A‖ = sup_{‖x‖=1} ‖Ax‖. Via power iteration.
pub fn operator_norm(a: &Vec<Vec<f64>>, tol: f64, max_iter: u32) -> f64 {
    let n = a.len();
    let mut v = vec![1.0 / f64::sqrt(n as f64); n]; // initial unit vector
    for _ in 0..max_iter {
        let av: Vec<f64> = (0..n)
            .map(|i| a[i].iter().zip(&v).map(|(aij, vj)| aij * vj).sum())
            .collect();
        let norm: f64 = av.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm < tol {
            return 0.0;
        }
        let new_v: Vec<f64> = av.iter().map(|x| x / norm).collect();
        let diff: f64 = v.iter().zip(&new_v).map(|(a, b)| (a - b).abs()).sum();
        v = new_v;
        if diff < tol {
            return norm;
        }
    }
    v.iter()
        .zip(a[0].iter())
        .map(|(vi, a0i)| vi * a0i)
        .sum::<f64>()
        .abs()
}

/// Compact operator test (finite rank approximation error).
/// An operator A is compact if every bounded sequence has a convergent image subsequence.
/// Approximate: check if tail singular values decay.
pub fn is_approximately_compact(singular_values: &[f64], threshold: f64) -> bool {
    if singular_values.is_empty() {
        return true;
    }
    let tail_start = (singular_values.len() as f64 * 0.8) as usize;
    singular_values[tail_start..].iter().all(|&s| s < threshold)
}

/// Sobolev norm ‖u‖_{H¹}: combines L² norm and derivative L² norm.
/// ‖u‖²_{H¹} = ‖u‖²_{L²} + ‖∇u‖²_{L²}.
pub fn sobolev_h1_norm_sq(u: &[f64], du: &[f64]) -> f64 {
    let l2: f64 = u.iter().map(|x| x * x).sum();
    let dl2: f64 = du.iter().map(|x| x * x).sum();
    l2 + dl2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_riesz_cauchy_schwarz() {
        // |⟨u,v⟩| ≤ ‖u‖‖v‖
        let f = RieszFunctional(vec![1.0, 0.0, 0.0]);
        let v = vec![0.5, 0.866, 0.0]; // near-unit vector
        let inner = f.apply(&v).abs();
        let bound = f.norm_bound() * v.iter().map(|x| x * x).sum::<f64>().sqrt();
        assert!(inner <= bound + 1e-10);
    }

    #[test]
    fn test_identity_operator_norm() {
        let id = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let norm = operator_norm(&id, 1e-10, 100);
        assert!((norm - 1.0).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l030__functional.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__functional.rs bytes=2366 sha256=0d20d5c89cd89586aad0ec9f19ff905aa304e96818f0f23dcded5f198505bedd

pub trait BoundedFunctional {
    fn apply(&self, v: &[f64]) -> f64;
    fn norm_bound(&self) -> f64; // upper bound on ‖f‖
}

#[derive(Debug, Clone)]
pub struct RieszFunctional(pub Vec<f64>);

impl BoundedFunctional for RieszFunctional {
    fn apply(&self, v: &[f64]) -> f64 {
        self.0.iter().zip(v).map(|(a, b)| a * b).sum()
    }
    fn norm_bound(&self) -> f64 {
        self.0.iter().map(|x| x * x).sum::<f64>().sqrt()
    }
}

pub fn operator_norm(a: &Vec<Vec<f64>>, tol: f64, max_iter: u32) -> f64 {
    let n = a.len();
    let mut v = vec![1.0 / f64::sqrt(n as f64); n]; // initial unit vector
    for _ in 0..max_iter {
        let av: Vec<f64> = (0..n)
            .map(|i| a[i].iter().zip(&v).map(|(aij, vj)| aij * vj).sum())
            .collect();
        let norm: f64 = av.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm < tol {
            return 0.0;
        }
        let new_v: Vec<f64> = av.iter().map(|x| x / norm).collect();
        let diff: f64 = v.iter().zip(&new_v).map(|(a, b)| (a - b).abs()).sum();
        v = new_v;
        if diff < tol {
            return norm;
        }
    }
    v.iter()
        .zip(a[0].iter())
        .map(|(vi, a0i)| vi * a0i)
        .sum::<f64>()
        .abs()
}

pub fn is_approximately_compact(singular_values: &[f64], threshold: f64) -> bool {
    if singular_values.is_empty() {
        return true;
    }
    let tail_start = (singular_values.len() as f64 * 0.8) as usize;
    singular_values[tail_start..].iter().all(|&s| s < threshold)
}

pub fn sobolev_h1_norm_sq(u: &[f64], du: &[f64]) -> f64 {
    let l2: f64 = u.iter().map(|x| x * x).sum();
    let dl2: f64 = du.iter().map(|x| x * x).sum();
    l2 + dl2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_riesz_cauchy_schwarz() {
        let f = RieszFunctional(vec![1.0, 0.0, 0.0]);
        let v = vec![0.5, 0.866, 0.0]; // near-unit vector
        let inner = f.apply(&v).abs();
        let bound = f.norm_bound() * v.iter().map(|x| x * x).sum::<f64>().sqrt();
        assert!(inner <= bound + 1e-10);
    }

    #[test]
    fn test_identity_operator_norm() {
        let id = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let norm = operator_norm(&id, 1e-10, 100);
        assert!((norm - 1.0).abs() < 0.01);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__functional.rs
