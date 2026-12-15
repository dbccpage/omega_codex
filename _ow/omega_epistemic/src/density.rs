//! Validated density operators with the historical authority fence.
//!
//! Recovered discipline (from `omega_engines/src/quantum/`):
//! * Constructors REJECT non-Hermitian, non-PSD and wrong-trace inputs.
//! * `Evidence::Zero` never silently becomes a uniform state; a uniform
//!   state requires an explicit `Prior::Uniform` marker and is recorded as
//!   assumed, not observed.
//! * Entropy, purity, fidelity, trace distance are `Diagnostic` values.
//!   They never participate in acceptance decisions.

use crate::authority::Diagnostic;
use crate::linalg::{db_sqrt_psd, hermitian_eigenvalues, rank1_projector, trace_norm, Mat};
use crate::numeric::{Cx, PSD_TOL};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Check {
    /// Hermitian and trace checked bitwise; PSD checked with tiny tolerance
    /// against eigensolver noise. Meaningful for dyadic fixtures, where all
    /// arithmetic is exact and `Ok` implies exact validity.
    ExactDyadic,
    /// All checks with a numerical tolerance (diagnostic constructions).
    Numerical(f64),
}

#[derive(Clone, Debug, PartialEq)]
pub enum DensityError {
    NotSquare,
    NotHermitian,
    WrongTrace { trace: f64 },
    NotPositiveSemiDefinite { min_eig: f64 },
    NonFinite,
    Empty,
}

impl std::fmt::Display for DensityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DensityError::NotSquare => write!(f, "density matrix must be square"),
            DensityError::NotHermitian => write!(f, "density matrix must be Hermitian"),
            DensityError::WrongTrace { trace } => {
                write!(f, "density matrix must have trace 1, got {}", trace)
            }
            DensityError::NotPositiveSemiDefinite { min_eig } => {
                write!(f, "density matrix must be PSD, min eigenvalue {}", min_eig)
            }
            DensityError::NonFinite => write!(f, "density matrix has non-finite entries"),
            DensityError::Empty => write!(f, "empty density matrix"),
        }
    }
}

impl std::error::Error for DensityError {}

/// Marker distinguishing *assumed* uniform priors from observed evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prior {
    /// The maximally mixed state, explicitly assumed. A uniform prior is an
    /// admission, not an observation.
    Uniform,
}

/// A validated density operator.
#[derive(Clone, Debug)]
pub struct Density {
    mat: Mat,
    mode: Check,
}

impl Density {
    /// Validate and construct. Rejects invalid states.
    pub fn try_from_mat(mat: Mat, mode: Check) -> Result<Density, DensityError> {
        if mat.rows == 0 || mat.rows != mat.cols {
            return Err(DensityError::NotSquare);
        }
        if !mat.data.iter().all(|v| v.is_finite()) {
            return Err(DensityError::NonFinite);
        }
        let hermitian_ok = match mode {
            Check::ExactDyadic => mat.is_hermitian_exact(),
            Check::Numerical(tol) => mat.is_hermitian_tol(tol),
        };
        if !hermitian_ok {
            return Err(DensityError::NotHermitian);
        }
        let tr = mat.trace().re;
        let trace_ok = match mode {
            Check::ExactDyadic => tr == 1.0,
            Check::Numerical(tol) => (tr - 1.0).abs() <= tol,
        };
        if !trace_ok {
            return Err(DensityError::WrongTrace { trace: tr });
        }
        let eigs = hermitian_eigenvalues(&mat);
        let min_eig = eigs.first().copied().unwrap_or(0.0);
        let psd_tol = match mode {
            Check::ExactDyadic => PSD_TOL,
            Check::Numerical(tol) => tol.max(PSD_TOL),
        };
        if min_eig < -psd_tol {
            return Err(DensityError::NotPositiveSemiDefinite { min_eig });
        }
        Ok(Density { mat, mode })
    }

    /// Pure state from a (not necessarily normalized) vector. Normalization
    /// is exact when the vector has dyadic norm 1 or norm 0 handling is exact.
    pub fn pure(psi: &[Cx], mode: Check) -> Result<Density, DensityError> {
        let norm: f64 = psi.iter().map(|v| v.norm_sq()).sum();
        if norm == 0.0 || !norm.is_finite() {
            return Err(DensityError::Empty);
        }
        let normalized: Vec<Cx> = psi.iter().map(|v| v.scale(1.0 / norm.sqrt())).collect();
        let mat = rank1_projector(&normalized);
        Density::try_from_mat(mat, mode)
    }

    /// Classical mixture: diagonal density over the basis states.
    pub fn classical(probs: &[f64], mode: Check) -> Result<Density, DensityError> {
        let sum: f64 = probs.iter().sum();
        let trace_ok = match mode {
            Check::ExactDyadic => sum == 1.0,
            Check::Numerical(tol) => (sum - 1.0).abs() <= tol,
        };
        if !trace_ok {
            return Err(DensityError::WrongTrace { trace: sum });
        }
        if probs.iter().any(|&p| p < 0.0) {
            return Err(DensityError::NotPositiveSemiDefinite { min_eig: -1.0 });
        }
        Density::try_from_mat(Mat::diag(probs), mode)
    }

    /// Mixture `sum_i p_i |psi_i><psi_i|` (weights sum to 1).
    pub fn mixture(states: &[&[Cx]], weights: &[f64], mode: Check) -> Result<Density, DensityError> {
        if states.len() != weights.len() || states.is_empty() {
            return Err(DensityError::Empty);
        }
        let n = states[0].len();
        let mut acc = Mat::zeros(n, n);
        for (st, &w) in states.iter().zip(weights) {
            let norm: f64 = st.iter().map(|v| v.norm_sq()).sum();
            if norm == 0.0 {
                return Err(DensityError::Empty);
            }
            let proj = rank1_projector(st);
            acc = acc.add(&proj.scale(w / norm));
        }
        Density::try_from_mat(acc, mode)
    }

    /// The maximally mixed state. Requires the explicit `Prior::Uniform`
    /// marker: an assumed prior is not observed evidence.
    pub fn uniform(dim: usize, _prior: Prior, mode: Check) -> Result<Density, DensityError> {
        if dim == 0 {
            return Err(DensityError::Empty);
        }
        Density::try_from_mat(Mat::identity(dim).scale(1.0 / dim as f64), mode)
    }

    /// The explicit zero-evidence refusal boundary: no density is fabricated
    /// from zero evidence. Mirrors the historical refusal discipline.
    pub fn from_zero_evidence() -> Result<Density, DensityError> {
        Err(DensityError::Empty)
    }

    pub fn mat(&self) -> &Mat {
        &self.mat
    }

    pub fn dim(&self) -> usize {
        self.mat.rows
    }

    pub fn mode(&self) -> Check {
        self.mode
    }

    /// Sorted eigenvalues (diagnostic).
    pub fn spectrum(&self) -> Vec<f64> {
        hermitian_eigenvalues(&self.mat)
    }

    /// Von Neumann entropy in bits (diagnostic only).
    pub fn entropy_bits(&self) -> Diagnostic {
        let e = self.spectrum();
        let h: f64 = e
            .iter()
            .filter(|&&v| v > 0.0)
            .map(|&v| -v * v.log2())
            .sum();
        Diagnostic::new(h.max(0.0), "von Neumann entropy (bits), diagnostic only")
    }

    /// Purity Tr(rho^2) (diagnostic only).
    pub fn purity(&self) -> Diagnostic {
        let p = self.mat.matmul(&self.mat).trace().re;
        Diagnostic::new(p, "purity Tr(rho^2), diagnostic only")
    }
}

/// Trace distance 1/2 ||rho - sigma||_1 (diagnostic only).
pub fn trace_distance(a: &Density, b: &Density) -> Diagnostic {
    assert_eq!(a.dim(), b.dim());
    let d = trace_norm(&a.mat().sub(b.mat())) * 0.5;
    Diagnostic::new(d, "trace distance, diagnostic only")
}

/// Uhlmann fidelity F(rho, sigma) = (Tr sqrt(sqrt(rho) sigma sqrt(rho)))^2
/// via Denman-Beavers square roots (diagnostic only; tolerance ~1e-7).
pub fn uhlmann_fidelity(a: &Density, b: &Density) -> Diagnostic {
    assert_eq!(a.dim(), b.dim());
    let sa = db_sqrt_psd(a.mat());
    let mid = sa.matmul(b.mat()).matmul(&sa);
    // mid is Hermitian PSD; Tr sqrt(mid) via eigenvalues
    let eigs = hermitian_eigenvalues(&mid);
    let sum: f64 = eigs.iter().map(|v| v.max(0.0).sqrt()).sum();
    Diagnostic::new(sum * sum, "Uhlmann fidelity (numerical), diagnostic only")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_non_hermitian() {
        let mut m = Mat::identity(2);
        m.set(0, 1, Cx::real(0.5));
        assert!(matches!(
            Density::try_from_mat(m, Check::Numerical(1e-9)),
            Err(DensityError::NotHermitian)
        ));
    }

    #[test]
    fn rejects_wrong_trace() {
        let m = Mat::diag(&[0.5, 0.25]);
        assert!(matches!(
            Density::try_from_mat(m, Check::ExactDyadic),
            Err(DensityError::WrongTrace { .. })
        ));
    }

    #[test]
    fn rejects_negative_probability() {
        let m = Mat::diag(&[1.5, -0.5]);
        assert!(matches!(
            Density::try_from_mat(m, Check::Numerical(1e-9)),
            Err(DensityError::NotPositiveSemiDefinite { .. })
        ));
    }

    #[test]
    fn zero_evidence_is_refused() {
        assert!(Density::from_zero_evidence().is_err());
    }

    #[test]
    fn uniform_requires_prior_marker_and_is_valid() {
        let d = Density::uniform(2, Prior::Uniform, Check::ExactDyadic).unwrap();
        assert_eq!(d.dim(), 2);
        let p = d.purity();
        assert!((p.value() - 0.5).abs() < 1e-12);
        let h = d.entropy_bits();
        assert!((h.value() - 1.0).abs() < 1e-9);
    }

    #[test]
    fn classical_dyadic_is_exact() {
        let d = Density::classical(&[0.25, 0.75], Check::ExactDyadic);
        // 0.75 is dyadic (3/4), so this must pass exactly.
        assert!(d.is_ok());
    }

    #[test]
    fn trace_distance_and_fidelity_sanity() {
        let a = Density::classical(&[1.0, 0.0], Check::ExactDyadic).unwrap();
        let b = Density::classical(&[0.0, 1.0], Check::ExactDyadic).unwrap();
        let td = trace_distance(&a, &b);
        assert!((td.value() - 1.0).abs() < 1e-12);
        let f = uhlmann_fidelity(&a, &b);
        assert!(f.value() < 1e-6);
        let f_self = uhlmann_fidelity(&a, &a);
        assert!((f_self.value() - 1.0).abs() < 1e-6);
    }

    #[test]
    fn fidelity_pure_states_matches_squared_overlap() {
        // |0> and |+> : |<0|+>|^2 = 1/2
        let a = Density::pure(&[Cx::ONE, Cx::ZERO], Check::ExactDyadic).unwrap();
        let psi_plus = [Cx::real(0.5f64.sqrt()), Cx::real(0.5f64.sqrt())];
        let b = Density::pure(&psi_plus, Check::Numerical(1e-9)).unwrap();
        let f = uhlmann_fidelity(&a, &b);
        assert!((f.value() - 0.5).abs() < 1e-6);
    }
}
