//! Cooperative decay matrix and subradiant spectrum for a one-dimensional
//! atomic array.
//!
//! Correction record (2026-12-27): an earlier version of this file counted
//! eigenvector sign flips above an `N/4` threshold and reported the count as
//! "cohomological holes" identifying topology. That count is not a property
//! of the matrix: inside a degenerate eigenspace it depends on the
//! eigenbasis the solver happens to return (for `Gamma = I_2` the standard
//! basis gives 0 and a Hadamard basis gives 1), and at fixed threshold it
//! changes with the spacing `d` (for `N = 8`, `theta = 0.5` it gives 3 at
//! `d = 1/4` and 0 at `d = 1/2`). The flip counter has been removed. What
//! remains is basis-independent by construction: the eigenvalue multiset of
//! the real symmetric matrix `Gamma`, the dimension of the subradiant
//! spectral subspace (eigenvalues below threshold, counted with
//! multiplicity), and its spectral projector. This file computes no
//! cohomology and identifies no topology.

/// --- yaml
/// title: victoria_conundrum
/// file_name: victoria_conundrum.rs
/// status: Corrected 2026-12-27 (audit repair; see paper_change_log.md)
/// invariance_level: none claimed. An earlier header said "Tier 1"; no tier
///   certification exists for this file. The spectral report below is a
///   basis-independent property of a real symmetric matrix, nothing more.
/// logic_system: Real symmetric spectral analysis over the reals; every
///   computation in this file is f64. An earlier header claimed "Complex
///   Probability Amplitudes (ℂ)"; there is no complex arithmetic here, and
///   the unused `Complex` (and `serde`) imports have been removed.
/// substrate: Rust
/// ---

use nalgebra::DMatrix;
use std::f64::consts::PI;
use std::fmt;

/// Validation failures for the engine and the spectral report.
///
/// Every public constructor and report function returns `Result` so that
/// empty, non-finite, negative-spacing, or dimension-inconsistent inputs
/// are rejected instead of silently producing a matrix or a count.
#[derive(Debug, Clone, PartialEq)]
pub enum VictoriaError {
    /// `num_atoms == 0`: an array with no atoms has no decay matrix.
    EmptyAtomSet,
    /// Spacing was negative, NaN, or infinite.
    InvalidSpacing(f64),
    /// The matrix handed to the spectral report has zero rows/columns.
    EmptyMatrix,
    /// The matrix handed to the spectral report is not square.
    NonSquareMatrix { rows: usize, cols: usize },
    /// A matrix entry was NaN or infinite.
    NonFiniteEntry { row: usize, col: usize, value: f64 },
    /// The subradiance threshold was NaN or infinite.
    NonFiniteThreshold(f64),
    /// The matrix dimensions do not match the engine's `num_atoms`.
    DimensionMismatch { expected: usize, actual_rows: usize, actual_cols: usize },
}

impl fmt::Display for VictoriaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VictoriaError::EmptyAtomSet => {
                write!(f, "num_atoms must be at least 1")
            }
            VictoriaError::InvalidSpacing(d) => {
                write!(f, "spacing must be finite and >= 0, got {d}")
            }
            VictoriaError::EmptyMatrix => write!(f, "matrix must be non-empty"),
            VictoriaError::NonSquareMatrix { rows, cols } => {
                write!(f, "matrix must be square, got {rows}x{cols}")
            }
            VictoriaError::NonFiniteEntry { row, col, value } => {
                write!(f, "matrix entry ({row},{col}) is not finite: {value}")
            }
            VictoriaError::NonFiniteThreshold(t) => {
                write!(f, "subradiance threshold must be finite, got {t}")
            }
            VictoriaError::DimensionMismatch { expected, actual_rows, actual_cols } => {
                write!(
                    f,
                    "matrix is {actual_rows}x{actual_cols}, engine expects {expected}x{expected}"
                )
            }
        }
    }
}

impl std::error::Error for VictoriaError {}

/// `sinc(x) = sin(x) / x` with the removable singularity at `0` filled by
/// its limit value `1`. The diagonal of the decay matrix is therefore
/// *computed* as `sinc(0) = 1`, not assigned, and the zero-spacing limit
/// below is the all-ones matrix rather than a matrix of NaNs.
fn sinc(x: f64) -> f64 {
    if x == 0.0 {
        1.0
    } else {
        x.sin() / x
    }
}

/// Basis-independent summary of the subradiant part of a spectrum.
///
/// Everything in this report is a function of the eigenvalue multiset and
/// of spectral subspaces, never of individual eigenvectors, so it does not
/// depend on the eigenbasis returned by any solver.
#[derive(Debug, Clone)]
pub struct SpectralReport {
    /// The threshold the report was computed against.
    pub threshold: f64,
    /// All eigenvalues, ascending.
    pub eigenvalues: Vec<f64>,
    /// Eigenvalues strictly below `threshold`, ascending, with multiplicity.
    pub subradiant_eigenvalues: Vec<f64>,
    /// Dimension of the subradiant spectral subspace: the number of
    /// eigenvalues strictly below `threshold`, counted with multiplicity.
    pub subradiant_dimension: usize,
    /// Orthogonal projector onto the subradiant spectral subspace,
    /// `sum_j v_j v_j^T` over the subradiant eigenvectors. The projector is
    /// basis-independent even though the individual `v_j` are not.
    pub projector: DMatrix<f64>,
}

/// Compute the subradiant spectral report of a real symmetric matrix.
///
/// Dimensions and finiteness are read from the matrix itself; no external
/// atom count is consulted. Only the symmetric part of `gamma` is
/// meaningful here — `gamma` is expected to be symmetric (the decay matrix
/// built by [`VictoriaEngine`] is), and the eigensolver uses its lower
/// triangle.
pub fn subradiant_subspace(
    gamma: &DMatrix<f64>,
    subradiance_threshold: f64,
) -> Result<SpectralReport, VictoriaError> {
    let (rows, cols) = gamma.shape();
    if rows == 0 || cols == 0 {
        return Err(VictoriaError::EmptyMatrix);
    }
    if rows != cols {
        return Err(VictoriaError::NonSquareMatrix { rows, cols });
    }
    if !subradiance_threshold.is_finite() {
        return Err(VictoriaError::NonFiniteThreshold(subradiance_threshold));
    }
    for i in 0..rows {
        for j in 0..cols {
            let value = gamma[(i, j)];
            if !value.is_finite() {
                return Err(VictoriaError::NonFiniteEntry { row: i, col: j, value });
            }
        }
    }

    let eig = gamma.clone().symmetric_eigen();
    let mut pairs: Vec<(f64, usize)> =
        eig.eigenvalues.iter().enumerate().map(|(j, &v)| (v, j)).collect();
    pairs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal));

    let eigenvalues: Vec<f64> = pairs.iter().map(|&(v, _)| v).collect();
    let subradiant_eigenvalues: Vec<f64> =
        eigenvalues.iter().copied().filter(|&v| v < subradiance_threshold).collect();

    let mut projector = DMatrix::zeros(rows, rows);
    for &(value, j) in &pairs {
        if value < subradiance_threshold {
            let v = eig.eigenvectors.column(j);
            projector += &v * v.transpose();
        }
    }

    Ok(SpectralReport {
        threshold: subradiance_threshold,
        subradiant_dimension: subradiant_eigenvalues.len(),
        eigenvalues,
        subradiant_eigenvalues,
        projector,
    })
}

/// Builds the cooperative decay matrix `Gamma` for `num_atoms` atoms at
/// spacing `spacing = d / lambda`, and reports its subradiant spectrum.
#[derive(Debug, Clone)]
pub struct VictoriaEngine {
    pub num_atoms: usize,
    pub spacing: f64, // d / lambda
}

impl VictoriaEngine {
    /// Validated constructor: rejects zero atoms and negative or
    /// non-finite spacing.
    pub fn new(num_atoms: usize, spacing: f64) -> Result<Self, VictoriaError> {
        if num_atoms == 0 {
            return Err(VictoriaError::EmptyAtomSet);
        }
        if !spacing.is_finite() || spacing < 0.0 {
            return Err(VictoriaError::InvalidSpacing(spacing));
        }
        Ok(Self { num_atoms, spacing })
    }

    /// Cooperative decay matrix `Gamma_ij = sin(k r_ij) / (k r_ij)` with
    /// `k = 2 pi` and `r_ij = d |i - j|`, i.e. `Gamma_ij = sinc(k d |i-j|)`.
    /// The diagonal is the limit `sinc(0) = 1` produced by [`sinc`], and at
    /// `d = 0` every entry is that same limit, giving the all-ones matrix.
    pub fn build_cooperative_decay_matrix(&self) -> DMatrix<f64> {
        let k = 2.0 * PI;
        let d = self.spacing;
        let mut gamma = DMatrix::zeros(self.num_atoms, self.num_atoms);

        for i in 0..self.num_atoms {
            for j in 0..self.num_atoms {
                let rx = k * d * ((i as f64) - (j as f64)).abs();
                gamma[(i, j)] = sinc(rx);
            }
        }
        gamma
    }

    /// Subradiant spectral report for a decay matrix built by this engine.
    /// The matrix dimensions are checked against `num_atoms`; a foreign
    /// matrix of the wrong size is rejected rather than indexed past.
    pub fn subradiant_report(
        &self,
        gamma: &DMatrix<f64>,
        subradiance_threshold: f64,
    ) -> Result<SpectralReport, VictoriaError> {
        let (rows, cols) = gamma.shape();
        if rows != self.num_atoms || cols != self.num_atoms {
            return Err(VictoriaError::DimensionMismatch {
                expected: self.num_atoms,
                actual_rows: rows,
                actual_cols: cols,
            });
        }
        subradiant_subspace(gamma, subradiance_threshold)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Test-only replica of the removed `find_cohomological_holes` counting
    /// rule, kept so the audit charges against it stay checkable: for each
    /// eigenvector with eigenvalue below threshold, count sign flips along
    /// the vector (Rust `f64::signum`, so `signum(0.0) = 1.0`), and call it
    /// a "hole" when the flips reach `n / 4`. This function is *not* part of
    /// the public API and its output is not a property of the matrix — the
    /// two `legacy_*` tests below demonstrate exactly that.
    fn legacy_hole_count(
        evals: &[f64],
        evecs: &DMatrix<f64>,
        n: usize,
        threshold: f64,
    ) -> usize {
        let mut holes = 0;
        for j in 0..n {
            if evals[j] < threshold {
                let vec = evecs.column(j);
                let mut phase_flips = 0;
                for i in 0..(n - 1) {
                    if vec[i].signum() != vec[i + 1].signum() {
                        phase_flips += 1;
                    }
                }
                if phase_flips as f64 >= (n as f64) / 4.0 {
                    holes += 1;
                }
            }
        }
        holes
    }

    fn legacy_count_for(engine: &VictoriaEngine, threshold: f64) -> usize {
        let gamma = engine.build_cooperative_decay_matrix();
        let eig = gamma.symmetric_eigen();
        let evals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
        legacy_hole_count(&evals, &eig.eigenvectors, engine.num_atoms, threshold)
    }

    // Charge (a): the removed count is basis-dependent. Gamma = I_2 has the
    // doubly degenerate eigenvalue 1, so every orthonormal basis is an
    // eigenbasis. FLOAT test: all quantities are f64; the values here are
    // exactly representable, but the claim is about floating-point code.
    #[test]
    fn legacy_count_is_basis_dependent_float() {
        let evals = [1.0, 1.0];
        let standard = DMatrix::identity(2, 2);
        let s = std::f64::consts::FRAC_1_SQRT_2;
        let hadamard = DMatrix::from_row_slice(2, 2, &[s, s, s, -s]);
        let from_standard = legacy_hole_count(&evals, &standard, 2, 1.1);
        let from_hadamard = legacy_hole_count(&evals, &hadamard, 2, 1.1);
        assert_eq!(from_standard, 0);
        assert_eq!(from_hadamard, 1);
        assert_ne!(from_standard, from_hadamard);
    }

    // Charge (b): the removed count is not topological — at fixed N and
    // threshold it changes with the spacing d. FLOAT test (f64 eigensolver
    // output). Verified numerically: N = 8, theta = 0.5 gives 3 at
    // d = 1/4 and 0 at d = 1/2 (at d = 1/2, Gamma is the identity up to
    // rounding, so no eigenvalue falls below 0.5 at all).
    #[test]
    fn legacy_count_changes_with_spacing_float() {
        let quarter = VictoriaEngine::new(8, 0.25).unwrap();
        let half = VictoriaEngine::new(8, 0.5).unwrap();
        let at_quarter = legacy_count_for(&quarter, 0.5);
        let at_half = legacy_count_for(&half, 0.5);
        assert_eq!(at_half, 0);
        assert_eq!(at_quarter, 3);
        assert_ne!(at_quarter, at_half);
    }

    // Charge (c): d = 0 is the all-ones limit, not NaN. The entries are
    // exactly 1.0 by construction (sinc(0) branch); labelled FLOAT because
    // the matrix is f64.
    #[test]
    fn zero_spacing_is_all_ones_float() {
        let engine = VictoriaEngine::new(5, 0.0).unwrap();
        let gamma = engine.build_cooperative_decay_matrix();
        for i in 0..5 {
            for j in 0..5 {
                assert_eq!(gamma[(i, j)], 1.0, "entry ({i},{j})");
                assert!(gamma[(i, j)].is_finite());
            }
        }
    }

    // FLOAT test: at d = 1/2 the off-diagonal entries are sin(pi * m) /
    // (pi * m) for nonzero integers m. f64 sin(pi) ~= 1.22e-16, not 0, so
    // Gamma is the identity only up to rounding — this is a tolerance
    // check, not an exact identity.
    #[test]
    fn half_spacing_is_identity_up_to_rounding_float() {
        let engine = VictoriaEngine::new(4, 0.5).unwrap();
        let gamma = engine.build_cooperative_decay_matrix();
        for i in 0..4 {
            for j in 0..4 {
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!(
                    (gamma[(i, j)] - expected).abs() < 1e-12,
                    "entry ({i},{j}) = {}",
                    gamma[(i, j)]
                );
            }
        }
    }

    // Charge (d): validation. The constructor and the report reject empty,
    // negative, non-finite, non-square, and dimension-inconsistent input.
    #[test]
    fn validation_rejects_bad_inputs() {
        assert_eq!(VictoriaEngine::new(0, 0.5).unwrap_err(), VictoriaError::EmptyAtomSet);
        assert!(matches!(
            VictoriaEngine::new(3, -0.1).unwrap_err(),
            VictoriaError::InvalidSpacing(_)
        ));
        assert!(matches!(
            VictoriaEngine::new(3, f64::NAN).unwrap_err(),
            VictoriaError::InvalidSpacing(_)
        ));
        assert!(matches!(
            VictoriaEngine::new(3, f64::INFINITY).unwrap_err(),
            VictoriaError::InvalidSpacing(_)
        ));

        let empty: DMatrix<f64> = DMatrix::zeros(0, 0);
        assert_eq!(subradiant_subspace(&empty, 0.5).unwrap_err(), VictoriaError::EmptyMatrix);

        let rectangular = DMatrix::zeros(2, 3);
        assert!(matches!(
            subradiant_subspace(&rectangular, 0.5).unwrap_err(),
            VictoriaError::NonSquareMatrix { rows: 2, cols: 3 }
        ));

        let mut with_nan = DMatrix::identity(3, 3);
        with_nan[(1, 2)] = f64::NAN;
        assert!(matches!(
            subradiant_subspace(&with_nan, 0.5).unwrap_err(),
            VictoriaError::NonFiniteEntry { row: 1, col: 2, .. }
        ));

        let finite = DMatrix::identity(3, 3);
        assert!(matches!(
            subradiant_subspace(&finite, f64::NAN).unwrap_err(),
            VictoriaError::NonFiniteThreshold(_)
        ));

        let engine = VictoriaEngine::new(4, 0.25).unwrap();
        let foreign = DMatrix::identity(3, 3);
        assert!(matches!(
            engine.subradiant_report(&foreign, 0.5).unwrap_err(),
            VictoriaError::DimensionMismatch { expected: 4, .. }
        ));
    }

    // The replacement report is basis-independent: conjugating Gamma by an
    // orthogonal matrix preserves the eigenvalue multiset, the subradiant
    // dimension, and conjugates the projector. FLOAT test with rounding
    // tolerances.
    #[test]
    fn spectral_report_is_basis_independent_float() {
        let engine = VictoriaEngine::new(6, 0.25).unwrap();
        let gamma = engine.build_cooperative_decay_matrix();
        let report = subradiant_subspace(&gamma, 0.5).unwrap();

        // Rotation by 0.7 rad in the (0,1) plane, identity elsewhere.
        let (c, s) = (0.7f64.cos(), 0.7f64.sin());
        let mut q = DMatrix::identity(6, 6);
        q[(0, 0)] = c;
        q[(0, 1)] = -s;
        q[(1, 0)] = s;
        q[(1, 1)] = c;
        let rotated = q.transpose() * &gamma * &q;
        let rotated_report = subradiant_subspace(&rotated, 0.5).unwrap();

        assert_eq!(report.subradiant_dimension, rotated_report.subradiant_dimension);
        for (a, b) in report.eigenvalues.iter().zip(&rotated_report.eigenvalues) {
            assert!((a - b).abs() < 1e-9, "eigenvalues {a} vs {b}");
        }
        let expected_projector = q.transpose() * &report.projector * &q;
        let diff = &rotated_report.projector - &expected_projector;
        assert!(diff.iter().all(|x| x.abs() < 1e-8), "projector conjugation");
    }

    // Spectral report sanity on the all-ones matrix (d = 0, N = 4):
    // eigenvalues are {0, 0, 0, 4}, so at threshold 0.5 the subradiant
    // dimension is 3, the projector has trace 3 and is idempotent.
    // FLOAT test with rounding tolerances.
    #[test]
    fn spectral_report_all_ones_float() {
        let engine = VictoriaEngine::new(4, 0.0).unwrap();
        let gamma = engine.build_cooperative_decay_matrix();
        let report = engine.subradiant_report(&gamma, 0.5).unwrap();
        assert_eq!(report.subradiant_dimension, 3);
        assert_eq!(report.eigenvalues.len(), 4);
        assert!((report.eigenvalues[3] - 4.0).abs() < 1e-9);
        for &v in &report.subradiant_eigenvalues {
            assert!(v.abs() < 1e-9);
        }
        let trace: f64 = (0..4).map(|i| report.projector[(i, i)]).sum();
        assert!((trace - 3.0).abs() < 1e-9, "projector trace {trace}");
        let squared = &report.projector * &report.projector;
        let diff = &squared - &report.projector;
        assert!(diff.iter().all(|x| x.abs() < 1e-8), "projector idempotence");
    }

    // Subradiant dimension is non-decreasing in the threshold.
    #[test]
    fn subradiant_dimension_monotone_in_threshold() {
        let engine = VictoriaEngine::new(8, 0.25).unwrap();
        let gamma = engine.build_cooperative_decay_matrix();
        let d1 = subradiant_subspace(&gamma, 0.1).unwrap().subradiant_dimension;
        let d2 = subradiant_subspace(&gamma, 0.5).unwrap().subradiant_dimension;
        let d3 = subradiant_subspace(&gamma, 1.5).unwrap().subradiant_dimension;
        let d_all = subradiant_subspace(&gamma, 100.0).unwrap().subradiant_dimension;
        assert!(d1 <= d2 && d2 <= d3, "dimensions {d1} {d2} {d3}");
        assert_eq!(d_all, 8);
    }
}
