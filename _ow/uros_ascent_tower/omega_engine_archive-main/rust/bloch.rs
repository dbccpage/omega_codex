// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_1__bloch.rs bytes=12147 sha256=2380c6c92d48f1ee949433c5b89782d8c9cb77b5b105af6f91d2ecbc4ab68a00
//! # L013_1 — Bloch Sphere Geometry
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Qubit Geometry
//! substrate: Rust
//!
//! Extracted from L013. Represents the mapping from complex qubit states
//! to the real 3D Bloch vector representation.
//!
//! ## Physics
//!
//! A qubit state |psi> = cos(theta/2)|0> + e^{i*phi}*sin(theta/2)|1> maps to
//! a point n = (sin(theta)cos(phi), sin(theta)sin(phi), cos(theta)) on the Bloch sphere.
//!
//! The density matrix is rho = (I + n . sigma) / 2 where sigma = (sigma_x, sigma_y, sigma_z).
//!
//! Tower bridges:
//!   up   -> l022 (differential geometry of the solid sphere)
//!   down -> l013 (linear algebra primitives)
//!   side -> l013_3 (projector algebra: rho for pure states IS a projector)

use nalgebra::{SMatrix, SVector};
use num_complex::Complex;

// ============================================================================
// Pauli Matrices (2x2)
// ============================================================================

/// The Pauli X matrix: sigma_x = [[0, 1], [1, 0]]
pub fn pauli_x() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(0.0, 0.0),
        Complex::new(1.0, 0.0),
        Complex::new(1.0, 0.0),
        Complex::new(0.0, 0.0),
    )
}

/// The Pauli Y matrix: sigma_y = [[0, -i], [i, 0]]
pub fn pauli_y() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(0.0, 0.0),
        Complex::new(0.0, -1.0),
        Complex::new(0.0, 1.0),
        Complex::new(0.0, 0.0),
    )
}

/// The Pauli Z matrix: sigma_z = [[1, 0], [0, -1]]
pub fn pauli_z() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(1.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(-1.0, 0.0),
    )
}

/// Identity matrix for 2x2 (convenience)
pub fn identity_2x2() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::identity()
}

// ============================================================================
// BlochSphere
// ============================================================================

/// Bloch sphere representation for qubit states.
///
/// A qubit state |psi> = cos(theta/2)|0> + e^{i*phi}*sin(theta/2)|1> maps to
/// a point (rx, ry, rz) on the unit sphere via Pauli expectation values:
///   r_k = Tr(rho * sigma_k)
///
/// For pure states, |r| = 1 (on the sphere surface).
/// For mixed states, |r| < 1 (inside the sphere).
pub struct BlochSphere;

impl BlochSphere {
    /// Convert qubit state |psi> to Bloch vector (rx, ry, rz) via Pauli matrices.
    ///
    /// This computes rho = |psi><psi| and extracts r_k = Tr(rho * sigma_k).
    pub fn state_to_bloch(state: &SVector<Complex<f64>, 2>) -> (f64, f64, f64) {
        let rho: SMatrix<Complex<f64>, 2, 2> = state * state.adjoint();
        let rx = (rho * pauli_x()).trace().re;
        let ry = (rho * pauli_y()).trace().re;
        let rz = (rho * pauli_z()).trace().re;
        (rx, ry, rz)
    }

    /// Construct a qubit state from spherical coordinates (theta, phi).
    ///
    /// Returns |psi> = cos(theta/2)|0> + e^{i*phi}*sin(theta/2)|1>
    ///
    /// theta in [0, pi]: angle from north pole (z-axis)
    /// phi in [0, 2*pi): azimuthal angle in xy-plane
    pub fn angles_to_state(theta: f64, phi: f64) -> SVector<Complex<f64>, 2> {
        let half_theta = theta / 2.0;
        SVector::<Complex<f64>, 2>::new(
            Complex::new(half_theta.cos(), 0.0),
            Complex::new(half_theta.sin() * phi.cos(), half_theta.sin() * phi.sin()),
        )
    }

    /// Construct the density matrix rho = (I + n . sigma) / 2 from a Bloch vector.
    ///
    /// Given n = (nx, ny, nz) with |n| <= 1:
    ///
    /// rho = (1/2) * [[1 + nz,       nx - i*ny],
    ///                [nx + i*ny,    1 - nz   ]]
    ///
    /// For pure states (|n| = 1), this is a projector: rho^2 = rho.
    /// For mixed states (|n| < 1), this is a proper density matrix.
    pub fn bloch_to_density(nx: f64, ny: f64, nz: f64) -> SMatrix<Complex<f64>, 2, 2> {
        let mut rho = SMatrix::<Complex<f64>, 2, 2>::zeros();
        rho[(0, 0)] = Complex::new((1.0 + nz) / 2.0, 0.0);
        rho[(0, 1)] = Complex::new(nx / 2.0, -ny / 2.0);
        rho[(1, 0)] = Complex::new(nx / 2.0, ny / 2.0);
        rho[(1, 1)] = Complex::new((1.0 - nz) / 2.0, 0.0);
        rho
    }

    /// Construct the density matrix from spherical angles (theta, phi).
    ///
    /// This computes rho = (I + n . sigma) / 2 where:
    ///   n = (sin(theta)*cos(phi), sin(theta)*sin(phi), cos(theta))
    ///
    /// Equivalently:
    ///   rho = (1/2) * [[1 + cos(theta),            sin(theta)*e^{-i*phi}],
    ///                  [sin(theta)*e^{i*phi},      1 - cos(theta)       ]]
    pub fn density_from_angles(theta: f64, phi: f64) -> SMatrix<Complex<f64>, 2, 2> {
        let cos_theta = theta.cos();
        let sin_theta = theta.sin();
        let e_neg_iphi = Complex::new(phi.cos(), -phi.sin());
        let e_pos_iphi = Complex::new(phi.cos(), phi.sin());

        let mut rho = SMatrix::<Complex<f64>, 2, 2>::zeros();
        rho[(0, 0)] = Complex::new((1.0 + cos_theta) / 2.0, 0.0);
        rho[(0, 1)] = e_neg_iphi * (sin_theta / 2.0);
        rho[(1, 0)] = e_pos_iphi * (sin_theta / 2.0);
        rho[(1, 1)] = Complex::new((1.0 - cos_theta) / 2.0, 0.0);
        rho
    }

    /// Extract the Bloch vector from a density matrix.
    ///
    /// Given rho, computes (Tr(rho*sigma_x), Tr(rho*sigma_y), Tr(rho*sigma_z)).
    pub fn density_to_bloch(rho: &SMatrix<Complex<f64>, 2, 2>) -> (f64, f64, f64) {
        let rx = (rho * pauli_x()).trace().re;
        let ry = (rho * pauli_y()).trace().re;
        let rz = (rho * pauli_z()).trace().re;
        (rx, ry, rz)
    }

    /// Verify the Bloch <-> density matrix round trip for a qubit.
    pub fn verify_round_trip(state: &SVector<Complex<f64>, 2>) -> bool {
        let (rx, ry, rz) = Self::state_to_bloch(state);
        let rho_rebuilt = Self::bloch_to_density(rx, ry, rz);
        let rho_original: SMatrix<Complex<f64>, 2, 2> = state * state.adjoint();
        (rho_original - rho_rebuilt).norm() < 1e-10
    }

    /// Compute the purity Tr(rho^2) from Bloch vector components.
    ///
    /// For a qubit: Tr(rho^2) = (1 + |n|^2) / 2
    /// Pure state (|n| = 1): purity = 1
    /// Maximally mixed (|n| = 0): purity = 1/2
    pub fn purity_from_bloch(nx: f64, ny: f64, nz: f64) -> f64 {
        let norm_sq = nx * nx + ny * ny + nz * nz;
        (1.0 + norm_sq) / 2.0
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_state_to_bloch_z_up() {
        // |0> state: Bloch vector at north pole (0, 0, 1)
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10, "rx should be 0, got {}", rx);
        assert!(ry.abs() < 1e-10, "ry should be 0, got {}", ry);
        assert!((rz - 1.0).abs() < 1e-10, "rz should be 1, got {}", rz);
    }

    #[test]
    fn test_state_to_bloch_z_down() {
        // |1> state: Bloch vector at south pole (0, 0, -1)
        let state = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz + 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_state_to_bloch_plus_state() {
        // |+> = (|0> + |1>)/sqrt(2): Bloch vector at (1, 0, 0)
        let s = 1.0 / 2.0f64.sqrt();
        let state = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!((rx - 1.0).abs() < 1e-10, "rx should be 1, got {}", rx);
        assert!(ry.abs() < 1e-10, "ry should be 0, got {}", ry);
        assert!(rz.abs() < 1e-10, "rz should be 0, got {}", rz);
    }

    #[test]
    fn test_bloch_to_density_z_up() {
        // |0> has Bloch vector (0, 0, 1) -> rho = [[1, 0], [0, 0]]
        let rho = BlochSphere::bloch_to_density(0.0, 0.0, 1.0);
        assert!((rho[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(rho[(0, 1)].norm() < 1e-10);
        assert!(rho[(1, 0)].norm() < 1e-10);
        assert!(rho[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_bloch_to_density_plus_state() {
        // |+> has Bloch vector (1, 0, 0) -> rho = [[1/2, 1/2], [1/2, 1/2]]
        let rho = BlochSphere::bloch_to_density(1.0, 0.0, 0.0);
        assert!((rho[(0, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(0, 1)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 1)].re - 0.5).abs() < 1e-10);
        // All imaginary parts should be zero for this state
        assert!(rho[(0, 1)].im.abs() < 1e-10);
        assert!(rho[(1, 0)].im.abs() < 1e-10);
    }

    #[test]
    fn test_density_from_angles_north_pole() {
        // theta = 0 is the north pole |0>
        let rho = BlochSphere::density_from_angles(0.0, 0.0);
        assert!((rho[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(rho[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_density_from_angles_equator() {
        // theta = pi/2, phi = 0 is the |+> state
        let rho = BlochSphere::density_from_angles(PI / 2.0, 0.0);
        assert!((rho[(0, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(0, 1)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 1)].re - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_round_trip_bloch_density() {
        // Arbitrary state: reconstruct Bloch vector from density matrix
        let theta = 1.2;
        let phi = 0.7;
        let rho = BlochSphere::density_from_angles(theta, phi);
        let (rx, ry, rz) = BlochSphere::density_to_bloch(&rho);

        let expected_nx = theta.sin() * phi.cos();
        let expected_ny = theta.sin() * phi.sin();
        let expected_nz = theta.cos();

        assert!((rx - expected_nx).abs() < 1e-10, "nx mismatch");
        assert!((ry - expected_ny).abs() < 1e-10, "ny mismatch");
        assert!((rz - expected_nz).abs() < 1e-10, "nz mismatch");
    }

    #[test]
    fn test_purity_pure_state() {
        // Pure state on sphere surface: |n| = 1, purity = 1
        let theta: f64 = 0.8;
        let phi: f64 = 1.5;
        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();
        let purity = BlochSphere::purity_from_bloch(nx, ny, nz);
        assert!(
            (purity - 1.0).abs() < 1e-10,
            "pure state purity should be 1"
        );
    }

    #[test]
    fn test_purity_mixed_state() {
        // Maximally mixed: n = (0, 0, 0), purity = 1/2
        let purity = BlochSphere::purity_from_bloch(0.0, 0.0, 0.0);
        assert!(
            (purity - 0.5).abs() < 1e-10,
            "maximally mixed purity should be 1/2"
        );
    }

    #[test]
    fn test_verify_round_trip() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(BlochSphere::verify_round_trip(&state));

        let s = 1.0 / 2.0f64.sqrt();
        let plus = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        assert!(BlochSphere::verify_round_trip(&plus));

        // Arbitrary state with phase
        let state_with_phase = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(0.0, s));
        assert!(BlochSphere::verify_round_trip(&state_with_phase));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013_1__bloch.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__bloch.rs bytes=7867 sha256=fc74e06e7096be8a8e75df375d34b8f3f543352bf65074b836a0ff0f1603313d

use nalgebra::{SMatrix, SVector};
use num_complex::Complex;

pub fn pauli_x() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(0.0, 0.0),
        Complex::new(1.0, 0.0),
        Complex::new(1.0, 0.0),
        Complex::new(0.0, 0.0),
    )
}

pub fn pauli_y() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(0.0, 0.0),
        Complex::new(0.0, -1.0),
        Complex::new(0.0, 1.0),
        Complex::new(0.0, 0.0),
    )
}

pub fn pauli_z() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(1.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(-1.0, 0.0),
    )
}

pub fn identity_2x2() -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::identity()
}

pub struct BlochSphere;

impl BlochSphere {
    pub fn state_to_bloch(state: &SVector<Complex<f64>, 2>) -> (f64, f64, f64) {
        let rho: SMatrix<Complex<f64>, 2, 2> = state * state.adjoint();
        let rx = (rho * pauli_x()).trace().re;
        let ry = (rho * pauli_y()).trace().re;
        let rz = (rho * pauli_z()).trace().re;
        (rx, ry, rz)
    }

    pub fn angles_to_state(theta: f64, phi: f64) -> SVector<Complex<f64>, 2> {
        let half_theta = theta / 2.0;
        SVector::<Complex<f64>, 2>::new(
            Complex::new(half_theta.cos(), 0.0),
            Complex::new(half_theta.sin() * phi.cos(), half_theta.sin() * phi.sin()),
        )
    }

    pub fn bloch_to_density(nx: f64, ny: f64, nz: f64) -> SMatrix<Complex<f64>, 2, 2> {
        let mut rho = SMatrix::<Complex<f64>, 2, 2>::zeros();
        rho[(0, 0)] = Complex::new((1.0 + nz) / 2.0, 0.0);
        rho[(0, 1)] = Complex::new(nx / 2.0, -ny / 2.0);
        rho[(1, 0)] = Complex::new(nx / 2.0, ny / 2.0);
        rho[(1, 1)] = Complex::new((1.0 - nz) / 2.0, 0.0);
        rho
    }

    pub fn density_from_angles(theta: f64, phi: f64) -> SMatrix<Complex<f64>, 2, 2> {
        let cos_theta = theta.cos();
        let sin_theta = theta.sin();
        let e_neg_iphi = Complex::new(phi.cos(), -phi.sin());
        let e_pos_iphi = Complex::new(phi.cos(), phi.sin());

        let mut rho = SMatrix::<Complex<f64>, 2, 2>::zeros();
        rho[(0, 0)] = Complex::new((1.0 + cos_theta) / 2.0, 0.0);
        rho[(0, 1)] = e_neg_iphi * (sin_theta / 2.0);
        rho[(1, 0)] = e_pos_iphi * (sin_theta / 2.0);
        rho[(1, 1)] = Complex::new((1.0 - cos_theta) / 2.0, 0.0);
        rho
    }

    pub fn density_to_bloch(rho: &SMatrix<Complex<f64>, 2, 2>) -> (f64, f64, f64) {
        let rx = (rho * pauli_x()).trace().re;
        let ry = (rho * pauli_y()).trace().re;
        let rz = (rho * pauli_z()).trace().re;
        (rx, ry, rz)
    }

    pub fn verify_round_trip(state: &SVector<Complex<f64>, 2>) -> bool {
        let (rx, ry, rz) = Self::state_to_bloch(state);
        let rho_rebuilt = Self::bloch_to_density(rx, ry, rz);
        let rho_original: SMatrix<Complex<f64>, 2, 2> = state * state.adjoint();
        (rho_original - rho_rebuilt).norm() < 1e-10
    }

    pub fn purity_from_bloch(nx: f64, ny: f64, nz: f64) -> f64 {
        let norm_sq = nx * nx + ny * ny + nz * nz;
        (1.0 + norm_sq) / 2.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_state_to_bloch_z_up() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10, "rx should be 0, got {}", rx);
        assert!(ry.abs() < 1e-10, "ry should be 0, got {}", ry);
        assert!((rz - 1.0).abs() < 1e-10, "rz should be 1, got {}", rz);
    }

    #[test]
    fn test_state_to_bloch_z_down() {
        let state = SVector::<Complex<f64>, 2>::new(c(0.0, 0.0), c(1.0, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!(rx.abs() < 1e-10);
        assert!(ry.abs() < 1e-10);
        assert!((rz + 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_state_to_bloch_plus_state() {
        let s = 1.0 / 2.0f64.sqrt();
        let state = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        let (rx, ry, rz) = BlochSphere::state_to_bloch(&state);
        assert!((rx - 1.0).abs() < 1e-10, "rx should be 1, got {}", rx);
        assert!(ry.abs() < 1e-10, "ry should be 0, got {}", ry);
        assert!(rz.abs() < 1e-10, "rz should be 0, got {}", rz);
    }

    #[test]
    fn test_bloch_to_density_z_up() {
        let rho = BlochSphere::bloch_to_density(0.0, 0.0, 1.0);
        assert!((rho[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(rho[(0, 1)].norm() < 1e-10);
        assert!(rho[(1, 0)].norm() < 1e-10);
        assert!(rho[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_bloch_to_density_plus_state() {
        let rho = BlochSphere::bloch_to_density(1.0, 0.0, 0.0);
        assert!((rho[(0, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(0, 1)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 1)].re - 0.5).abs() < 1e-10);
        assert!(rho[(0, 1)].im.abs() < 1e-10);
        assert!(rho[(1, 0)].im.abs() < 1e-10);
    }

    #[test]
    fn test_density_from_angles_north_pole() {
        let rho = BlochSphere::density_from_angles(0.0, 0.0);
        assert!((rho[(0, 0)].re - 1.0).abs() < 1e-10);
        assert!(rho[(1, 1)].norm() < 1e-10);
    }

    #[test]
    fn test_density_from_angles_equator() {
        let rho = BlochSphere::density_from_angles(PI / 2.0, 0.0);
        assert!((rho[(0, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(0, 1)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 0)].re - 0.5).abs() < 1e-10);
        assert!((rho[(1, 1)].re - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_round_trip_bloch_density() {
        let theta = 1.2;
        let phi = 0.7;
        let rho = BlochSphere::density_from_angles(theta, phi);
        let (rx, ry, rz) = BlochSphere::density_to_bloch(&rho);

        let expected_nx = theta.sin() * phi.cos();
        let expected_ny = theta.sin() * phi.sin();
        let expected_nz = theta.cos();

        assert!((rx - expected_nx).abs() < 1e-10, "nx mismatch");
        assert!((ry - expected_ny).abs() < 1e-10, "ny mismatch");
        assert!((rz - expected_nz).abs() < 1e-10, "nz mismatch");
    }

    #[test]
    fn test_purity_pure_state() {
        let theta: f64 = 0.8;
        let phi: f64 = 1.5;
        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();
        let purity = BlochSphere::purity_from_bloch(nx, ny, nz);
        assert!(
            (purity - 1.0).abs() < 1e-10,
            "pure state purity should be 1"
        );
    }

    #[test]
    fn test_purity_mixed_state() {
        let purity = BlochSphere::purity_from_bloch(0.0, 0.0, 0.0);
        assert!(
            (purity - 0.5).abs() < 1e-10,
            "maximally mixed purity should be 1/2"
        );
    }

    #[test]
    fn test_verify_round_trip() {
        let state = SVector::<Complex<f64>, 2>::new(c(1.0, 0.0), c(0.0, 0.0));
        assert!(BlochSphere::verify_round_trip(&state));

        let s = 1.0 / 2.0f64.sqrt();
        let plus = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(s, 0.0));
        assert!(BlochSphere::verify_round_trip(&plus));

        let state_with_phase = SVector::<Complex<f64>, 2>::new(c(s, 0.0), c(0.0, s));
        assert!(BlochSphere::verify_round_trip(&state_with_phase));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__bloch.rs
