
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
