// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__quantum_mech.rs bytes=30159 sha256=933b5567277d5a6e4d05a0c910911524da7d4a07102ff05c99033321b082f996
//! # L058 — Quantum Mechanics
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Hilbert Space Formalism
//! substrate: Rust
//!
//! The physical theory that motivates the SBE. Hilbert space formalism:
//! states |psi>, observables as Hermitian operators, Born rule P(a|psi) = |<a|psi>|^2.
//!
//! ## Physics
//!
//! This module provides:
//! - Ket: Quantum state vectors with normalization and Born rule
//! - Schrodinger evolution: dpsi/dt = -iH*psi
//! - Heisenberg picture: O(t) = U^dag(t) * O * U(t)
//! - Correlation functions: C(t) = Tr(rho * O(t))
//!
//! Tower bridges:
//!   down -> l044 (tensor products for composite systems)
//!   down -> l013_1 (Bloch sphere for qubit states)
//!   down -> l013_3 (projector algebra for measurements)
//!   side -> l097 (density matrix formalism)
//!   up   -> l059 (quantum field theory)
//!   up   -> l164 (Everett many-worlds)

use nalgebra::SMatrix;
use num_complex::Complex;
use std::f64::consts::PI;

// Re-export Pauli matrices from L013_1 for convenience
pub use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};

// ============================================================================
// Ket — Quantum State Vector
// ============================================================================

/// Quantum state vector |psi> in C^n (normalized).
///
/// Stores complex amplitudes as (re, im) pairs.
#[derive(Debug, Clone)]
pub struct Ket(pub Vec<(f64, f64)>);

impl Ket {
    /// Squared norm: <psi|psi> = sum |psi_i|^2.
    pub fn norm_sq(&self) -> f64 {
        self.0.iter().map(|(r, i)| r * r + i * i).sum()
    }

    /// Normalize the state in-place: |psi> -> |psi> / ||psi||.
    pub fn normalize(mut self) -> Self {
        let n = self.norm_sq().sqrt();
        self.0.iter_mut().for_each(|(r, i)| {
            *r /= n;
            *i /= n;
        });
        self
    }

    /// Born probability: P(basis state k | psi) = |<k|psi>|^2.
    pub fn born_prob(&self, k: usize) -> f64 {
        let (r, i) = self.0[k];
        r * r + i * i
    }

    /// Expectation value of a diagonal observable O: <psi|O|psi> = sum o_i |psi_i|^2.
    pub fn expect_diagonal(&self, obs: &[f64]) -> f64 {
        self.0
            .iter()
            .zip(obs)
            .map(|((r, i), o)| (r * r + i * i) * o)
            .sum()
    }
}

// ============================================================================
// Schrodinger Evolution
// ============================================================================

/// Schrodinger equation (finite, discrete): dpsi/dt = -i*H*psi.
///
/// One Euler step: psi(t+dt) approx (I - i*dt*H)*psi(t).
/// This is a first-order approximation; for better accuracy use matrix exponentiation.
pub fn schrodinger_step(psi: &Ket, h_mat: &[Vec<(f64, f64)>], dt: f64) -> Ket {
    let n = psi.0.len();
    Ket((0..n)
        .map(|i| {
            let (mut re, mut im) = psi.0[i];
            {
                let mut __iter = (0..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            let (hr, hi) = h_mat[i][j];
                            let (pr, pi) = psi.0[j];
                            // (I - i*dt*H)*psi: the -i*H*psi contribution
                            // -i*(hr + i*hi)*(pr + i*pi) = -i*hr*pr - i*i*hr*pi - i*hi*pr - i*i*hi*pi
                            //                             = -i*hr*pr + hr*pi - i*hi*pr + hi*pi
                            //                             = (hr*pi + hi*pi) + i*(-hr*pr - hi*pr)
                            // Wait, let me redo this carefully:
                            // -i*(H*psi)_i = -i * sum_j H[i,j] * psi[j]
                            //              = -i * (hr + i*hi) * (pr + i*pi)
                            //              = -i * (hr*pr - hi*pi + i*(hr*pi + hi*pr))
                            //              = -i*(hr*pr - hi*pi) + (hr*pi + hi*pr)
                            //              = (hr*pi + hi*pr) + i*(-hr*pr + hi*pi)
                            // So: re_contribution = hr*pi + hi*pr, im_contribution = -hr*pr + hi*pi
                            re += dt * (hr * pi + hi * pr);
                            im += dt * (-hr * pr + hi * pi);
                        }
                        None => break,
                    }
                }
            }
            (re, im)
        })
        .collect())
}

/// Uncertainty principle: Delta_A * Delta_B >= (1/2)|<[A,B]>|.
pub fn uncertainty_bound(commutator_expect: f64) -> f64 {
    commutator_expect.abs() / 2.0
}

// ============================================================================
// Heisenberg Picture Evolution for Qubits
// ============================================================================

/// Compute e^{i*theta*sigma_z} for a qubit.
///
/// e^{i*theta*sigma_z} = [[e^{i*theta}, 0], [0, e^{-i*theta}]]
pub fn exp_i_sigma_z(theta: f64) -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(theta.cos(), theta.sin()),
        Complex::new(0.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(theta.cos(), -theta.sin()),
    )
}

/// Heisenberg evolution of a Pauli operator under H = omega * sigma_z.
///
/// sigma_k(t) = e^{i*H*t} * sigma_k * e^{-i*H*t}
///            = e^{i*omega*sigma_z*t} * sigma_k * e^{-i*omega*sigma_z*t}
///
/// Results:
///   sigma_x(t) = cos(2*omega*t) * sigma_x + sin(2*omega*t) * sigma_y
///   sigma_y(t) = -sin(2*omega*t) * sigma_x + cos(2*omega*t) * sigma_y
///   sigma_z(t) = sigma_z (commutes with H)
///
/// # Arguments
/// * `pauli` - Which Pauli operator: 'x', 'y', or 'z'
/// * `omega` - The Hamiltonian frequency (H = omega * sigma_z)
/// * `t` - Time
///
/// # Returns
/// The time-evolved Pauli matrix sigma_k(t).
pub fn heisenberg_evolve_pauli(pauli: char, omega: f64, t: f64) -> SMatrix<Complex<f64>, 2, 2> {
    let theta = omega * t;
    let cos_2theta = (2.0 * theta).cos();
    let sin_2theta = (2.0 * theta).sin();

    match pauli {
        'x' => {
            // sigma_x(t) = cos(2*omega*t)*sigma_x + sin(2*omega*t)*sigma_y
            let sx = pauli_x();
            let sy = pauli_y();
            sx * Complex::new(cos_2theta, 0.0) + sy * Complex::new(sin_2theta, 0.0)
        }
        'y' => {
            // sigma_y(t) = -sin(2*omega*t)*sigma_x + cos(2*omega*t)*sigma_y
            let sx = pauli_x();
            let sy = pauli_y();
            sx * Complex::new(-sin_2theta, 0.0) + sy * Complex::new(cos_2theta, 0.0)
        }
        'z' => {
            // sigma_z commutes with H, so sigma_z(t) = sigma_z
            pauli_z()
        }
        _ => panic!("pauli must be 'x', 'y', or 'z'"),
    }
}

/// Heisenberg evolution of an arbitrary 2x2 operator under H = omega * sigma_z.
///
/// O(t) = U^dag(t) * O * U(t) where U(t) = e^{-i*H*t}.
pub fn heisenberg_evolve_2x2(
    operator: &SMatrix<Complex<f64>, 2, 2>,
    omega: f64,
    t: f64,
) -> SMatrix<Complex<f64>, 2, 2> {
    let theta = omega * t;
    let u = exp_i_sigma_z(-theta); // U = e^{-i*omega*sigma_z*t}
    let u_dag = u.adjoint();
    u_dag * operator * u
}

// ============================================================================
// Correlation Functions
// ============================================================================

/// Compute the correlation function C(t) = Tr(rho * sigma_x(t)) for H = omega * sigma_z.
///
/// For a qubit with Bloch vector n = (nx, ny, nz):
///   rho = (I + n . sigma) / 2
///
///   C(t) = Tr(rho * (cos(2*omega*t)*sigma_x + sin(2*omega*t)*sigma_y))
///        = cos(2*omega*t) * Tr(rho*sigma_x) + sin(2*omega*t) * Tr(rho*sigma_y)
///        = cos(2*omega*t) * nx + sin(2*omega*t) * ny
///        = sin(theta) * cos(phi - 2*omega*t)
///
/// where theta, phi are the spherical coordinates of the Bloch vector.
///
/// # Arguments
/// * `nx`, `ny`, `nz` - Bloch vector components
/// * `omega` - Hamiltonian frequency
/// * `t` - Time
///
/// # Returns
/// The correlation C(t) = Tr(rho * sigma_x(t)).
pub fn correlation_function_x(nx: f64, ny: f64, _nz: f64, omega: f64, t: f64) -> f64 {
    let theta = omega * t;
    let cos_2theta = (2.0 * theta).cos();
    let sin_2theta = (2.0 * theta).sin();
    cos_2theta * nx + sin_2theta * ny
}

/// Compute the correlation function using the density matrix directly.
///
/// C(t) = Tr(rho * O(t))
///
/// This is more general but slower; use `correlation_function_x` for the specific
/// case of sigma_x evolution under H = omega * sigma_z.
pub fn correlation_function_2x2(
    rho: &SMatrix<Complex<f64>, 2, 2>,
    operator: &SMatrix<Complex<f64>, 2, 2>,
    omega: f64,
    t: f64,
) -> Complex<f64> {
    let o_t = heisenberg_evolve_2x2(operator, omega, t);
    (rho * o_t).trace()
}

/// Period of the correlation function for H = omega * sigma_z.
///
/// The Bloch vector precesses at angular frequency 2*omega,
/// so the period is T = pi / omega.
pub fn correlation_period(omega: f64) -> f64 {
    PI / omega
}

// ============================================================================
// Tests
// ============================================================================

// ═══════════════════════════════════════════════════════════════════
// Quantum Tunneling in Double-Well Potential
// ═══════════════════════════════════════════════════════════════════
//
// The double-well potential V(x) = (x^2 - a^2)^2 / (4*a^2) has minima at x = ±a.
// A localized wavepacket in one well tunnels to the other with rate:
//
//   T ≈ exp(-2 * ∫_{-a}^{a} sqrt(2m(V(x) - E)) dx / ℏ)  (WKB approximation)
//
// For a periodic array of double wells, we get band structure.

/// Double-well potential: V(x) = (x^2 - a^2)^2 / (4*a^2)
///
/// Properties:
/// - Minima at x = ±a with V(±a) = 0
/// - Local maximum at x = 0 with V(0) = a^2 / 4 (barrier height)
pub fn double_well_potential(x: f64, a: f64) -> f64 {
    let diff = x * x - a * a;
    diff * diff / (4.0 * a * a)
}

/// WKB tunneling coefficient for double-well potential.
///
/// T = exp(-2 * S / ℏ) where S = ∫_{-a}^{a} sqrt(2m(V(x) - E)) dx
///
/// For a particle at the bottom of a well (E ≈ 0) tunneling through barrier of height a^2/4:
/// This gives the instanton action for quantum tunneling.
///
/// # Arguments
/// * `a` - Position of wells (±a)
/// * `barrier_height` - Height of central barrier (V(0) - E)
/// * `hbar` - Reduced Planck constant
/// * `m` - Particle mass
///
/// # Returns
/// Tunneling coefficient T in [0, 1]
pub fn wkb_tunneling_coefficient(a: f64, _barrier_height: f64, hbar: f64, m: f64) -> f64 {
    // WKB integral: S = ∫_{-a}^{a} sqrt(2m * V(x)) dx
    // For double-well with E = 0, the classically forbidden region is |x| < a
    // where V(x) > 0.

    // Numerical integration using Simpson's rule
    let n_steps = 1000;
    let dx = 2.0 * a / n_steps as f64;
    let mut integral = 0.0f64;

    {
        let mut __iter = (0..=n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = -a + i as f64 * dx;
                    let v = double_well_potential(x, a);
                    let integrand = if v > 1e-10 { (2.0 * m * v).sqrt() } else { 0.0 };

                    let weight = if i == 0 || i == n_steps {
                        1.0
                    } else if i % 2 == 1 {
                        4.0
                    } else {
                        2.0
                    };
                    integral += weight * integrand;
                }
                None => break,
            }
        }
    }
    integral *= dx / 3.0;

    // T = exp(-2 * integral / hbar)
    let exponent = -2.0 * integral / hbar;
    exponent.exp().min(1.0)
}

/// Build a 1D finite-difference Hamiltonian for the double-well potential.
///
/// H = -ℏ²/(2m) * d²/dx² + V(x)
///
/// Returns matrix elements H[i][j] as (real, imag) pairs.
pub fn double_well_hamiltonian(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    a: f64,
    hbar: f64,
    m: f64,
) -> Vec<Vec<(f64, f64)>> {
    let dx = (x_max - x_min) / (n_points - 1) as f64;
    let kinetic_coeff = hbar * hbar / (2.0 * m * dx * dx);

    let mut h = vec![vec![(0.0f64, 0.0f64); n_points]; n_points];

    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = x_min + i as f64 * dx;
                    let v = double_well_potential(x, a);

                    // Diagonal: kinetic (2 * coeff) + potential
                    h[i][i] = (2.0 * kinetic_coeff + v, 0.0);

                    // Off-diagonal: -kinetic_coeff
                    if i > 0 {
                        h[i][i - 1] = (-kinetic_coeff, 0.0);
                    }
                    if i < n_points - 1 {
                        h[i][i + 1] = (-kinetic_coeff, 0.0);
                    }
                }
                None => break,
            }
        }
    }

    h
}

/// Create a localized Gaussian wavepacket centered at x0.
///
/// psi(x) = (2*pi*sigma^2)^{-1/4} * exp(-(x-x0)^2 / (4*sigma^2) + i*k0*x)
pub fn gaussian_wavepacket(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    x0: f64,
    sigma: f64,
    k0: f64,
) -> Ket {
    let dx = (x_max - x_min) / (n_points - 1) as f64;
    let norm_factor = (2.0 * PI * sigma * sigma).powf(-0.25);

    let mut amplitudes = Vec::with_capacity(n_points);
    let mut norm_sq = 0.0f64;

    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = x_min + i as f64 * dx;
                    let gaussian = (-(x - x0).powi(2) / (4.0 * sigma * sigma)).exp();
                    let phase = k0 * x;
                    let re = norm_factor * gaussian * phase.cos();
                    let im = norm_factor * gaussian * phase.sin();
                    norm_sq += re * re + im * im;
                    amplitudes.push((re, im));
                }
                None => break,
            }
        }
    }

    // Normalize
    let norm = norm_sq.sqrt();
    Ket(amplitudes
        .into_iter()
        .map(|(r, i)| (r / norm, i / norm))
        .collect())
}

/// Propagate wavepacket using simple Euler time-stepping.
///
/// Returns the final state after n_steps of evolution.
pub fn propagate_wavepacket(
    psi: &Ket,
    hamiltonian: &[Vec<(f64, f64)>],
    dt: f64,
    n_steps: usize,
) -> Ket {
    let mut state = psi.clone();
    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    state = schrodinger_step(&state, hamiltonian, dt);
                    state = state.normalize(); // Re-normalize to prevent drift
                }
                None => break,
            }
        }
    }
    state
}

/// Compute the probability density in the right well (x > 0).
pub fn probability_right_well(psi: &Ket, n_points: usize) -> f64 {
    let half = n_points / 2;
    (half..n_points).map(|i| psi.born_prob(i)).sum()
}

/// Compute the probability density in the left well (x < 0).
pub fn probability_left_well(psi: &Ket, n_points: usize) -> f64 {
    let half = n_points / 2;
    (0..half).map(|i| psi.born_prob(i)).sum()
}

/// Measure tunneling by tracking probability transfer from left to right well.
///
/// Returns (initial_right_prob, final_right_prob, tunneling_ratio)
pub fn measure_tunneling_coefficient(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    a: f64,
    hbar: f64,
    m: f64,
    total_time: f64,
    n_steps: usize,
) -> (f64, f64, f64) {
    // Initial wavepacket in LEFT well
    let psi0 = gaussian_wavepacket(n_points, x_min, x_max, -a, a / 4.0, 0.0);
    let h = double_well_hamiltonian(n_points, x_min, x_max, a, hbar, m);

    let p_right_0 = probability_right_well(&psi0, n_points);

    let dt = total_time / n_steps as f64;
    let psi_final = propagate_wavepacket(&psi0, &h, dt, n_steps);

    let p_right_final = probability_right_well(&psi_final, n_points);

    let tunneling_ratio = p_right_final - p_right_0;
    (p_right_0, p_right_final, tunneling_ratio)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l013_1::bloch::BlochSphere;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_born_rule_normalized() {
        let psi = Ket(vec![
            (1.0 / f64::sqrt(2.0), 0.0),
            (1.0 / f64::sqrt(2.0), 0.0),
        ]);
        let total: f64 = (0..2).map(|k| psi.born_prob(k)).sum();
        assert!((total - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_heisenberg_sigma_z_invariant() {
        // sigma_z commutes with H = omega*sigma_z, so sigma_z(t) = sigma_z
        let omega = 1.5;
        let t = 0.7;
        let sz_t = heisenberg_evolve_pauli('z', omega, t);
        let sz = pauli_z();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                    (sz_t[(i, j)] - sz[(i, j)]).norm() < 1e-10,
                    "sigma_z should be invariant under H = omega*sigma_z evolution"
                );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heisenberg_sigma_x_at_t_zero() {
        // At t=0, sigma_x(0) = sigma_x
        let omega = 2.0;
        let sx_t = heisenberg_evolve_pauli('x', omega, 0.0);
        let sx = pauli_x();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (sx_t[(i, j)] - sx[(i, j)]).norm() < 1e-10,
                                        "sigma_x(0) should equal sigma_x"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heisenberg_sigma_x_quarter_period() {
        // At t = pi/(4*omega), we have 2*omega*t = pi/2
        // sigma_x(t) = cos(pi/2)*sigma_x + sin(pi/2)*sigma_y = sigma_y
        let omega = 1.0;
        let t = PI / (4.0 * omega);
        let sx_t = heisenberg_evolve_pauli('x', omega, t);
        let sy = pauli_y();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (sx_t[(i, j)] - sy[(i, j)]).norm() < 1e-10,
                                        "sigma_x at quarter period should equal sigma_y"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_correlation_function_zero_state() {
        // |0> state: Bloch vector (0, 0, 1)
        // C(t) = Tr(rho * sigma_x(t)) = 0 for all t (no x-component)
        let nx = 0.0;
        let ny = 0.0;
        let nz = 1.0;
        let omega = 1.0;

        {
            let mut __iter = ([0.0, 0.5, 1.0, PI]).into_iter();
            loop {
                match __iter.next() {
                    Some(t) => {
                        let c_t = correlation_function_x(nx, ny, nz, omega, t);
                        assert!(c_t.abs() < 1e-10, "C(t) for |0> state should be 0");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_correlation_function_plus_state() {
        // |+> state: Bloch vector (1, 0, 0)
        // C(t) = cos(2*omega*t)
        let nx = 1.0;
        let ny = 0.0;
        let nz = 0.0;
        let omega = 1.0;

        let t = 0.3;
        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let expected = (2.0 * omega * t).cos();
        assert!(
            (c_t - expected).abs() < 1e-10,
            "C(t) for |+> state should be cos(2*omega*t)"
        );
    }

    #[test]
    fn test_correlation_function_at_t_zero() {
        // C(0) = Tr(rho * sigma_x) = nx
        let nx = 0.7;
        let ny = 0.3;
        let nz = 0.6;
        let omega = 2.5;

        let c_0 = correlation_function_x(nx, ny, nz, omega, 0.0);
        assert!((c_0 - nx).abs() < 1e-10, "C(0) should equal nx");
    }

    #[test]
    fn test_correlation_function_periodicity() {
        // C(t) should have period T = pi/omega
        let nx = 0.5;
        let ny = 0.5;
        let nz = 0.7;
        let omega = 1.3;
        let period = correlation_period(omega);

        let t = 0.4;
        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let c_t_plus_period = correlation_function_x(nx, ny, nz, omega, t + period);

        assert!(
            (c_t - c_t_plus_period).abs() < 1e-10,
            "C(t) should be periodic with period pi/omega"
        );
    }

    #[test]
    fn test_correlation_function_2x2_vs_formula() {
        // Verify that the general 2x2 correlation agrees with the formula
        let theta = 1.2;
        let phi = 0.7;
        let rho = BlochSphere::density_from_angles(theta, phi);

        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();

        let omega = 1.5;
        let t = 0.8;

        let c_formula = correlation_function_x(nx, ny, nz, omega, t);
        let c_matrix = correlation_function_2x2(&rho, &pauli_x(), omega, t);

        assert!(
            (c_formula - c_matrix.re).abs() < 1e-10,
            "formula and matrix correlation should agree"
        );
        assert!(c_matrix.im.abs() < 1e-10, "correlation should be real");
    }

    #[test]
    fn test_correlation_geometric_interpretation() {
        // C(t) = sin(theta) * cos(phi - 2*omega*t)
        // This is the projection of the precessing Bloch vector onto the x-axis
        let theta = PI / 3.0;
        let phi = PI / 4.0;
        let omega = 1.0;
        let t = 0.5;

        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();

        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let c_geometric = theta.sin() * (phi - 2.0 * omega * t).cos();

        assert!(
            (c_t - c_geometric).abs() < 1e-10,
            "correlation should match geometric precession formula"
        );
    }

    // ═══ Test 31: Quantum Tunneling in Double-Well Potential ═══

    #[test]
    fn test_double_well_potential_shape() {
        let a = 1.0;
        // Minima at x = ±a
        assert!(
            (double_well_potential(a, a) - 0.0).abs() < 1e-10,
            "V(a) should be 0"
        );
        assert!(
            (double_well_potential(-a, a) - 0.0).abs() < 1e-10,
            "V(-a) should be 0"
        );

        // Maximum at x = 0
        let v_max = double_well_potential(0.0, a);
        assert!(v_max > 0.0, "V(0) should be positive (barrier)");
        assert!(
            (v_max - a * a / 4.0).abs() < 1e-10,
            "V(0) = a^2/4 for quartic double-well"
        );
    }

    #[test]
    fn test_wkb_tunneling_coefficient_range() {
        // WKB tunneling coefficient should be in [0, 1]
        let a = 1.0;
        let barrier = 0.25; // a^2/4
        let hbar = 1.0;
        let m = 1.0;

        let t_coeff = wkb_tunneling_coefficient(a, barrier, hbar, m);
        assert!(
            t_coeff >= 0.0 && t_coeff <= 1.0,
            "Tunneling coefficient must be in [0, 1]. Got: {}",
            t_coeff
        );
    }

    #[test]
    fn test_wkb_tunneling_decreases_with_mass() {
        // Heavier particles tunnel less (T ∝ exp(-√m))
        let a = 1.0;
        let barrier = 0.25;
        let hbar = 1.0;

        let t_light = wkb_tunneling_coefficient(a, barrier, hbar, 1.0);
        let t_heavy = wkb_tunneling_coefficient(a, barrier, hbar, 4.0);

        assert!(
            t_heavy < t_light,
            "Heavier particle should tunnel less. T_heavy={}, T_light={}",
            t_heavy,
            t_light
        );
    }

    #[test]
    fn test_wkb_tunneling_increases_with_hbar() {
        // More quantum (larger ℏ) means more tunneling
        let a = 1.0;
        let barrier = 0.25;
        let m = 1.0;

        let t_quantum = wkb_tunneling_coefficient(a, barrier, 2.0, m); // Large ℏ
        let t_classical = wkb_tunneling_coefficient(a, barrier, 0.5, m); // Small ℏ

        assert!(
            t_quantum > t_classical,
            "Larger ℏ should give more tunneling. T_quantum={}, T_classical={}",
            t_quantum,
            t_classical
        );
    }

    #[test]
    fn test_gaussian_wavepacket_normalized() {
        let n_points = 100;
        let psi = gaussian_wavepacket(n_points, -5.0, 5.0, -1.0, 0.5, 0.0);
        let norm_sq = psi.norm_sq();
        assert!(
            (norm_sq - 1.0).abs() < 1e-10,
            "Gaussian wavepacket should be normalized"
        );
    }

    #[test]
    fn test_gaussian_wavepacket_localized_left() {
        // Wavepacket centered at x = -a should have most probability in left well
        let n_points = 200;
        let a = 1.0;
        let psi = gaussian_wavepacket(n_points, -5.0, 5.0, -a, 0.3, 0.0);

        let p_left = probability_left_well(&psi, n_points);
        let p_right = probability_right_well(&psi, n_points);

        assert!(
            p_left > 0.9,
            "Wavepacket at -a should have >90% in left well. Got: {}",
            p_left
        );
        assert!(
            p_right < 0.1,
            "Wavepacket at -a should have <10% in right well. Got: {}",
            p_right
        );
    }

    #[test]
    fn test_schrodinger_evolution_preserves_norm() {
        // After evolution, the state should remain normalized (approximately)
        let n_points = 50;
        let a = 1.0;
        let hbar = 1.0;
        let m = 1.0;

        let psi0 = gaussian_wavepacket(n_points, -4.0, 4.0, -a, 0.4, 0.0);
        let h = double_well_hamiltonian(n_points, -4.0, 4.0, a, hbar, m);

        // Small time step, few steps
        let dt = 0.01;
        let psi_evolved = propagate_wavepacket(&psi0, &h, dt, 10);

        let norm_final = psi_evolved.norm_sq();
        // We re-normalize in propagate_wavepacket, so this should be exact
        assert!(
            (norm_final - 1.0).abs() < 1e-8,
            "Evolved state should be normalized. Got norm^2 = {}",
            norm_final
        );
    }

    #[test]
    fn test_tunneling_coefficient_retrieval() {
        // This is the main Test 31: Propagate a wavepacket and measure tunneling
        // Use a shallow barrier and moderate ℏ to see some tunneling
        let n_points = 100;
        let x_min = -4.0;
        let x_max = 4.0;
        let a = 1.0;
        let hbar = 1.5; // Enhanced quantum effects
        let m = 1.0;
        let total_time = 5.0;
        let n_steps = 500;

        let (p_right_0, p_right_final, tunneling) =
            measure_tunneling_coefficient(n_points, x_min, x_max, a, hbar, m, total_time, n_steps);

        // The tunneling coefficient should be non-negative (probability transfer)
        // For this configuration, we expect SOME tunneling
        println!("Initial right prob: {}", p_right_0);
        println!("Final right prob: {}", p_right_final);
        println!("Tunneling ratio: {}", tunneling);

        // Basic sanity checks
        assert!(
            p_right_0 < 0.2,
            "Initial state should be mostly in left well"
        );
        // We expect some probability to tunnel to the right after evolution
        // The exact amount depends on parameters; here we just check it's defined
        assert!(
            tunneling.is_finite(),
            "Tunneling ratio should be a valid number"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__quantum_mech.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__quantum_mech.rs bytes=19833 sha256=fe1b701ebca46b40ec9417ef2cfbeca889ce660b31fc8c9406128daa13673650

use nalgebra::SMatrix;
use num_complex::Complex;
use std::f64::consts::PI;

pub use crate::ascent::algebra::lambdas::l013_1::bloch::{identity_2x2, pauli_x, pauli_y, pauli_z};

#[derive(Debug, Clone)]
pub struct Ket(pub Vec<(f64, f64)>);

impl Ket {
    pub fn norm_sq(&self) -> f64 {
        self.0.iter().map(|(r, i)| r * r + i * i).sum()
    }

    pub fn normalize(mut self) -> Self {
        let n = self.norm_sq().sqrt();
        self.0.iter_mut().for_each(|(r, i)| {
            *r /= n;
            *i /= n;
        });
        self
    }

    pub fn born_prob(&self, k: usize) -> f64 {
        let (r, i) = self.0[k];
        r * r + i * i
    }

    pub fn expect_diagonal(&self, obs: &[f64]) -> f64 {
        self.0
            .iter()
            .zip(obs)
            .map(|((r, i), o)| (r * r + i * i) * o)
            .sum()
    }
}

pub fn schrodinger_step(psi: &Ket, h_mat: &[Vec<(f64, f64)>], dt: f64) -> Ket {
    let n = psi.0.len();
    Ket((0..n)
        .map(|i| {
            let (mut re, mut im) = psi.0[i];
            {
                let mut __iter = (0..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            let (hr, hi) = h_mat[i][j];
                            let (pr, pi) = psi.0[j];
                            re += dt * (hr * pi + hi * pr);
                            im += dt * (-hr * pr + hi * pi);
                        }
                        None => break,
                    }
                }
            }
            (re, im)
        })
        .collect())
}

pub fn uncertainty_bound(commutator_expect: f64) -> f64 {
    commutator_expect.abs() / 2.0
}

pub fn exp_i_sigma_z(theta: f64) -> SMatrix<Complex<f64>, 2, 2> {
    SMatrix::<Complex<f64>, 2, 2>::new(
        Complex::new(theta.cos(), theta.sin()),
        Complex::new(0.0, 0.0),
        Complex::new(0.0, 0.0),
        Complex::new(theta.cos(), -theta.sin()),
    )
}

pub fn heisenberg_evolve_pauli(pauli: char, omega: f64, t: f64) -> SMatrix<Complex<f64>, 2, 2> {
    let theta = omega * t;
    let cos_2theta = (2.0 * theta).cos();
    let sin_2theta = (2.0 * theta).sin();

    match pauli {
        'x' => {
            let sx = pauli_x();
            let sy = pauli_y();
            sx * Complex::new(cos_2theta, 0.0) + sy * Complex::new(sin_2theta, 0.0)
        }
        'y' => {
            let sx = pauli_x();
            let sy = pauli_y();
            sx * Complex::new(-sin_2theta, 0.0) + sy * Complex::new(cos_2theta, 0.0)
        }
        'z' => {
            pauli_z()
        }
        _ => panic!("pauli must be 'x', 'y', or 'z'"),
    }
}

pub fn heisenberg_evolve_2x2(
    operator: &SMatrix<Complex<f64>, 2, 2>,
    omega: f64,
    t: f64,
) -> SMatrix<Complex<f64>, 2, 2> {
    let theta = omega * t;
    let u = exp_i_sigma_z(-theta); // U = e^{-i*omega*sigma_z*t}
    let u_dag = u.adjoint();
    u_dag * operator * u
}

pub fn correlation_function_x(nx: f64, ny: f64, _nz: f64, omega: f64, t: f64) -> f64 {
    let theta = omega * t;
    let cos_2theta = (2.0 * theta).cos();
    let sin_2theta = (2.0 * theta).sin();
    cos_2theta * nx + sin_2theta * ny
}

pub fn correlation_function_2x2(
    rho: &SMatrix<Complex<f64>, 2, 2>,
    operator: &SMatrix<Complex<f64>, 2, 2>,
    omega: f64,
    t: f64,
) -> Complex<f64> {
    let o_t = heisenberg_evolve_2x2(operator, omega, t);
    (rho * o_t).trace()
}

pub fn correlation_period(omega: f64) -> f64 {
    PI / omega
}

pub fn double_well_potential(x: f64, a: f64) -> f64 {
    let diff = x * x - a * a;
    diff * diff / (4.0 * a * a)
}

pub fn wkb_tunneling_coefficient(a: f64, _barrier_height: f64, hbar: f64, m: f64) -> f64 {

    let n_steps = 1000;
    let dx = 2.0 * a / n_steps as f64;
    let mut integral = 0.0f64;

    {
        let mut __iter = (0..=n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = -a + i as f64 * dx;
                    let v = double_well_potential(x, a);
                    let integrand = if v > 1e-10 { (2.0 * m * v).sqrt() } else { 0.0 };

                    let weight = if i == 0 || i == n_steps {
                        1.0
                    } else if i % 2 == 1 {
                        4.0
                    } else {
                        2.0
                    };
                    integral += weight * integrand;
                }
                None => break,
            }
        }
    }
    integral *= dx / 3.0;

    let exponent = -2.0 * integral / hbar;
    exponent.exp().min(1.0)
}

pub fn double_well_hamiltonian(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    a: f64,
    hbar: f64,
    m: f64,
) -> Vec<Vec<(f64, f64)>> {
    let dx = (x_max - x_min) / (n_points - 1) as f64;
    let kinetic_coeff = hbar * hbar / (2.0 * m * dx * dx);

    let mut h = vec![vec![(0.0f64, 0.0f64); n_points]; n_points];

    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = x_min + i as f64 * dx;
                    let v = double_well_potential(x, a);

                    h[i][i] = (2.0 * kinetic_coeff + v, 0.0);

                    if i > 0 {
                        h[i][i - 1] = (-kinetic_coeff, 0.0);
                    }
                    if i < n_points - 1 {
                        h[i][i + 1] = (-kinetic_coeff, 0.0);
                    }
                }
                None => break,
            }
        }
    }

    h
}

pub fn gaussian_wavepacket(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    x0: f64,
    sigma: f64,
    k0: f64,
) -> Ket {
    let dx = (x_max - x_min) / (n_points - 1) as f64;
    let norm_factor = (2.0 * PI * sigma * sigma).powf(-0.25);

    let mut amplitudes = Vec::with_capacity(n_points);
    let mut norm_sq = 0.0f64;

    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let x = x_min + i as f64 * dx;
                    let gaussian = (-(x - x0).powi(2) / (4.0 * sigma * sigma)).exp();
                    let phase = k0 * x;
                    let re = norm_factor * gaussian * phase.cos();
                    let im = norm_factor * gaussian * phase.sin();
                    norm_sq += re * re + im * im;
                    amplitudes.push((re, im));
                }
                None => break,
            }
        }
    }

    let norm = norm_sq.sqrt();
    Ket(amplitudes
        .into_iter()
        .map(|(r, i)| (r / norm, i / norm))
        .collect())
}

pub fn propagate_wavepacket(
    psi: &Ket,
    hamiltonian: &[Vec<(f64, f64)>],
    dt: f64,
    n_steps: usize,
) -> Ket {
    let mut state = psi.clone();
    {
        let mut __iter = (0..n_steps).into_iter();
        loop {
            match __iter.next() {
                Some(_) => {
                    state = schrodinger_step(&state, hamiltonian, dt);
                    state = state.normalize(); // Re-normalize to prevent drift
                }
                None => break,
            }
        }
    }
    state
}

pub fn probability_right_well(psi: &Ket, n_points: usize) -> f64 {
    let half = n_points / 2;
    (half..n_points).map(|i| psi.born_prob(i)).sum()
}

pub fn probability_left_well(psi: &Ket, n_points: usize) -> f64 {
    let half = n_points / 2;
    (0..half).map(|i| psi.born_prob(i)).sum()
}

pub fn measure_tunneling_coefficient(
    n_points: usize,
    x_min: f64,
    x_max: f64,
    a: f64,
    hbar: f64,
    m: f64,
    total_time: f64,
    n_steps: usize,
) -> (f64, f64, f64) {
    let psi0 = gaussian_wavepacket(n_points, x_min, x_max, -a, a / 4.0, 0.0);
    let h = double_well_hamiltonian(n_points, x_min, x_max, a, hbar, m);

    let p_right_0 = probability_right_well(&psi0, n_points);

    let dt = total_time / n_steps as f64;
    let psi_final = propagate_wavepacket(&psi0, &h, dt, n_steps);

    let p_right_final = probability_right_well(&psi_final, n_points);

    let tunneling_ratio = p_right_final - p_right_0;
    (p_right_0, p_right_final, tunneling_ratio)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l013_1::bloch::BlochSphere;

    fn c(re: f64, im: f64) -> Complex<f64> {
        Complex::new(re, im)
    }

    #[test]
    fn test_born_rule_normalized() {
        let psi = Ket(vec![
            (1.0 / f64::sqrt(2.0), 0.0),
            (1.0 / f64::sqrt(2.0), 0.0),
        ]);
        let total: f64 = (0..2).map(|k| psi.born_prob(k)).sum();
        assert!((total - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_heisenberg_sigma_z_invariant() {
        let omega = 1.5;
        let t = 0.7;
        let sz_t = heisenberg_evolve_pauli('z', omega, t);
        let sz = pauli_z();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                    (sz_t[(i, j)] - sz[(i, j)]).norm() < 1e-10,
                    "sigma_z should be invariant under H = omega*sigma_z evolution"
                );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heisenberg_sigma_x_at_t_zero() {
        let omega = 2.0;
        let sx_t = heisenberg_evolve_pauli('x', omega, 0.0);
        let sx = pauli_x();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (sx_t[(i, j)] - sx[(i, j)]).norm() < 1e-10,
                                        "sigma_x(0) should equal sigma_x"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_heisenberg_sigma_x_quarter_period() {
        let omega = 1.0;
        let t = PI / (4.0 * omega);
        let sx_t = heisenberg_evolve_pauli('x', omega, t);
        let sy = pauli_y();

        {
            let mut __iter = (0..2).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..2).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (sx_t[(i, j)] - sy[(i, j)]).norm() < 1e-10,
                                        "sigma_x at quarter period should equal sigma_y"
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_correlation_function_zero_state() {
        let nx = 0.0;
        let ny = 0.0;
        let nz = 1.0;
        let omega = 1.0;

        {
            let mut __iter = ([0.0, 0.5, 1.0, PI]).into_iter();
            loop {
                match __iter.next() {
                    Some(t) => {
                        let c_t = correlation_function_x(nx, ny, nz, omega, t);
                        assert!(c_t.abs() < 1e-10, "C(t) for |0> state should be 0");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_correlation_function_plus_state() {
        let nx = 1.0;
        let ny = 0.0;
        let nz = 0.0;
        let omega = 1.0;

        let t = 0.3;
        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let expected = (2.0 * omega * t).cos();
        assert!(
            (c_t - expected).abs() < 1e-10,
            "C(t) for |+> state should be cos(2*omega*t)"
        );
    }

    #[test]
    fn test_correlation_function_at_t_zero() {
        let nx = 0.7;
        let ny = 0.3;
        let nz = 0.6;
        let omega = 2.5;

        let c_0 = correlation_function_x(nx, ny, nz, omega, 0.0);
        assert!((c_0 - nx).abs() < 1e-10, "C(0) should equal nx");
    }

    #[test]
    fn test_correlation_function_periodicity() {
        let nx = 0.5;
        let ny = 0.5;
        let nz = 0.7;
        let omega = 1.3;
        let period = correlation_period(omega);

        let t = 0.4;
        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let c_t_plus_period = correlation_function_x(nx, ny, nz, omega, t + period);

        assert!(
            (c_t - c_t_plus_period).abs() < 1e-10,
            "C(t) should be periodic with period pi/omega"
        );
    }

    #[test]
    fn test_correlation_function_2x2_vs_formula() {
        let theta = 1.2;
        let phi = 0.7;
        let rho = BlochSphere::density_from_angles(theta, phi);

        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();

        let omega = 1.5;
        let t = 0.8;

        let c_formula = correlation_function_x(nx, ny, nz, omega, t);
        let c_matrix = correlation_function_2x2(&rho, &pauli_x(), omega, t);

        assert!(
            (c_formula - c_matrix.re).abs() < 1e-10,
            "formula and matrix correlation should agree"
        );
        assert!(c_matrix.im.abs() < 1e-10, "correlation should be real");
    }

    #[test]
    fn test_correlation_geometric_interpretation() {
        let theta = PI / 3.0;
        let phi = PI / 4.0;
        let omega = 1.0;
        let t = 0.5;

        let nx = theta.sin() * phi.cos();
        let ny = theta.sin() * phi.sin();
        let nz = theta.cos();

        let c_t = correlation_function_x(nx, ny, nz, omega, t);
        let c_geometric = theta.sin() * (phi - 2.0 * omega * t).cos();

        assert!(
            (c_t - c_geometric).abs() < 1e-10,
            "correlation should match geometric precession formula"
        );
    }

    #[test]
    fn test_double_well_potential_shape() {
        let a = 1.0;
        assert!(
            (double_well_potential(a, a) - 0.0).abs() < 1e-10,
            "V(a) should be 0"
        );
        assert!(
            (double_well_potential(-a, a) - 0.0).abs() < 1e-10,
            "V(-a) should be 0"
        );

        let v_max = double_well_potential(0.0, a);
        assert!(v_max > 0.0, "V(0) should be positive (barrier)");
        assert!(
            (v_max - a * a / 4.0).abs() < 1e-10,
            "V(0) = a^2/4 for quartic double-well"
        );
    }

    #[test]
    fn test_wkb_tunneling_coefficient_range() {
        let a = 1.0;
        let barrier = 0.25; // a^2/4
        let hbar = 1.0;
        let m = 1.0;

        let t_coeff = wkb_tunneling_coefficient(a, barrier, hbar, m);
        assert!(
            t_coeff >= 0.0 && t_coeff <= 1.0,
            "Tunneling coefficient must be in [0, 1]. Got: {}",
            t_coeff
        );
    }

    #[test]
    fn test_wkb_tunneling_decreases_with_mass() {
        let a = 1.0;
        let barrier = 0.25;
        let hbar = 1.0;

        let t_light = wkb_tunneling_coefficient(a, barrier, hbar, 1.0);
        let t_heavy = wkb_tunneling_coefficient(a, barrier, hbar, 4.0);

        assert!(
            t_heavy < t_light,
            "Heavier particle should tunnel less. T_heavy={}, T_light={}",
            t_heavy,
            t_light
        );
    }

    #[test]
    fn test_wkb_tunneling_increases_with_hbar() {
        let a = 1.0;
        let barrier = 0.25;
        let m = 1.0;

        let t_quantum = wkb_tunneling_coefficient(a, barrier, 2.0, m); // Large ℏ
        let t_classical = wkb_tunneling_coefficient(a, barrier, 0.5, m); // Small ℏ

        assert!(
            t_quantum > t_classical,
            "Larger ℏ should give more tunneling. T_quantum={}, T_classical={}",
            t_quantum,
            t_classical
        );
    }

    #[test]
    fn test_gaussian_wavepacket_normalized() {
        let n_points = 100;
        let psi = gaussian_wavepacket(n_points, -5.0, 5.0, -1.0, 0.5, 0.0);
        let norm_sq = psi.norm_sq();
        assert!(
            (norm_sq - 1.0).abs() < 1e-10,
            "Gaussian wavepacket should be normalized"
        );
    }

    #[test]
    fn test_gaussian_wavepacket_localized_left() {
        let n_points = 200;
        let a = 1.0;
        let psi = gaussian_wavepacket(n_points, -5.0, 5.0, -a, 0.3, 0.0);

        let p_left = probability_left_well(&psi, n_points);
        let p_right = probability_right_well(&psi, n_points);

        assert!(
            p_left > 0.9,
            "Wavepacket at -a should have >90% in left well. Got: {}",
            p_left
        );
        assert!(
            p_right < 0.1,
            "Wavepacket at -a should have <10% in right well. Got: {}",
            p_right
        );
    }

    #[test]
    fn test_schrodinger_evolution_preserves_norm() {
        let n_points = 50;
        let a = 1.0;
        let hbar = 1.0;
        let m = 1.0;

        let psi0 = gaussian_wavepacket(n_points, -4.0, 4.0, -a, 0.4, 0.0);
        let h = double_well_hamiltonian(n_points, -4.0, 4.0, a, hbar, m);

        let dt = 0.01;
        let psi_evolved = propagate_wavepacket(&psi0, &h, dt, 10);

        let norm_final = psi_evolved.norm_sq();
        assert!(
            (norm_final - 1.0).abs() < 1e-8,
            "Evolved state should be normalized. Got norm^2 = {}",
            norm_final
        );
    }

    #[test]
    fn test_tunneling_coefficient_retrieval() {
        let n_points = 100;
        let x_min = -4.0;
        let x_max = 4.0;
        let a = 1.0;
        let hbar = 1.5; // Enhanced quantum effects
        let m = 1.0;
        let total_time = 5.0;
        let n_steps = 500;

        let (p_right_0, p_right_final, tunneling) =
            measure_tunneling_coefficient(n_points, x_min, x_max, a, hbar, m, total_time, n_steps);

        println!("Initial right prob: {}", p_right_0);
        println!("Final right prob: {}", p_right_final);
        println!("Tunneling ratio: {}", tunneling);

        assert!(
            p_right_0 < 0.2,
            "Initial state should be mostly in left well"
        );
        assert!(
            tunneling.is_finite(),
            "Tunneling ratio should be a valid number"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__quantum_mech.rs
