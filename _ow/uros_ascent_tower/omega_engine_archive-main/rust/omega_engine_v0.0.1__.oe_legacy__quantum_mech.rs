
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
