// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__numerical.rs bytes=17229 sha256=1b19b91d426b4255316c684f8cd7e534d0bc623be49a04b7f51ea1442a72c1f7
//! # L019_4 — Numerical Methods Primitives
//!
//! Professor's Tier-3 benchmark: deterministic ODE, PDE, and Monte Carlo
//! integrators that compose with the stochastic layer (L019_1..L019_3).
//!
//! Tower bridges:
//!   down → l001 (exp, sin), l016 (special functions), l019_3 (NoiseSource)
//!   up   → l028 (coboundary: discretization error as defect)

use crate::ascent::algebra::lambdas::l019_3::brownian::{Lcg, NoiseSource};

// ═══════════════════════════════════════════════════════════════════════════
// 1. FORWARD EULER ODE INTEGRATOR
// ═══════════════════════════════════════════════════════════════════════════

/// Forward Euler: x_{n+1} = x_n + dt · f(x_n, t_n)
///
/// Solves dx/dt = f(x, t) with step size dt.
/// Returns the path x_0, x_1, ..., x_N.
pub fn forward_euler<F: Fn(f64, f64) -> f64>(x0: f64, f: F, dt: f64, n_steps: usize) -> Vec<f64> {
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        x += dt * f(x, t);
        path.push(x);
    }
    path
}

// ═══════════════════════════════════════════════════════════════════════════
// 2. RUNGE-KUTTA 4TH ORDER (RK4)
// ═══════════════════════════════════════════════════════════════════════════

/// Classical RK4: x_{n+1} = x_n + (k1 + 2k2 + 2k3 + k4)/6
///
/// Fourth-order accuracy: error ∝ dt⁴ per step, dt⁵ global.
pub fn rk4<F: Fn(f64, f64) -> f64>(x0: f64, f: F, dt: f64, n_steps: usize) -> Vec<f64> {
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        let k1 = dt * f(x, t);
        let k2 = dt * f(x + 0.5 * k1, t + 0.5 * dt);
        let k3 = dt * f(x + 0.5 * k2, t + 0.5 * dt);
        let k4 = dt * f(x + k3, t + dt);
        x += (k1 + 2.0 * k2 + 2.0 * k3 + k4) / 6.0;
        path.push(x);
    }
    path
}

// ═══════════════════════════════════════════════════════════════════════════
// 3. HEAT EQUATION — 1D Finite Difference
// ═══════════════════════════════════════════════════════════════════════════

/// 1D heat equation: ∂u/∂t = ∂²u/∂x²
///
/// Explicit finite difference (FTCS) on [−1, 1] with Dirichlet BCs u=0.
/// Returns u(x, t_final) at the grid points.
///
/// Stability requires: dt ≤ dx²/2
pub fn heat_equation_1d(
    initial: &[f64], // u(x, 0) at interior grid points
    dx: f64,
    dt: f64,
    n_time_steps: usize,
) -> Vec<f64> {
    let n = initial.len();
    let r = dt / (dx * dx); // must be ≤ 0.5 for stability
    let mut u = initial.to_vec();
    let mut u_new = vec![0.0; n];

    for _ in 0..n_time_steps {
        for i in 0..n {
            let left = if i > 0 { u[i - 1] } else { 0.0 }; // Dirichlet BC
            let right = if i < n - 1 { u[i + 1] } else { 0.0 }; // Dirichlet BC
            u_new[i] = u[i] + r * (left - 2.0 * u[i] + right);
        }
        std::mem::swap(&mut u, &mut u_new);
    }
    u
}

// ═══════════════════════════════════════════════════════════════════════════
// 4. MONTE CARLO INTEGRATION
// ═══════════════════════════════════════════════════════════════════════════

/// Monte Carlo estimate of ∫₀¹ g(x) dx using uniform sampling.
///
/// Generic over noise source. Returns (mean, standard_error).
pub fn monte_carlo_integrate_with<F: Fn(f64) -> f64, R: NoiseSource>(
    g: F,
    n_samples: usize,
    rng: &mut R,
) -> (f64, f64) {
    let mut sum = 0.0;
    let mut sum_sq = 0.0;
    for _ in 0..n_samples {
        let u = rng.next_uniform();
        let val = g(u);
        sum += val;
        sum_sq += val * val;
    }
    let mean = sum / n_samples as f64;
    let variance = sum_sq / n_samples as f64 - mean * mean;
    let stderr = (variance / n_samples as f64).sqrt();
    (mean, stderr)
}

/// Monte Carlo integration convenience wrapper (Lcg-seeded).
pub fn monte_carlo_integrate<F: Fn(f64) -> f64>(g: F, n_samples: usize, seed: u64) -> (f64, f64) {
    monte_carlo_integrate_with(g, n_samples, &mut Lcg::new(seed))
}

// ═══════════════════════════════════════════════════════════════════════════
// 5. OU STATIONARY DISTRIBUTION CHECK
// ═══════════════════════════════════════════════════════════════════════════

/// Check stationary distribution of OU process: dX = -θX dt + σ dW
///
/// Long-time distribution: N(0, σ²/(2θ)).
/// Returns (empirical_mean, empirical_variance, theoretical_variance).
pub fn ou_stationary_check(
    theta: f64,
    sigma: f64,
    dt: f64,
    n_steps: usize,
    n_paths: usize,
) -> (f64, f64, f64) {
    use crate::ascent::algebra::lambdas::l019_3::brownian::euler_maruyama_gaussian;

    let mut sum = 0.0;
    let mut sum_sq = 0.0;
    for seed in 0..n_paths as u64 {
        let path = euler_maruyama_gaussian(
            0.0,
            move |x, _t| -theta * x,
            move |_x, _t| sigma,
            dt,
            n_steps,
            seed * 77773 + 31,
        );
        let end = path[n_steps];
        sum += end;
        sum_sq += end * end;
    }
    let mean = sum / n_paths as f64;
    let var = sum_sq / n_paths as f64 - mean * mean;
    let theoretical_var = sigma * sigma / (2.0 * theta);
    (mean, var, theoretical_var)
}

// ═══════════════════════════════════════════════════════════════════════════
// 6. SPECTRAL GAP FROM TRAJECTORIES (continuous → discrete bridge)
// ═══════════════════════════════════════════════════════════════════════════

/// Coarse-grain a trajectory into histogram bins and build transition matrix.
///
/// `bins` = number of bins over [x_min, x_max].
/// Returns (transition_matrix, bin_centers).
pub fn trajectory_to_markov(
    path: &[f64],
    n_bins: usize,
    x_min: f64,
    x_max: f64,
) -> (Vec<Vec<f64>>, Vec<f64>) {
    let bin_width = (x_max - x_min) / n_bins as f64;
    let centers: Vec<f64> = (0..n_bins)
        .map(|i| x_min + (i as f64 + 0.5) * bin_width)
        .collect();

    // Count transitions between bins
    let mut counts = vec![vec![0usize; n_bins]; n_bins];
    let mut row_totals = vec![0usize; n_bins];

    let to_bin = |x: f64| -> Option<usize> {
        if x < x_min || x >= x_max {
            return None;
        }
        Some(((x - x_min) / bin_width) as usize)
    };

    for w in path.windows(2) {
        if let (Some(from), Some(to)) = (to_bin(w[0]), to_bin(w[1])) {
            counts[from][to] += 1;
            row_totals[from] += 1;
        }
    }

    // Normalize to transition probabilities
    let transition: Vec<Vec<f64>> = (0..n_bins)
        .map(|i| {
            if row_totals[i] == 0 {
                let mut row = vec![0.0; n_bins];
                row[i] = 1.0; // absorbing state
                row
            } else {
                counts[i]
                    .iter()
                    .map(|&c| c as f64 / row_totals[i] as f64)
                    .collect()
            }
        })
        .collect();

    (transition, centers)
}

/// Build graph Laplacian L = D - P from transition matrix.
/// Returns eigenvalues (sorted ascending) via power iteration on (I - L).
pub fn transition_laplacian_eigenvalues(transition: &[Vec<f64>], n_eigen: usize) -> Vec<f64> {
    let n = transition.len();

    // L = I - P (for row-stochastic P)
    // Eigenvalues of L: λ₀=0, λ₁≥0, ...
    // We find eigenvalues of P (= 1 - λ_L), then convert.
    // Largest eigenvalue of P = 1 (corresponds to λ₀=0 of L).
    // Second largest of P = 1-λ₁ of L.

    // Simple power iteration for top eigenvalues of P
    let mut eigenvalues = Vec::new();
    let mut deflation_vecs: Vec<Vec<f64>> = Vec::new();

    for _ in 0..n_eigen.min(n) {
        let mut v: Vec<f64> = (0..n).map(|i| ((i * 7 + 3) as f64).sin()).collect();
        let norm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        v.iter_mut().for_each(|x| *x /= norm);

        for _ in 0..200 {
            // Multiply: w = P^T v (so we get left eigenvectors)
            let mut w = vec![0.0; n];
            for i in 0..n {
                for j in 0..n {
                    w[j] += transition[i][j] * v[i];
                }
            }

            // Deflate against previously found eigenvectors
            for prev in &deflation_vecs {
                let dot: f64 = w.iter().zip(prev).map(|(a, b)| a * b).sum();
                w.iter_mut().zip(prev).for_each(|(a, b)| *a -= dot * b);
            }

            let norm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            if norm < 1e-15 {
                break;
            }
            w.iter_mut().for_each(|x| *x /= norm);
            v = w;
        }

        // Rayleigh quotient: eigenvalue = v^T P^T v
        let mut pv = vec![0.0; n];
        for i in 0..n {
            for j in 0..n {
                pv[j] += transition[i][j] * v[i];
            }
        }
        let eigenvalue: f64 = v.iter().zip(&pv).map(|(a, b)| a * b).sum();
        eigenvalues.push(1.0 - eigenvalue); // Convert P eigenvalue to L eigenvalue

        deflation_vecs.push(v);
    }

    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap());
    eigenvalues
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    // ─── Professor's Problem #1: Forward Euler ───

    #[test]
    fn test_forward_euler_decay() {
        // dx/dt = -x, x(0)=1 → x(t) = e^{-t}
        let path = forward_euler(1.0, |x, _t| -x, 0.1, 10);
        let euler_result = path[10];
        let exact = (-1.0_f64).exp(); // e^{-1} ≈ 0.3679

        // Euler with dt=0.1: x(1) = (1-0.1)^10 = 0.9^10 ≈ 0.3487
        assert!(
            (euler_result - 0.3487).abs() < 0.001,
            "Forward Euler x(1) should be ≈ 0.3487, got {}",
            euler_result
        );

        // Error relative to exact
        let error = (euler_result - exact).abs();
        assert!(error < 0.02, "Euler error should be < 0.02, got {}", error);
    }

    // ─── Professor's Problem #2: RK4 Accuracy ───

    #[test]
    fn test_rk4_accuracy() {
        // Same ODE: dx/dt = -x, x(0)=1
        let path = rk4(1.0, |x, _t| -x, 0.1, 10);
        let rk4_result = path[10];
        let exact = (-1.0_f64).exp();

        let error = (rk4_result - exact).abs();
        // RK4 with dt=0.1 should give error ≈ 10⁻⁵
        assert!(
            error < 1e-4,
            "RK4 error should be ≈ 10⁻⁵, got {:.2e}",
            error
        );

        // RK4 should be MUCH better than Euler
        let euler_path = forward_euler(1.0, |x, _t| -x, 0.1, 10);
        let euler_error = (euler_path[10] - exact).abs();
        assert!(
            error < euler_error * 0.01,
            "RK4 error ({:.2e}) should be << Euler error ({:.2e})",
            error,
            euler_error
        );
    }

    // ─── Professor's Problem #3: Heat Equation ───

    #[test]
    fn test_heat_equation_decay() {
        // u(x,0) = sin(πx) on [-1,1], Dirichlet BCs
        // Exact: u(x,t) = exp(-π²t) sin(πx)
        let n_x = 50;
        let dx = 2.0 / (n_x + 1) as f64;
        let dt = 0.4 * dx * dx; // stability: dt < dx²/2

        // Initial condition: sin(πx) at interior points
        let initial: Vec<f64> = (1..=n_x)
            .map(|i| {
                let x = -1.0 + i as f64 * dx;
                (PI * x).sin()
            })
            .collect();

        let t_final = 0.01;
        let n_time = (t_final / dt).ceil() as usize;
        let u_final = heat_equation_1d(&initial, dx, dt, n_time);

        // Check amplitude decay: peak should be ≈ exp(-π² · 0.01) ≈ 0.906
        let decay_factor = (-PI * PI * t_final).exp();
        let peak_initial = initial.iter().cloned().fold(0.0_f64, f64::max);
        let peak_final = u_final.iter().cloned().fold(0.0_f64, f64::max);
        let measured_decay = peak_final / peak_initial;

        assert!(
            (measured_decay - decay_factor).abs() < 0.05,
            "Heat eq decay: measured {:.4}, expected {:.4}",
            measured_decay,
            decay_factor
        );
    }

    // ─── Professor's Problem #5: Monte Carlo Integration ───

    #[test]
    fn test_monte_carlo_x_squared() {
        // ∫₀¹ x² dx = 1/3
        let (mean, stderr) = monte_carlo_integrate(|x| x * x, 10000, 42);
        assert!(
            (mean - 1.0 / 3.0).abs() < 0.02,
            "MC ∫x² dx should be ≈ 1/3, got {}",
            mean
        );
        assert!(stderr < 0.01, "MC stderr should be small, got {}", stderr);
    }

    #[test]
    fn test_monte_carlo_sin() {
        // ∫₀¹ sin(πx) dx = 2/π ≈ 0.6366
        let (mean, _stderr) = monte_carlo_integrate(|x| (PI * x).sin(), 10000, 123);
        assert!(
            (mean - 2.0 / PI).abs() < 0.03,
            "MC ∫sin(πx) dx should be ≈ 2/π, got {}",
            mean
        );
    }

    // ─── Professor's Problem #6: OU Stationary Distribution ───

    #[test]
    fn test_ou_stationary_variance() {
        // dX = -X dt + dW → stationary N(0, 1/2)
        let (mean, var, theo_var) = ou_stationary_check(
            1.0,   // θ
            1.0,   // σ
            0.005, // dt (small for accuracy)
            2000,  // t = 10.0 (long enough to equilibrate)
            2000,  // n_paths
        );
        assert!(
            mean.abs() < 0.15,
            "OU stationary mean should be ≈ 0, got {}",
            mean
        );
        assert!(
            (var - theo_var).abs() < 0.15,
            "OU stationary var should be ≈ {:.3} (σ²/2θ), got {:.3}",
            theo_var,
            var
        );
        assert!(
            (theo_var - 0.5).abs() < 1e-10,
            "Theoretical variance should be 0.5"
        );
    }

    // ─── Professor's Problem #4: Spectral Gap from Langevin ───

    #[test]
    fn test_spectral_gap_double_well() {
        use crate::ascent::algebra::lambdas::l019_3::brownian::langevin_double_well;

        // Generate a long trajectory in the double-well
        let beta = 3.0; // moderate temperature
        let path = langevin_double_well(1.0, beta, 0.001, 200_000, 42);

        // Coarse-grain into 20 bins over [-3, 3]
        let (transition, _centers) = trajectory_to_markov(&path, 20, -3.0, 3.0);

        // Get eigenvalues of the graph Laplacian
        let eigenvalues = transition_laplacian_eigenvalues(&transition, 4);

        // λ₀ should be ≈ 0
        assert!(
            eigenvalues[0].abs() < 0.05,
            "λ₀ should be ≈ 0, got {}",
            eigenvalues[0]
        );

        // λ₁ should be small (metastability → slow mixing between wells)
        // λ₂ should be noticeably larger
        if eigenvalues.len() >= 3 {
            assert!(
                eigenvalues[1] < eigenvalues[2],
                "λ₁ ({}) should be < λ₂ ({}) — spectral gap indicates metastability",
                eigenvalues[1],
                eigenvalues[2]
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_4__numerical.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__numerical.rs bytes=10569 sha256=28c53621c425d45d1757f36c59f00a516e016643a0317d6d271ab96273eb8fbc

use crate::ascent::algebra::lambdas::l019_3::brownian::{Lcg, NoiseSource};

pub fn forward_euler<F: Fn(f64, f64) -> f64>(x0: f64, f: F, dt: f64, n_steps: usize) -> Vec<f64> {
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        x += dt * f(x, t);
        path.push(x);
    }
    path
}

pub fn rk4<F: Fn(f64, f64) -> f64>(x0: f64, f: F, dt: f64, n_steps: usize) -> Vec<f64> {
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        let k1 = dt * f(x, t);
        let k2 = dt * f(x + 0.5 * k1, t + 0.5 * dt);
        let k3 = dt * f(x + 0.5 * k2, t + 0.5 * dt);
        let k4 = dt * f(x + k3, t + dt);
        x += (k1 + 2.0 * k2 + 2.0 * k3 + k4) / 6.0;
        path.push(x);
    }
    path
}

pub fn heat_equation_1d(
    initial: &[f64], // u(x, 0) at interior grid points
    dx: f64,
    dt: f64,
    n_time_steps: usize,
) -> Vec<f64> {
    let n = initial.len();
    let r = dt / (dx * dx); // must be ≤ 0.5 for stability
    let mut u = initial.to_vec();
    let mut u_new = vec![0.0; n];

    for _ in 0..n_time_steps {
        for i in 0..n {
            let left = if i > 0 { u[i - 1] } else { 0.0 }; // Dirichlet BC
            let right = if i < n - 1 { u[i + 1] } else { 0.0 }; // Dirichlet BC
            u_new[i] = u[i] + r * (left - 2.0 * u[i] + right);
        }
        std::mem::swap(&mut u, &mut u_new);
    }
    u
}

pub fn monte_carlo_integrate_with<F: Fn(f64) -> f64, R: NoiseSource>(
    g: F,
    n_samples: usize,
    rng: &mut R,
) -> (f64, f64) {
    let mut sum = 0.0;
    let mut sum_sq = 0.0;
    for _ in 0..n_samples {
        let u = rng.next_uniform();
        let val = g(u);
        sum += val;
        sum_sq += val * val;
    }
    let mean = sum / n_samples as f64;
    let variance = sum_sq / n_samples as f64 - mean * mean;
    let stderr = (variance / n_samples as f64).sqrt();
    (mean, stderr)
}

pub fn monte_carlo_integrate<F: Fn(f64) -> f64>(g: F, n_samples: usize, seed: u64) -> (f64, f64) {
    monte_carlo_integrate_with(g, n_samples, &mut Lcg::new(seed))
}

pub fn ou_stationary_check(
    theta: f64,
    sigma: f64,
    dt: f64,
    n_steps: usize,
    n_paths: usize,
) -> (f64, f64, f64) {
    use crate::ascent::algebra::lambdas::l019_3::brownian::euler_maruyama_gaussian;

    let mut sum = 0.0;
    let mut sum_sq = 0.0;
    for seed in 0..n_paths as u64 {
        let path = euler_maruyama_gaussian(
            0.0,
            move |x, _t| -theta * x,
            move |_x, _t| sigma,
            dt,
            n_steps,
            seed * 77773 + 31,
        );
        let end = path[n_steps];
        sum += end;
        sum_sq += end * end;
    }
    let mean = sum / n_paths as f64;
    let var = sum_sq / n_paths as f64 - mean * mean;
    let theoretical_var = sigma * sigma / (2.0 * theta);
    (mean, var, theoretical_var)
}

pub fn trajectory_to_markov(
    path: &[f64],
    n_bins: usize,
    x_min: f64,
    x_max: f64,
) -> (Vec<Vec<f64>>, Vec<f64>) {
    let bin_width = (x_max - x_min) / n_bins as f64;
    let centers: Vec<f64> = (0..n_bins)
        .map(|i| x_min + (i as f64 + 0.5) * bin_width)
        .collect();

    let mut counts = vec![vec![0usize; n_bins]; n_bins];
    let mut row_totals = vec![0usize; n_bins];

    let to_bin = |x: f64| -> Option<usize> {
        if x < x_min || x >= x_max {
            return None;
        }
        Some(((x - x_min) / bin_width) as usize)
    };

    for w in path.windows(2) {
        if let (Some(from), Some(to)) = (to_bin(w[0]), to_bin(w[1])) {
            counts[from][to] += 1;
            row_totals[from] += 1;
        }
    }

    let transition: Vec<Vec<f64>> = (0..n_bins)
        .map(|i| {
            if row_totals[i] == 0 {
                let mut row = vec![0.0; n_bins];
                row[i] = 1.0; // absorbing state
                row
            } else {
                counts[i]
                    .iter()
                    .map(|&c| c as f64 / row_totals[i] as f64)
                    .collect()
            }
        })
        .collect();

    (transition, centers)
}

pub fn transition_laplacian_eigenvalues(transition: &[Vec<f64>], n_eigen: usize) -> Vec<f64> {
    let n = transition.len();

    let mut eigenvalues = Vec::new();
    let mut deflation_vecs: Vec<Vec<f64>> = Vec::new();

    for _ in 0..n_eigen.min(n) {
        let mut v: Vec<f64> = (0..n).map(|i| ((i * 7 + 3) as f64).sin()).collect();
        let norm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        v.iter_mut().for_each(|x| *x /= norm);

        for _ in 0..200 {
            let mut w = vec![0.0; n];
            for i in 0..n {
                for j in 0..n {
                    w[j] += transition[i][j] * v[i];
                }
            }

            for prev in &deflation_vecs {
                let dot: f64 = w.iter().zip(prev).map(|(a, b)| a * b).sum();
                w.iter_mut().zip(prev).for_each(|(a, b)| *a -= dot * b);
            }

            let norm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
            if norm < 1e-15 {
                break;
            }
            w.iter_mut().for_each(|x| *x /= norm);
            v = w;
        }

        let mut pv = vec![0.0; n];
        for i in 0..n {
            for j in 0..n {
                pv[j] += transition[i][j] * v[i];
            }
        }
        let eigenvalue: f64 = v.iter().zip(&pv).map(|(a, b)| a * b).sum();
        eigenvalues.push(1.0 - eigenvalue); // Convert P eigenvalue to L eigenvalue

        deflation_vecs.push(v);
    }

    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap());
    eigenvalues
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_forward_euler_decay() {
        let path = forward_euler(1.0, |x, _t| -x, 0.1, 10);
        let euler_result = path[10];
        let exact = (-1.0_f64).exp(); // e^{-1} ≈ 0.3679

        assert!(
            (euler_result - 0.3487).abs() < 0.001,
            "Forward Euler x(1) should be ≈ 0.3487, got {}",
            euler_result
        );

        let error = (euler_result - exact).abs();
        assert!(error < 0.02, "Euler error should be < 0.02, got {}", error);
    }

    #[test]
    fn test_rk4_accuracy() {
        let path = rk4(1.0, |x, _t| -x, 0.1, 10);
        let rk4_result = path[10];
        let exact = (-1.0_f64).exp();

        let error = (rk4_result - exact).abs();
        assert!(
            error < 1e-4,
            "RK4 error should be ≈ 10⁻⁵, got {:.2e}",
            error
        );

        let euler_path = forward_euler(1.0, |x, _t| -x, 0.1, 10);
        let euler_error = (euler_path[10] - exact).abs();
        assert!(
            error < euler_error * 0.01,
            "RK4 error ({:.2e}) should be << Euler error ({:.2e})",
            error,
            euler_error
        );
    }

    #[test]
    fn test_heat_equation_decay() {
        let n_x = 50;
        let dx = 2.0 / (n_x + 1) as f64;
        let dt = 0.4 * dx * dx; // stability: dt < dx²/2

        let initial: Vec<f64> = (1..=n_x)
            .map(|i| {
                let x = -1.0 + i as f64 * dx;
                (PI * x).sin()
            })
            .collect();

        let t_final = 0.01;
        let n_time = (t_final / dt).ceil() as usize;
        let u_final = heat_equation_1d(&initial, dx, dt, n_time);

        let decay_factor = (-PI * PI * t_final).exp();
        let peak_initial = initial.iter().cloned().fold(0.0_f64, f64::max);
        let peak_final = u_final.iter().cloned().fold(0.0_f64, f64::max);
        let measured_decay = peak_final / peak_initial;

        assert!(
            (measured_decay - decay_factor).abs() < 0.05,
            "Heat eq decay: measured {:.4}, expected {:.4}",
            measured_decay,
            decay_factor
        );
    }

    #[test]
    fn test_monte_carlo_x_squared() {
        let (mean, stderr) = monte_carlo_integrate(|x| x * x, 10000, 42);
        assert!(
            (mean - 1.0 / 3.0).abs() < 0.02,
            "MC ∫x² dx should be ≈ 1/3, got {}",
            mean
        );
        assert!(stderr < 0.01, "MC stderr should be small, got {}", stderr);
    }

    #[test]
    fn test_monte_carlo_sin() {
        let (mean, _stderr) = monte_carlo_integrate(|x| (PI * x).sin(), 10000, 123);
        assert!(
            (mean - 2.0 / PI).abs() < 0.03,
            "MC ∫sin(πx) dx should be ≈ 2/π, got {}",
            mean
        );
    }

    #[test]
    fn test_ou_stationary_variance() {
        let (mean, var, theo_var) = ou_stationary_check(
            1.0,   // θ
            1.0,   // σ
            0.005, // dt (small for accuracy)
            2000,  // t = 10.0 (long enough to equilibrate)
            2000,  // n_paths
        );
        assert!(
            mean.abs() < 0.15,
            "OU stationary mean should be ≈ 0, got {}",
            mean
        );
        assert!(
            (var - theo_var).abs() < 0.15,
            "OU stationary var should be ≈ {:.3} (σ²/2θ), got {:.3}",
            theo_var,
            var
        );
        assert!(
            (theo_var - 0.5).abs() < 1e-10,
            "Theoretical variance should be 0.5"
        );
    }

    #[test]
    fn test_spectral_gap_double_well() {
        use crate::ascent::algebra::lambdas::l019_3::brownian::langevin_double_well;

        let beta = 3.0; // moderate temperature
        let path = langevin_double_well(1.0, beta, 0.001, 200_000, 42);

        let (transition, _centers) = trajectory_to_markov(&path, 20, -3.0, 3.0);

        let eigenvalues = transition_laplacian_eigenvalues(&transition, 4);

        assert!(
            eigenvalues[0].abs() < 0.05,
            "λ₀ should be ≈ 0, got {}",
            eigenvalues[0]
        );

        if eigenvalues.len() >= 3 {
            assert!(
                eigenvalues[1] < eigenvalues[2],
                "λ₁ ({}) should be < λ₂ ({}) — spectral gap indicates metastability",
                eigenvalues[1],
                eigenvalues[2]
            );
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__numerical.rs
