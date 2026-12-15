// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__heat_propagation.rs bytes=8322 sha256=a2dc513e05b4609c48defead9cd20d59005acfa65d4f773e101732fad312929d
//! --- yaml
//! title: heat_propagation
//! file_name: heat_propagation.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l012/heat_propagation.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Partial Differential Equations
//! substrate: Rust
//! version: 1
//! ---
//! # L012 Heat Propagation — Heat Kernel and Mass Conservation
//!
//! Test 13: Heat kernel propagation of delta impulse u_0(x) = delta(x-mu)
//! along a 1D rod for t > 0, checking mass conservation.
//!
//! Mathematical foundation:
//!   Heat equation: u_t = k * u_xx
//!   Fundamental solution: G(x,t) = (4*pi*k*t)^{-1/2} * exp(-x^2/(4*k*t))
//!   Mass conservation: integral u(x,t) dx = integral u_0(x) dx = 1
//!
//! Tower bridges:
//!   down -> l002 (integration), l011 (Laplacian)
//!   lateral -> l012_1 (heat kernel re-export)
//!   up -> l097/sbe/spectral (heat kernel on graphs)

use std::f64::consts::PI;

// ============================================================================
// Heat Kernel Fundamentals
// ============================================================================

/// Heat kernel (fundamental solution) in 1D:
/// G(x,t;k) = (4*pi*k*t)^{-1/2} * exp(-x^2 / (4*k*t))
/// k = thermal diffusivity
pub fn heat_kernel_1d(x: f64, t: f64, k: f64) -> f64 {
    assert!(t > 0.0, "Heat kernel undefined at t=0");
    assert!(k > 0.0, "Diffusivity must be positive");

    let coeff = (4.0 * PI * k * t).sqrt();
    let exponent = -x * x / (4.0 * k * t);

    exponent.exp() / coeff
}

/// Heat kernel in nD (product of 1D kernels for isotropic diffusion):
/// G(x,t;k) = (4*pi*k*t)^{-n/2} * exp(-|x|^2 / (4*k*t))
pub fn heat_kernel_nd(x: &[f64], t: f64, k: f64) -> f64 {
    let n = x.len() as f64;
    let r_sq: f64 = x.iter().map(|xi| xi * xi).sum();

    let coeff = (4.0 * PI * k * t).powf(n / 2.0);
    let exponent = -r_sq / (4.0 * k * t);

    exponent.exp() / coeff
}

/// Propagate delta impulse at mu through heat kernel.
/// u(x,t) = G(x-mu, t; k)
pub fn delta_propagation(x: f64, t: f64, mu: f64, k: f64) -> f64 {
    heat_kernel_1d(x - mu, t, k)
}

/// Total mass of heat distribution: integral u(x,t) dx.
/// For delta initial condition, this should equal 1.
pub fn total_mass(u: impl Fn(f64) -> f64, x_min: f64, x_max: f64, n_points: usize) -> f64 {
    // Simpson's rule integration
    let h = (x_max - x_min) / n_points as f64;
    let mut sum = u(x_min) + u(x_max);

    for i in 1..n_points {
        let x = x_min + i as f64 * h;
        let weight = if i % 2 == 0 { 2.0 } else { 4.0 };
        sum += weight * u(x);
    }

    sum * h / 3.0
}

// ============================================================================
// Finite Difference Solver
// ============================================================================

/// Solve heat equation with explicit finite differences (FTCS scheme).
/// Returns u(x, t_final) given initial condition u0.
pub fn solve_heat_ftcs(u0: &[f64], dx: f64, dt: f64, k: f64, n_time_steps: usize) -> Vec<f64> {
    let n = u0.len();
    let r = k * dt / (dx * dx);

    // Stability condition: r <= 0.5
    assert!(
        r <= 0.5,
        "FTCS unstable: r={} > 0.5. Reduce dt or increase dx.",
        r
    );

    let mut u = u0.to_vec();
    let mut u_new = vec![0.0; n];

    for _ in 0..n_time_steps {
        // Interior points
        for i in 1..n - 1 {
            u_new[i] = u[i] + r * (u[i + 1] - 2.0 * u[i] + u[i - 1]);
        }

        // Boundary conditions (Dirichlet: u=0)
        u_new[0] = 0.0;
        u_new[n - 1] = 0.0;

        std::mem::swap(&mut u, &mut u_new);
    }

    u
}

/// Create discrete delta approximation: narrow Gaussian at grid point.
pub fn discrete_delta(n_points: usize, center_idx: usize, amplitude: f64, width: f64) -> Vec<f64> {
    (0..n_points)
        .map(|i| {
            let dist = (i as f64 - center_idx as f64).abs();
            amplitude * (-dist * dist / (2.0 * width * width)).exp()
        })
        .collect()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_heat_kernel_normalization() {
        // Heat kernel integrates to 1
        let t = 1.0;
        let k = 1.0;

        let mass = total_mass(|x| heat_kernel_1d(x, t, k), -20.0, 20.0, 10000);

        assert!(
            (mass - 1.0).abs() < 1e-4,
            "Heat kernel mass = {}, expected 1",
            mass
        );
    }

    #[test]
    fn test_heat_kernel_peak() {
        // Peak at x=0, decreases as |x| increases
        let t = 1.0;
        let k = 1.0;

        let g_0 = heat_kernel_1d(0.0, t, k);
        let g_1 = heat_kernel_1d(1.0, t, k);
        let g_2 = heat_kernel_1d(2.0, t, k);

        assert!(g_0 > g_1, "Peak should be at x=0");
        assert!(g_1 > g_2, "Should decrease with |x|");
    }

    /// Test 13: Delta impulse propagation with mass conservation
    #[test]
    fn test_13_heat_kernel_mass_conservation() {
        let mu = 0.0; // Delta centered at origin
        let k = 1.0; // Diffusivity

        // Check mass conservation at multiple times
        let times = [0.01, 0.1, 1.0, 10.0];

        for &t in &times {
            let u = |x| delta_propagation(x, t, mu, k);

            // Integration domain must scale with sqrt(t) for accurate integration
            let domain_size = 10.0 * (k * t).sqrt().max(1.0);
            let mass = total_mass(u, -domain_size, domain_size, 10000);

            assert!(
                (mass - 1.0).abs() < 1e-3,
                "Test 13 FAILED: Mass at t={} is {}, expected 1 (conservation violated)",
                t,
                mass
            );
        }

        // Verify diffusion: variance increases linearly with t
        // Var[X] = 2*k*t for heat kernel starting from delta
        let t1 = 1.0;
        let t2 = 2.0;

        // Estimate variance via integration
        let variance = |t: f64| {
            let u = |x: f64| x * x * delta_propagation(x, t, mu, k);
            total_mass(u, -30.0, 30.0, 10000)
        };

        let var1 = variance(t1);
        let var2 = variance(t2);

        // var2 / var1 should be ~ t2 / t1 = 2
        let ratio = var2 / var1;
        assert!(
            (ratio - 2.0).abs() < 0.1,
            "Variance ratio = {}, expected 2 (linear growth)",
            ratio
        );
    }

    #[test]
    fn test_ftcs_stability() {
        let n = 100;
        let dx = 0.1;
        let dt = 0.001; // r = 1*0.001/0.01 = 0.1 < 0.5 (stable)
        let k = 1.0;

        let u0 = discrete_delta(n, n / 2, 1.0, 2.0);
        let initial_mass: f64 = u0.iter().sum::<f64>() * dx;

        let u_final = solve_heat_ftcs(&u0, dx, dt, k, 100);
        let final_mass: f64 = u_final.iter().sum::<f64>() * dx;

        // Mass should be approximately conserved (with boundary effects)
        // Interior mass check: should decrease as heat escapes boundaries
        assert!(
            final_mass >= 0.0 && final_mass <= initial_mass * 1.1,
            "Mass should not increase: {} -> {}",
            initial_mass,
            final_mass
        );
    }

    #[test]
    fn test_heat_kernel_symmetry() {
        let t = 1.0;
        let k = 1.0;

        // G(x,t) = G(-x,t)
        let g_pos = heat_kernel_1d(2.0, t, k);
        let g_neg = heat_kernel_1d(-2.0, t, k);

        assert!(
            (g_pos - g_neg).abs() < 1e-15,
            "Heat kernel should be symmetric"
        );
    }

    #[test]
    fn test_heat_kernel_nd() {
        // 2D kernel should factor
        let x = [1.0, 1.0];
        let t = 1.0;
        let k = 1.0;

        let g_2d = heat_kernel_nd(&x, t, k);
        let g_1d_x = heat_kernel_1d(x[0], t, k);
        let g_1d_y = heat_kernel_1d(x[1], t, k);

        assert!(
            (g_2d - g_1d_x * g_1d_y).abs() < 1e-10,
            "2D kernel should factor: {} vs {}",
            g_2d,
            g_1d_x * g_1d_y
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__heat_propagation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__heat_propagation.rs bytes=5278 sha256=4c7698c80213ff43e114422bf392eccd66d558f0a2c4ed960e6acdc8a39c4ed9

use std::f64::consts::PI;

pub fn heat_kernel_1d(x: f64, t: f64, k: f64) -> f64 {
    assert!(t > 0.0, "Heat kernel undefined at t=0");
    assert!(k > 0.0, "Diffusivity must be positive");

    let coeff = (4.0 * PI * k * t).sqrt();
    let exponent = -x * x / (4.0 * k * t);

    exponent.exp() / coeff
}

pub fn heat_kernel_nd(x: &[f64], t: f64, k: f64) -> f64 {
    let n = x.len() as f64;
    let r_sq: f64 = x.iter().map(|xi| xi * xi).sum();

    let coeff = (4.0 * PI * k * t).powf(n / 2.0);
    let exponent = -r_sq / (4.0 * k * t);

    exponent.exp() / coeff
}

pub fn delta_propagation(x: f64, t: f64, mu: f64, k: f64) -> f64 {
    heat_kernel_1d(x - mu, t, k)
}

pub fn total_mass(u: impl Fn(f64) -> f64, x_min: f64, x_max: f64, n_points: usize) -> f64 {
    let h = (x_max - x_min) / n_points as f64;
    let mut sum = u(x_min) + u(x_max);

    for i in 1..n_points {
        let x = x_min + i as f64 * h;
        let weight = if i % 2 == 0 { 2.0 } else { 4.0 };
        sum += weight * u(x);
    }

    sum * h / 3.0
}

pub fn solve_heat_ftcs(u0: &[f64], dx: f64, dt: f64, k: f64, n_time_steps: usize) -> Vec<f64> {
    let n = u0.len();
    let r = k * dt / (dx * dx);

    assert!(
        r <= 0.5,
        "FTCS unstable: r={} > 0.5. Reduce dt or increase dx.",
        r
    );

    let mut u = u0.to_vec();
    let mut u_new = vec![0.0; n];

    for _ in 0..n_time_steps {
        for i in 1..n - 1 {
            u_new[i] = u[i] + r * (u[i + 1] - 2.0 * u[i] + u[i - 1]);
        }

        u_new[0] = 0.0;
        u_new[n - 1] = 0.0;

        std::mem::swap(&mut u, &mut u_new);
    }

    u
}

pub fn discrete_delta(n_points: usize, center_idx: usize, amplitude: f64, width: f64) -> Vec<f64> {
    (0..n_points)
        .map(|i| {
            let dist = (i as f64 - center_idx as f64).abs();
            amplitude * (-dist * dist / (2.0 * width * width)).exp()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_heat_kernel_normalization() {
        let t = 1.0;
        let k = 1.0;

        let mass = total_mass(|x| heat_kernel_1d(x, t, k), -20.0, 20.0, 10000);

        assert!(
            (mass - 1.0).abs() < 1e-4,
            "Heat kernel mass = {}, expected 1",
            mass
        );
    }

    #[test]
    fn test_heat_kernel_peak() {
        let t = 1.0;
        let k = 1.0;

        let g_0 = heat_kernel_1d(0.0, t, k);
        let g_1 = heat_kernel_1d(1.0, t, k);
        let g_2 = heat_kernel_1d(2.0, t, k);

        assert!(g_0 > g_1, "Peak should be at x=0");
        assert!(g_1 > g_2, "Should decrease with |x|");
    }

    #[test]
    fn test_13_heat_kernel_mass_conservation() {
        let mu = 0.0; // Delta centered at origin
        let k = 1.0; // Diffusivity

        let times = [0.01, 0.1, 1.0, 10.0];

        for &t in &times {
            let u = |x| delta_propagation(x, t, mu, k);

            let domain_size = 10.0 * (k * t).sqrt().max(1.0);
            let mass = total_mass(u, -domain_size, domain_size, 10000);

            assert!(
                (mass - 1.0).abs() < 1e-3,
                "Test 13 FAILED: Mass at t={} is {}, expected 1 (conservation violated)",
                t,
                mass
            );
        }

        let t1 = 1.0;
        let t2 = 2.0;

        let variance = |t: f64| {
            let u = |x: f64| x * x * delta_propagation(x, t, mu, k);
            total_mass(u, -30.0, 30.0, 10000)
        };

        let var1 = variance(t1);
        let var2 = variance(t2);

        let ratio = var2 / var1;
        assert!(
            (ratio - 2.0).abs() < 0.1,
            "Variance ratio = {}, expected 2 (linear growth)",
            ratio
        );
    }

    #[test]
    fn test_ftcs_stability() {
        let n = 100;
        let dx = 0.1;
        let dt = 0.001; // r = 1*0.001/0.01 = 0.1 < 0.5 (stable)
        let k = 1.0;

        let u0 = discrete_delta(n, n / 2, 1.0, 2.0);
        let initial_mass: f64 = u0.iter().sum::<f64>() * dx;

        let u_final = solve_heat_ftcs(&u0, dx, dt, k, 100);
        let final_mass: f64 = u_final.iter().sum::<f64>() * dx;

        assert!(
            final_mass >= 0.0 && final_mass <= initial_mass * 1.1,
            "Mass should not increase: {} -> {}",
            initial_mass,
            final_mass
        );
    }

    #[test]
    fn test_heat_kernel_symmetry() {
        let t = 1.0;
        let k = 1.0;

        let g_pos = heat_kernel_1d(2.0, t, k);
        let g_neg = heat_kernel_1d(-2.0, t, k);

        assert!(
            (g_pos - g_neg).abs() < 1e-15,
            "Heat kernel should be symmetric"
        );
    }

    #[test]
    fn test_heat_kernel_nd() {
        let x = [1.0, 1.0];
        let t = 1.0;
        let k = 1.0;

        let g_2d = heat_kernel_nd(&x, t, k);
        let g_1d_x = heat_kernel_1d(x[0], t, k);
        let g_1d_y = heat_kernel_1d(x[1], t, k);

        assert!(
            (g_2d - g_1d_x * g_1d_y).abs() < 1e-10,
            "2D kernel should factor: {} vs {}",
            g_2d,
            g_1d_x * g_1d_y
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__heat_propagation.rs
