// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__pde.rs bytes=10144 sha256=f20eebbfc6ff0560f1f974f1db2ba546493a8a140d4231f220f1e1ce6d3f316d
//! # L012 — Partial Differential Equations: Wave Operator & Green's Function
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Partial Differential Equations
//! substrate: Rust
//!
//! ## Operators implemented
//!
//! | Operator            | Definition                               |
//! |---------------------|------------------------------------------|
//! | `wave_operator`     | □ = ∂²/∂t² − c²∇² (d'Alembertian)      |
//! | `green_1d`          | G(x,t) = H(t−|x|/c)/(2c) (1D free)     |
//! | `classify_linear`   | Elliptic/Parabolic/Hyperbolic for au+bv+cw |
//! | `characteristic_speed` | λ = √(a/ρ) from dispersion relation    |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l005 (finite differences for ∂²)
//! down → l002 (integration for Green's convolution)
//! lateral → l012/heat_propagation (same PDE family)
//! lateral → l012_1 (heat kernel re-export)
//! up → l097/sbe/spectral (spectral PDE solvers)
//! ```

use std::f64::consts::PI;

// ---------------------------------------------------------------------------
// 1. d'Alembertian (wave operator) in 1D, discretised
// ---------------------------------------------------------------------------

/// Discrete d'Alembertian □u = ∂²u/∂t² − c²∂²u/∂x².
///
/// Evaluates the residual at grid point (i_x, i_t) given a 2D grid
/// `u[i_t][i_x]`. Uses central differences in both dimensions.
///
/// Returns 0 if the point satisfies the wave equation exactly.
pub fn dalembertian(u: &[Vec<f64>], i_t: usize, i_x: usize, dt: f64, dx: f64, c: f64) -> f64 {
    let utt = (u[i_t + 1][i_x] - 2.0 * u[i_t][i_x] + u[i_t - 1][i_x]) / (dt * dt);
    let uxx = (u[i_t][i_x + 1] - 2.0 * u[i_t][i_x] + u[i_t][i_x - 1]) / (dx * dx);
    utt - c * c * uxx
}

/// Explicit FDTD solver for 1D wave equation: u_tt = c² u_xx.
///
/// Takes `u_0` (t=0) and `u_1` (t=dt) as initial conditions.
/// Evolves for `n_steps`.  Neumann boundary: ∂u/∂x = 0 (reflecting).
///
/// Returns grid u[t][x].
pub fn solve_wave_fdtd(
    u_prev: &[f64],
    u_curr: &[f64],
    dx: f64,
    dt: f64,
    c: f64,
    n_steps: usize,
) -> Vec<Vec<f64>> {
    let nx = u_curr.len();
    let r2 = (c * dt / dx).powi(2);
    assert!(r2 <= 1.0, "CFL violated: r²={:.4} > 1", r2);

    let mut history = vec![u_prev.to_vec(), u_curr.to_vec()];
    for step in 0..n_steps {
        let prev = &history[step];
        let curr = &history[step + 1];
        let mut next = vec![0.0_f64; nx];
        for i in 1..nx - 1 {
            next[i] = 2.0 * curr[i] - prev[i] + r2 * (curr[i + 1] - 2.0 * curr[i] + curr[i - 1]);
        }
        // Reflecting boundary (Neumann ∂u/∂x = 0)
        next[0] = next[1];
        next[nx - 1] = next[nx - 2];
        history.push(next);
    }
    history
}

// ---------------------------------------------------------------------------
// 2. 1D Free-space Green's Function
// ---------------------------------------------------------------------------

/// 1D retarded Green's function for the wave equation:
/// G(x, t) = H(t − |x|/c) / (2c)
///
/// where H is the Heaviside step function.
/// This is the causal Green's function: zero before the wavefront arrives.
pub fn green_1d(x: f64, t: f64, c: f64) -> f64 {
    let tau = x.abs() / c;
    if t >= tau {
        1.0 / (2.0 * c)
    } else {
        0.0
    }
}

/// 3D free-space Green's function (spherical wave):
/// G(r, t) = δ(t − r/c) / (4π r c)
///
/// Returns the amplitude at retarded time; 0 outside the light cone.
/// Regularised: returns 0 at r = 0.
pub fn green_3d(r: f64, t: f64, c: f64) -> f64 {
    if r < f64::EPSILON {
        return 0.0;
    }
    let arrival = r / c;
    // δ-function is singular; we approximate with a Gaussian of width σ = dt
    let sigma = c * 1e-6;
    let delta_approx = (-0.5 * ((t - arrival) / sigma).powi(2)).exp() / (sigma * (2.0 * PI).sqrt());
    delta_approx / (4.0 * PI * r * c)
}

// ---------------------------------------------------------------------------
// 3. PDE Classification
// ---------------------------------------------------------------------------

/// Conic classification of the second-order linear PDE:
/// a·u_xx + b·u_xy + c·u_yy + ... = 0
///
/// Discriminant D = b² − 4ac:
/// - D < 0 → Elliptic  (e.g. Laplace)
/// - D = 0 → Parabolic (e.g. Heat)
/// - D > 0 → Hyperbolic (e.g. Wave)
#[derive(Debug, Clone, PartialEq)]
pub enum PdeClass {
    Elliptic,
    Parabolic,
    Hyperbolic,
}

pub fn classify(a: f64, b: f64, c: f64) -> PdeClass {
    let d = b * b - 4.0 * a * c;
    if d < -f64::EPSILON {
        PdeClass::Elliptic
    } else if d > f64::EPSILON {
        PdeClass::Hyperbolic
    } else {
        PdeClass::Parabolic
    }
}

// ---------------------------------------------------------------------------
// 4. Dispersion / Characteristic Speed
// ---------------------------------------------------------------------------

/// Characteristic speed from dispersion relation λ = c·k.
/// For the wave equation on a 1D lattice with spacing dx,
/// the effective phase speed for wavenumber k is:
/// c_eff(k) = (2/dt) · arcsin(r · sin(k·dx/2)) / k
/// where r = c·dt/dx (Courant number).
///
/// Returns the numerical phase speed at wavenumber k.
pub fn numerical_phase_speed(k: f64, c: f64, dx: f64, dt: f64) -> f64 {
    if k.abs() < f64::EPSILON {
        return c;
    }
    let r = c * dt / dx;
    let arg = (r * (k * dx / 2.0).sin()).clamp(-1.0, 1.0);
    (2.0 / (k * dt)) * arg.asin()
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_wave_equation_is_hyperbolic() {
        // u_tt - c²u_xx = 0 ↔ a=−c², b=0, c=1 (in xt-space)
        // For standard form a·u_xx + b·u_xy + c·u_yy: a=1, b=0, c=−1
        assert_eq!(classify(1.0, 0.0, -1.0), PdeClass::Hyperbolic);
    }

    #[test]
    fn test_classify_laplace_is_elliptic() {
        assert_eq!(classify(1.0, 0.0, 1.0), PdeClass::Elliptic);
    }

    #[test]
    fn test_classify_heat_is_parabolic() {
        // Heat equation: b=0, a=1, c=0  → D = 0
        assert_eq!(classify(1.0, 0.0, 0.0), PdeClass::Parabolic);
    }

    #[test]
    fn test_green_1d_is_causal() {
        let c = 1.0;
        // Before wavefront: G = 0
        assert_eq!(green_1d(2.0, 1.0, c), 0.0, "Wave hasn't arrived yet");
        // After wavefront: G = 1/(2c) = 0.5
        assert!((green_1d(1.0, 2.0, c) - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_green_1d_at_wavefront() {
        let c = 2.0;
        // Exactly at arrival time t = |x|/c
        let x = 4.0;
        let t = 2.0; // |x|/c = 2 = t
        assert!((green_1d(x, t, c) - 1.0 / (2.0 * c)).abs() < 1e-14);
    }

    #[test]
    fn test_wave_fdtd_stationary_solution() {
        // u(x, 0) = u(x, dt) = 0 → stays zero
        let nx = 20;
        let u0 = vec![0.0_f64; nx];
        let u1 = vec![0.0_f64; nx];
        let grid = solve_wave_fdtd(&u0, &u1, 1.0, 0.1, 1.0, 10);
        assert!(
            grid.last().unwrap().iter().all(|&v| v.abs() < 1e-14),
            "Zero initial conditions must stay zero"
        );
    }

    #[test]
    fn test_wave_fdtd_energy_conservation() {
        // Pulse in the middle of a reflecting string: energy should be conserved.
        let nx = 100;
        let dx = 1.0_f64;
        let c = 0.5_f64;
        let dt = 0.9 * dx / c; // CFL = 0.9 < 1
                               // Gaussian pulse at centre
        let gaussian: Vec<f64> = (0..nx)
            .map(|i| (-(i as f64 - 50.0).powi(2) / 50.0).exp())
            .collect();
        let grid = solve_wave_fdtd(&gaussian, &gaussian, dx, dt, c, 40);
        let energy = |u_curr: &[f64], u_prev: &[f64]| {
            let mut e = 0.0;
            for i in 1..nx - 1 {
                let ut = (u_curr[i] - u_prev[i]) / dt;
                let ux = (u_curr[i + 1] - u_curr[i - 1]) / (2.0 * dx);
                e += ut * ut + c * c * ux * ux;
            }
            e
        };
        let e0 = energy(&grid[1], &grid[0]);
        let ef = energy(&grid[grid.len() - 1], &grid[grid.len() - 2]);
        // Numerical wave equation is energy-conserving up to O(dt²) truncation
        assert!(
            (ef - e0).abs() / e0 < 0.05,
            "Energy drifted: {:.4}%",
            100.0 * (ef - e0) / e0
        );
    }

    #[test]
    fn test_numerical_phase_speed_k_zero_limit() {
        // At k→0 the numerical speed should approach c
        let c = 1.0_f64;
        let speed = numerical_phase_speed(1e-6, c, 0.1, 0.05);
        assert!(
            (speed - c).abs() < 1e-4,
            "Phase speed at k→0 should be c, got {}",
            speed
        );
    }

    #[test]
    fn test_dalembertian_of_plane_wave() {
        // u(x,t) = sin(kx - ωt) is a solution of the wave equation
        // if ω = ck → □u = 0 analytically; numerically this is O(dx²,dt²)
        let c = 1.0_f64;
        let k = 0.5_f64;
        let omega = c * k;
        let dx = 0.05_f64;
        let dt = 0.025_f64;
        let nx = 30;
        let nt = 5;
        // Build grid u[t][x]
        let u: Vec<Vec<f64>> = (0..nt + 2)
            .map(|it| {
                (0..nx + 2)
                    .map(|ix| {
                        let x = ix as f64 * dx;
                        let t = it as f64 * dt;
                        (k * x - omega * t).sin()
                    })
                    .collect()
            })
            .collect();
        let residual = dalembertian(&u, nt / 2 + 1, nx / 2 + 1, dt, dx, c);
        assert!(
            residual.abs() < 1e-3,
            "d'Alembertian of plane wave should be ~0, got {:.6}",
            residual
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l012__pde.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pde.rs bytes=5618 sha256=d22c9964bc7d73e79eb54cb6a10c9f01ac39f639fc416e0ab477a45db7fc6090

use std::f64::consts::PI;

pub fn dalembertian(u: &[Vec<f64>], i_t: usize, i_x: usize, dt: f64, dx: f64, c: f64) -> f64 {
    let utt = (u[i_t + 1][i_x] - 2.0 * u[i_t][i_x] + u[i_t - 1][i_x]) / (dt * dt);
    let uxx = (u[i_t][i_x + 1] - 2.0 * u[i_t][i_x] + u[i_t][i_x - 1]) / (dx * dx);
    utt - c * c * uxx
}

pub fn solve_wave_fdtd(
    u_prev: &[f64],
    u_curr: &[f64],
    dx: f64,
    dt: f64,
    c: f64,
    n_steps: usize,
) -> Vec<Vec<f64>> {
    let nx = u_curr.len();
    let r2 = (c * dt / dx).powi(2);
    assert!(r2 <= 1.0, "CFL violated: r²={:.4} > 1", r2);

    let mut history = vec![u_prev.to_vec(), u_curr.to_vec()];
    for step in 0..n_steps {
        let prev = &history[step];
        let curr = &history[step + 1];
        let mut next = vec![0.0_f64; nx];
        for i in 1..nx - 1 {
            next[i] = 2.0 * curr[i] - prev[i] + r2 * (curr[i + 1] - 2.0 * curr[i] + curr[i - 1]);
        }
        next[0] = next[1];
        next[nx - 1] = next[nx - 2];
        history.push(next);
    }
    history
}

pub fn green_1d(x: f64, t: f64, c: f64) -> f64 {
    let tau = x.abs() / c;
    if t >= tau {
        1.0 / (2.0 * c)
    } else {
        0.0
    }
}

pub fn green_3d(r: f64, t: f64, c: f64) -> f64 {
    if r < f64::EPSILON {
        return 0.0;
    }
    let arrival = r / c;
    let sigma = c * 1e-6;
    let delta_approx = (-0.5 * ((t - arrival) / sigma).powi(2)).exp() / (sigma * (2.0 * PI).sqrt());
    delta_approx / (4.0 * PI * r * c)
}

#[derive(Debug, Clone, PartialEq)]
pub enum PdeClass {
    Elliptic,
    Parabolic,
    Hyperbolic,
}

pub fn classify(a: f64, b: f64, c: f64) -> PdeClass {
    let d = b * b - 4.0 * a * c;
    if d < -f64::EPSILON {
        PdeClass::Elliptic
    } else if d > f64::EPSILON {
        PdeClass::Hyperbolic
    } else {
        PdeClass::Parabolic
    }
}

pub fn numerical_phase_speed(k: f64, c: f64, dx: f64, dt: f64) -> f64 {
    if k.abs() < f64::EPSILON {
        return c;
    }
    let r = c * dt / dx;
    let arg = (r * (k * dx / 2.0).sin()).clamp(-1.0, 1.0);
    (2.0 / (k * dt)) * arg.asin()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_classify_wave_equation_is_hyperbolic() {
        assert_eq!(classify(1.0, 0.0, -1.0), PdeClass::Hyperbolic);
    }

    #[test]
    fn test_classify_laplace_is_elliptic() {
        assert_eq!(classify(1.0, 0.0, 1.0), PdeClass::Elliptic);
    }

    #[test]
    fn test_classify_heat_is_parabolic() {
        assert_eq!(classify(1.0, 0.0, 0.0), PdeClass::Parabolic);
    }

    #[test]
    fn test_green_1d_is_causal() {
        let c = 1.0;
        assert_eq!(green_1d(2.0, 1.0, c), 0.0, "Wave hasn't arrived yet");
        assert!((green_1d(1.0, 2.0, c) - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_green_1d_at_wavefront() {
        let c = 2.0;
        let x = 4.0;
        let t = 2.0; // |x|/c = 2 = t
        assert!((green_1d(x, t, c) - 1.0 / (2.0 * c)).abs() < 1e-14);
    }

    #[test]
    fn test_wave_fdtd_stationary_solution() {
        let nx = 20;
        let u0 = vec![0.0_f64; nx];
        let u1 = vec![0.0_f64; nx];
        let grid = solve_wave_fdtd(&u0, &u1, 1.0, 0.1, 1.0, 10);
        assert!(
            grid.last().unwrap().iter().all(|&v| v.abs() < 1e-14),
            "Zero initial conditions must stay zero"
        );
    }

    #[test]
    fn test_wave_fdtd_energy_conservation() {
        let nx = 100;
        let dx = 1.0_f64;
        let c = 0.5_f64;
        let dt = 0.9 * dx / c; // CFL = 0.9 < 1
        let gaussian: Vec<f64> = (0..nx)
            .map(|i| (-(i as f64 - 50.0).powi(2) / 50.0).exp())
            .collect();
        let grid = solve_wave_fdtd(&gaussian, &gaussian, dx, dt, c, 40);
        let energy = |u_curr: &[f64], u_prev: &[f64]| {
            let mut e = 0.0;
            for i in 1..nx - 1 {
                let ut = (u_curr[i] - u_prev[i]) / dt;
                let ux = (u_curr[i + 1] - u_curr[i - 1]) / (2.0 * dx);
                e += ut * ut + c * c * ux * ux;
            }
            e
        };
        let e0 = energy(&grid[1], &grid[0]);
        let ef = energy(&grid[grid.len() - 1], &grid[grid.len() - 2]);
        assert!(
            (ef - e0).abs() / e0 < 0.05,
            "Energy drifted: {:.4}%",
            100.0 * (ef - e0) / e0
        );
    }

    #[test]
    fn test_numerical_phase_speed_k_zero_limit() {
        let c = 1.0_f64;
        let speed = numerical_phase_speed(1e-6, c, 0.1, 0.05);
        assert!(
            (speed - c).abs() < 1e-4,
            "Phase speed at k→0 should be c, got {}",
            speed
        );
    }

    #[test]
    fn test_dalembertian_of_plane_wave() {
        let c = 1.0_f64;
        let k = 0.5_f64;
        let omega = c * k;
        let dx = 0.05_f64;
        let dt = 0.025_f64;
        let nx = 30;
        let nt = 5;
        let u: Vec<Vec<f64>> = (0..nt + 2)
            .map(|it| {
                (0..nx + 2)
                    .map(|ix| {
                        let x = ix as f64 * dx;
                        let t = it as f64 * dt;
                        (k * x - omega * t).sin()
                    })
                    .collect()
            })
            .collect();
        let residual = dalembertian(&u, nt / 2 + 1, nx / 2 + 1, dt, dx, c);
        assert!(
            residual.abs() < 1e-3,
            "d'Alembertian of plane wave should be ~0, got {:.6}",
            residual
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pde.rs
