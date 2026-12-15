// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__impulse.rs bytes=13081 sha256=3f5c7200f15361813eae4278faded98779b9b90c080a199dd5c6a9bde53484da
//! --- yaml
//! title: impulse
//! file_name: impulse.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l010/impulse.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Summability & Transforms
//! substrate: Rust
//! version: 1
//! ---
//! # L010 Impulse — Force-Time Linear Impulse Integration
//!
//! Test 11: Compute force-time linear impulse over a stiff, highly unstable
//! differential dynamical system, asserting Adams-Bashforth stability constraints.
//!
//! Mathematical foundation:
//!   Impulse J = integral_{t0}^{t1} F(t) dt (changes momentum)
//!   Adams-Bashforth: y_{n+1} = y_n + h * sum_{k=0}^{s-1} b_k * f_{n-k}
//!   Stability requires eigenvalues of Jacobian * h in stability region.
//!
//! Tower bridges:
//!   down -> l002 (integration), l005 (derivatives)
//!   lateral -> l010/summ (summation primitives)
//!   up -> l049 (ODE flow), l097 (dynamical evolution)

// ============================================================================
// Adams-Bashforth Multistep Methods
// ============================================================================

/// Adams-Bashforth coefficients for different orders.
/// AB-1: b = [1]                          (Euler)
/// AB-2: b = [3/2, -1/2]
/// AB-3: b = [23/12, -16/12, 5/12]
/// AB-4: b = [55/24, -59/24, 37/24, -9/24]
pub fn adams_bashforth_coeffs(order: usize) -> Vec<f64> {
    match order {
        1 => vec![1.0],
        2 => vec![3.0 / 2.0, -1.0 / 2.0],
        3 => vec![23.0 / 12.0, -16.0 / 12.0, 5.0 / 12.0],
        4 => vec![55.0 / 24.0, -59.0 / 24.0, 37.0 / 24.0, -9.0 / 24.0],
        _ => vec![1.0], // Default to Euler
    }
}

/// Stability boundary for Adams-Bashforth methods (approximate).
/// Returns max |h * lambda| for stability (lambda = eigenvalue of Jacobian).
/// These are approximate values for negative real eigenvalues.
pub fn adams_bashforth_stability_boundary(order: usize) -> f64 {
    match order {
        1 => 2.0,  // Euler forward
        2 => 1.0,  // AB-2
        3 => 0.55, // AB-3
        4 => 0.3,  // AB-4
        _ => 0.5,
    }
}

/// Check if step size h satisfies stability for given eigenvalue lambda.
/// For stiff systems, lambda has large negative real part.
pub fn is_stable_step(h: f64, lambda: f64, order: usize) -> bool {
    let boundary = adams_bashforth_stability_boundary(order);
    (h * lambda).abs() < boundary
}

// ============================================================================
// Linear Impulse Computation
// ============================================================================

/// Compute impulse J = integral F(t) dt using adaptive integration.
/// Returns total impulse over [t0, t1].
///
/// Simpson's rule: sum boundary terms + weighted interior terms, then scale.
/// Interior weight: 4 for odd indices, 2 for even indices.
pub fn linear_impulse<F: Fn(f64) -> f64>(f: F, t0: f64, t1: f64, n_steps: usize) -> f64 {
    let h = (t1 - t0) / n_steps as f64;

    // Boundary terms + interior weighted sum via iterator fold
    let interior_sum: f64 = (1..n_steps)
        .map(|i| {
            let t = t0 + i as f64 * h;
            let weight = if i % 2 == 0 { 2.0 } else { 4.0 };
            weight * f(t)
        })
        .sum();

    (f(t0) + f(t1) + interior_sum) * h / 3.0
}

/// Force-time impulse with vector force F: R -> R^n.
///
/// Trapezoidal rule: boundary halved + interior summed, then scaled by h.
/// Algebraically: impulse_i = h * (0.5*(f0_i + f1_i) + sum_{k=1}^{n-1} f(t_k)_i)
pub fn vector_impulse<F: Fn(f64) -> Vec<f64>>(f: F, t0: f64, t1: f64, n_steps: usize) -> Vec<f64> {
    let h = (t1 - t0) / n_steps as f64;
    let f0 = f(t0);
    let f1 = f(t1);
    let dim = f0.len();

    // Boundary contribution: (f0 + f1) / 2 per dimension
    let boundary: Vec<f64> = f0
        .iter()
        .zip(f1.iter())
        .map(|(a, b)| (a + b) / 2.0)
        .collect();

    // Interior sum: fold over interior time samples, accumulating per dimension
    let interior: Vec<f64> = (1..n_steps)
        .map(|k| f(t0 + k as f64 * h))
        .fold(vec![0.0; dim], |acc, fk| {
            acc.iter().zip(fk.iter()).map(|(a, b)| a + b).collect()
        });

    // Total impulse: (boundary + interior) * h
    boundary
        .iter()
        .zip(interior.iter())
        .map(|(b, i)| (b + i) * h)
        .collect()
}

// ============================================================================
// Stiff System Solver with Stability Monitoring
// ============================================================================

/// A stiff linear ODE: dy/dt = A*y + g(t)
/// where A has eigenvalues with large negative real parts.
#[derive(Debug, Clone)]
pub struct StiffLinearODE {
    /// Matrix A (stored as vec of rows)
    pub a: Vec<Vec<f64>>,
    /// Forcing function g(t)
    pub dim: usize,
}

impl StiffLinearODE {
    /// Create a stiff 2x2 system with eigenvalues -100 and -1.
    /// This demonstrates the challenge: one fast mode, one slow mode.
    pub fn example_stiff_2x2() -> Self {
        // A = [[-100.5, 49.5], [49.5, -100.5]]
        // Eigenvalues: -51 and -150 (stiff ratio 150/51 ~ 3)
        // Actually let's make it simpler: diagonal with -100 and -0.1
        Self {
            a: vec![vec![-100.0, 0.0], vec![0.0, -0.1]],
            dim: 2,
        }
    }

    /// Multiply A * y
    pub fn apply(&self, y: &[f64]) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.a[i].iter().zip(y).map(|(a, y)| a * y).sum())
            .collect()
    }

    /// Eigenvalues for diagonal system (simple case)
    pub fn eigenvalues(&self) -> Vec<f64> {
        // For diagonal, eigenvalues are on diagonal
        (0..self.dim).map(|i| self.a[i][i]).collect()
    }

    /// Check stability for given step size h with AB method of given order
    pub fn check_stability(&self, h: f64, order: usize) -> (bool, f64) {
        let boundary = adams_bashforth_stability_boundary(order);
        let eigs = self.eigenvalues();

        // Find worst eigenvalue (largest |h*lambda|)
        let max_ratio = eigs.iter().map(|&l| (h * l).abs()).fold(0.0_f64, f64::max);

        (max_ratio < boundary, max_ratio)
    }
}

/// Solve stiff ODE with Adams-Bashforth, monitoring stability.
/// Returns (solution_history, stability_satisfied).
///
/// The integration is expressed as a fold over time steps, where each step
/// carries the state (y, history, f_history) forward via the Adams-Bashforth morphism.
pub fn solve_stiff_ab(
    ode: &StiffLinearODE,
    y0: &[f64],
    forcing: impl Fn(f64) -> Vec<f64>,
    t0: f64,
    t1: f64,
    h: f64,
    order: usize,
) -> (Vec<Vec<f64>>, bool) {
    let coeffs = adams_bashforth_coeffs(order);
    let (stable, _ratio) = ode.check_stability(h, order);
    let n_steps = ((t1 - t0) / h).ceil() as usize;
    let dim = ode.dim;

    /// State carried through the Adams-Bashforth integration fold.
    struct ABState {
        y: Vec<f64>,
        history: Vec<Vec<f64>>,
        f_history: Vec<Vec<f64>>,
    }

    let initial_state = ABState {
        y: y0.to_vec(),
        history: vec![y0.to_vec()],
        f_history: Vec::new(),
    };

    // Fold over time steps: each step advances state via Adams-Bashforth morphism
    let final_state = (0..n_steps).fold(initial_state, |state, step| {
        let t = t0 + step as f64 * h;

        // f(t, y) = A*y + g(t)
        let ay = ode.apply(&state.y);
        let g = forcing(t);
        let f_current: Vec<f64> = ay.iter().zip(&g).map(|(a, b)| a + b).collect();

        // Extend f_history with current f
        let mut f_history = state.f_history;
        f_history.push(f_current.clone());

        // Adams-Bashforth step: dy = sum_k b_k * f_{n-k}
        // For each coefficient, look back in f_history or use current f if unavailable
        let dy: Vec<f64> = coeffs
            .iter()
            .enumerate()
            .map(|(k, &b)| {
                let f_past = if step >= k {
                    &f_history[step - k]
                } else {
                    &f_current
                };
                f_past.iter().map(move |&fi| b * fi)
            })
            .fold(vec![0.0; dim], |acc, contrib| {
                acc.iter().zip(contrib).map(|(a, c)| a + c).collect()
            });

        // y_{n+1} = y_n + h * dy
        let y_next: Vec<f64> = state
            .y
            .iter()
            .zip(dy.iter())
            .map(|(yi, dyi)| yi + h * dyi)
            .collect();

        // Extend history
        let mut history = state.history;
        history.push(y_next.clone());

        ABState {
            y: y_next,
            history,
            f_history,
        }
    });

    (final_state.history, stable)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_impulse_constant_force() {
        // Constant force F=10 over [0,1]: J = 10
        let impulse = linear_impulse(|_| 10.0, 0.0, 1.0, 100);
        assert!((impulse - 10.0).abs() < 1e-6, "Impulse={}", impulse);
    }

    #[test]
    fn test_impulse_linear_force() {
        // F(t) = t over [0,2]: J = integral t dt = t^2/2 |_0^2 = 2
        let impulse = linear_impulse(|t| t, 0.0, 2.0, 100);
        assert!((impulse - 2.0).abs() < 1e-4, "Impulse={}", impulse);
    }

    #[test]
    fn test_ab_coefficients() {
        let ab2 = adams_bashforth_coeffs(2);
        assert!((ab2[0] - 1.5).abs() < 1e-10);
        assert!((ab2[1] + 0.5).abs() < 1e-10);
    }

    /// Test 11: Force-time linear impulse over stiff system
    /// with Adams-Bashforth stability constraint assertion.
    #[test]
    fn test_11_stiff_impulse_adams_bashforth() {
        let ode = StiffLinearODE::example_stiff_2x2();
        let eigs = ode.eigenvalues();

        // Fast eigenvalue: -100, slow: -0.1
        assert!(
            eigs.iter().any(|&e| e < -50.0),
            "Should have stiff eigenvalue"
        );
        assert!(
            eigs.iter().any(|&e| e > -1.0 && e < 0.0),
            "Should have slow eigenvalue"
        );

        // AB-4 stability boundary ~ 0.3
        // For lambda = -100, need h < 0.3/100 = 0.003
        let order = 4;
        let boundary = adams_bashforth_stability_boundary(order);

        // Test unstable step size
        let h_unstable = 0.01; // h*lambda = 0.01*100 = 1.0 > 0.3
        let (stable_bad, ratio_bad) = ode.check_stability(h_unstable, order);
        assert!(
            !stable_bad,
            "h=0.01 should be unstable, ratio={}",
            ratio_bad
        );

        // Test stable step size
        let h_stable = 0.002; // h*lambda = 0.002*100 = 0.2 < 0.3
        let (stable_good, ratio_good) = ode.check_stability(h_stable, order);
        assert!(
            stable_good,
            "h=0.002 should be stable, ratio={}",
            ratio_good
        );

        // Compute impulse with external forcing g(t) = [sin(t), cos(t)]
        let forcing = |t: f64| vec![t.sin(), t.cos()];
        let y0 = vec![1.0, 1.0];

        // Solve with stable step size
        let (history, stability_ok) = solve_stiff_ab(&ode, &y0, forcing, 0.0, 1.0, h_stable, order);

        assert!(
            stability_ok,
            "Test 11: Stability constraint should be satisfied"
        );

        // Compute impulse of the state trajectory (momentum change)
        // J = integral y(t) dt
        let impulse = vector_impulse(
            |t| {
                let idx = ((t / h_stable).round() as usize).min(history.len() - 1);
                history[idx].clone()
            },
            0.0,
            1.0,
            100,
        );

        // Impulse should be finite and bounded (system is dissipative)
        assert!(
            impulse.iter().all(|&j| j.abs() < 100.0),
            "Test 11: Impulse should be bounded for stable integration"
        );

        // Final state should decay toward equilibrium (stiff mode dies fast)
        let final_state = history.last().unwrap();
        assert!(
            final_state[0].abs() < 1.0,
            "Stiff component should decay: y[0]={}",
            final_state[0]
        );
    }

    #[test]
    fn test_stability_boundary_ordering() {
        // Higher order AB methods have smaller stability regions
        let b1 = adams_bashforth_stability_boundary(1);
        let b2 = adams_bashforth_stability_boundary(2);
        let b4 = adams_bashforth_stability_boundary(4);

        assert!(b1 > b2, "AB1 boundary > AB2 boundary");
        assert!(b2 > b4, "AB2 boundary > AB4 boundary");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__impulse.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__impulse.rs bytes=7649 sha256=0042947ab71d84c67a831207a69e385f14a956340f752330c187ccc53f26ecc9


pub fn adams_bashforth_coeffs(order: usize) -> Vec<f64> {
    match order {
        1 => vec![1.0],
        2 => vec![3.0 / 2.0, -1.0 / 2.0],
        3 => vec![23.0 / 12.0, -16.0 / 12.0, 5.0 / 12.0],
        4 => vec![55.0 / 24.0, -59.0 / 24.0, 37.0 / 24.0, -9.0 / 24.0],
        _ => vec![1.0], // Default to Euler
    }
}

pub fn adams_bashforth_stability_boundary(order: usize) -> f64 {
    match order {
        1 => 2.0,  // Euler forward
        2 => 1.0,  // AB-2
        3 => 0.55, // AB-3
        4 => 0.3,  // AB-4
        _ => 0.5,
    }
}

pub fn is_stable_step(h: f64, lambda: f64, order: usize) -> bool {
    let boundary = adams_bashforth_stability_boundary(order);
    (h * lambda).abs() < boundary
}

pub fn linear_impulse<F: Fn(f64) -> f64>(f: F, t0: f64, t1: f64, n_steps: usize) -> f64 {
    let h = (t1 - t0) / n_steps as f64;

    let interior_sum: f64 = (1..n_steps)
        .map(|i| {
            let t = t0 + i as f64 * h;
            let weight = if i % 2 == 0 { 2.0 } else { 4.0 };
            weight * f(t)
        })
        .sum();

    (f(t0) + f(t1) + interior_sum) * h / 3.0
}

pub fn vector_impulse<F: Fn(f64) -> Vec<f64>>(f: F, t0: f64, t1: f64, n_steps: usize) -> Vec<f64> {
    let h = (t1 - t0) / n_steps as f64;
    let f0 = f(t0);
    let f1 = f(t1);
    let dim = f0.len();

    let boundary: Vec<f64> = f0
        .iter()
        .zip(f1.iter())
        .map(|(a, b)| (a + b) / 2.0)
        .collect();

    let interior: Vec<f64> = (1..n_steps)
        .map(|k| f(t0 + k as f64 * h))
        .fold(vec![0.0; dim], |acc, fk| {
            acc.iter().zip(fk.iter()).map(|(a, b)| a + b).collect()
        });

    boundary
        .iter()
        .zip(interior.iter())
        .map(|(b, i)| (b + i) * h)
        .collect()
}

#[derive(Debug, Clone)]
pub struct StiffLinearODE {
    pub a: Vec<Vec<f64>>,
    pub dim: usize,
}

impl StiffLinearODE {
    pub fn example_stiff_2x2() -> Self {
        Self {
            a: vec![vec![-100.0, 0.0], vec![0.0, -0.1]],
            dim: 2,
        }
    }

    pub fn apply(&self, y: &[f64]) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.a[i].iter().zip(y).map(|(a, y)| a * y).sum())
            .collect()
    }

    pub fn eigenvalues(&self) -> Vec<f64> {
        (0..self.dim).map(|i| self.a[i][i]).collect()
    }

    pub fn check_stability(&self, h: f64, order: usize) -> (bool, f64) {
        let boundary = adams_bashforth_stability_boundary(order);
        let eigs = self.eigenvalues();

        let max_ratio = eigs.iter().map(|&l| (h * l).abs()).fold(0.0_f64, f64::max);

        (max_ratio < boundary, max_ratio)
    }
}

pub fn solve_stiff_ab(
    ode: &StiffLinearODE,
    y0: &[f64],
    forcing: impl Fn(f64) -> Vec<f64>,
    t0: f64,
    t1: f64,
    h: f64,
    order: usize,
) -> (Vec<Vec<f64>>, bool) {
    let coeffs = adams_bashforth_coeffs(order);
    let (stable, _ratio) = ode.check_stability(h, order);
    let n_steps = ((t1 - t0) / h).ceil() as usize;
    let dim = ode.dim;

    struct ABState {
        y: Vec<f64>,
        history: Vec<Vec<f64>>,
        f_history: Vec<Vec<f64>>,
    }

    let initial_state = ABState {
        y: y0.to_vec(),
        history: vec![y0.to_vec()],
        f_history: Vec::new(),
    };

    let final_state = (0..n_steps).fold(initial_state, |state, step| {
        let t = t0 + step as f64 * h;

        let ay = ode.apply(&state.y);
        let g = forcing(t);
        let f_current: Vec<f64> = ay.iter().zip(&g).map(|(a, b)| a + b).collect();

        let mut f_history = state.f_history;
        f_history.push(f_current.clone());

        let dy: Vec<f64> = coeffs
            .iter()
            .enumerate()
            .map(|(k, &b)| {
                let f_past = if step >= k {
                    &f_history[step - k]
                } else {
                    &f_current
                };
                f_past.iter().map(move |&fi| b * fi)
            })
            .fold(vec![0.0; dim], |acc, contrib| {
                acc.iter().zip(contrib).map(|(a, c)| a + c).collect()
            });

        let y_next: Vec<f64> = state
            .y
            .iter()
            .zip(dy.iter())
            .map(|(yi, dyi)| yi + h * dyi)
            .collect();

        let mut history = state.history;
        history.push(y_next.clone());

        ABState {
            y: y_next,
            history,
            f_history,
        }
    });

    (final_state.history, stable)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_impulse_constant_force() {
        let impulse = linear_impulse(|_| 10.0, 0.0, 1.0, 100);
        assert!((impulse - 10.0).abs() < 1e-6, "Impulse={}", impulse);
    }

    #[test]
    fn test_impulse_linear_force() {
        let impulse = linear_impulse(|t| t, 0.0, 2.0, 100);
        assert!((impulse - 2.0).abs() < 1e-4, "Impulse={}", impulse);
    }

    #[test]
    fn test_ab_coefficients() {
        let ab2 = adams_bashforth_coeffs(2);
        assert!((ab2[0] - 1.5).abs() < 1e-10);
        assert!((ab2[1] + 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_11_stiff_impulse_adams_bashforth() {
        let ode = StiffLinearODE::example_stiff_2x2();
        let eigs = ode.eigenvalues();

        assert!(
            eigs.iter().any(|&e| e < -50.0),
            "Should have stiff eigenvalue"
        );
        assert!(
            eigs.iter().any(|&e| e > -1.0 && e < 0.0),
            "Should have slow eigenvalue"
        );

        let order = 4;
        let boundary = adams_bashforth_stability_boundary(order);

        let h_unstable = 0.01; // h*lambda = 0.01*100 = 1.0 > 0.3
        let (stable_bad, ratio_bad) = ode.check_stability(h_unstable, order);
        assert!(
            !stable_bad,
            "h=0.01 should be unstable, ratio={}",
            ratio_bad
        );

        let h_stable = 0.002; // h*lambda = 0.002*100 = 0.2 < 0.3
        let (stable_good, ratio_good) = ode.check_stability(h_stable, order);
        assert!(
            stable_good,
            "h=0.002 should be stable, ratio={}",
            ratio_good
        );

        let forcing = |t: f64| vec![t.sin(), t.cos()];
        let y0 = vec![1.0, 1.0];

        let (history, stability_ok) = solve_stiff_ab(&ode, &y0, forcing, 0.0, 1.0, h_stable, order);

        assert!(
            stability_ok,
            "Test 11: Stability constraint should be satisfied"
        );

        let impulse = vector_impulse(
            |t| {
                let idx = ((t / h_stable).round() as usize).min(history.len() - 1);
                history[idx].clone()
            },
            0.0,
            1.0,
            100,
        );

        assert!(
            impulse.iter().all(|&j| j.abs() < 100.0),
            "Test 11: Impulse should be bounded for stable integration"
        );

        let final_state = history.last().unwrap();
        assert!(
            final_state[0].abs() < 1.0,
            "Stiff component should decay: y[0]={}",
            final_state[0]
        );
    }

    #[test]
    fn test_stability_boundary_ordering() {
        let b1 = adams_bashforth_stability_boundary(1);
        let b2 = adams_bashforth_stability_boundary(2);
        let b4 = adams_bashforth_stability_boundary(4);

        assert!(b1 > b2, "AB1 boundary > AB2 boundary");
        assert!(b2 > b4, "AB2 boundary > AB4 boundary");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__impulse.rs
