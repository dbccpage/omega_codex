// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__kkt.rs bytes=11957 sha256=ec5e0dcceb0a132be124648fd7d3f068f74366e24277811b9cbf619d5853315d
//! --- yaml
//! title: kkt
//! file_name: kkt.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l014/kkt.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Optimization
//! substrate: Rust
//! version: 1
//! ---
//! # L014 KKT — Karush-Kuhn-Tucker Conditions
//!
//! Test 15: Validate KKT conditions for maximizing a scalar functional
//! under nonlinear inequality constraints.
//!
//! Mathematical foundation:
//!   KKT conditions for max f(x) s.t. g_i(x) <= 0:
//!   1. Stationarity:     nabla f + sum_i mu_i * nabla g_i = 0
//!   2. Primal feasibility:  g_i(x) <= 0
//!   3. Dual feasibility:    mu_i >= 0
//!   4. Complementary slackness: mu_i * g_i(x) = 0
//!
//! Tower bridges:
//!   down -> l005 (gradients), l011 (multivariable calculus)
//!   lateral -> l014/opt (gradient descent), l014_2 (Lagrange)
//!   up -> l052 (convex analysis)

// ============================================================================
// KKT Condition Checking
// ============================================================================

/// KKT conditions result.
#[derive(Debug, Clone)]
pub struct KktResult {
    pub stationarity_residual: f64,
    pub primal_feasibility: bool,
    pub dual_feasibility: bool,
    pub complementary_slackness_residual: f64,
    pub is_satisfied: bool,
}

/// Check KKT conditions at a point x with multipliers mu.
/// f: objective (to maximize)
/// g: vector of constraint functions g_i(x) <= 0
/// grad_f: gradient of f
/// grad_g: gradients of each g_i
pub fn check_kkt(
    x: &[f64],
    mu: &[f64],
    f: impl Fn(&[f64]) -> f64,
    g: impl Fn(&[f64]) -> Vec<f64>,
    grad_f: impl Fn(&[f64]) -> Vec<f64>,
    grad_g: impl Fn(&[f64]) -> Vec<Vec<f64>>,
    tol: f64,
) -> KktResult {
    let _fx = f(x);
    let gx = g(x);
    let grad_fx = grad_f(x);
    let grad_gx = grad_g(x);

    let n = x.len();
    let m = mu.len();

    assert_eq!(
        gx.len(),
        m,
        "Number of constraints must match number of multipliers"
    );
    assert_eq!(
        grad_gx.len(),
        m,
        "Number of gradient vectors must match constraints"
    );

    // 1. Stationarity: nabla L = nabla f - sum mu_i * nabla g_i = 0
    // Convention: for maximization of f subject to g_i(x) <= 0,
    // L = f - sum mu_i g_i, so stationarity is nabla f - sum mu_i nabla g_i = 0.
    let mut stat_vec = grad_fx.clone();
    for (i, &mui) in mu.iter().enumerate() {
        for j in 0..n {
            stat_vec[j] -= mui * grad_gx[i][j];
        }
    }
    let stationarity_residual: f64 = stat_vec.iter().map(|s| s * s).sum::<f64>().sqrt();

    // 2. Primal feasibility: g_i(x) <= 0
    let primal_feasibility = gx.iter().all(|&gi| gi <= tol);

    // 3. Dual feasibility: mu_i >= 0
    let dual_feasibility = mu.iter().all(|&mui| mui >= -tol);

    // 4. Complementary slackness: mu_i * g_i(x) = 0
    let cs_residual: f64 = mu.iter().zip(&gx).map(|(&mui, &gi)| (mui * gi).abs()).sum();

    let is_satisfied =
        stationarity_residual < tol && primal_feasibility && dual_feasibility && cs_residual < tol;

    KktResult {
        stationarity_residual,
        primal_feasibility,
        dual_feasibility,
        complementary_slackness_residual: cs_residual,
        is_satisfied,
    }
}

// ============================================================================
// Numerical Gradient Computation
// ============================================================================

/// Compute gradient of scalar function numerically.
pub fn numerical_gradient<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> Vec<f64> {
    let n = x.len();
    (0..n)
        .map(|i| {
            let mut xp = x.to_vec();
            let mut xm = x.to_vec();
            xp[i] += h;
            xm[i] -= h;
            (f(&xp) - f(&xm)) / (2.0 * h)
        })
        .collect()
}

/// Compute gradients of vector-valued function.
pub fn numerical_jacobian<F: Fn(&[f64]) -> Vec<f64>>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let fx = f(x);
    let m = fx.len();
    let n = x.len();

    (0..m)
        .map(|j| {
            (0..n)
                .map(|i| {
                    let mut xp = x.to_vec();
                    let mut xm = x.to_vec();
                    xp[i] += h;
                    xm[i] -= h;
                    let fp = f(&xp);
                    let fm = f(&xm);
                    (fp[j] - fm[j]) / (2.0 * h)
                })
                .collect()
        })
        .collect()
}

// ============================================================================
// Example Optimization Problems
// ============================================================================

/// Example 1: Maximize f(x,y) = x + y subject to x^2 + y^2 <= 1
/// Solution: (1/sqrt(2), 1/sqrt(2)) with mu = sqrt(2)
pub mod example_circle {

    pub fn objective(x: &[f64]) -> f64 {
        x[0] + x[1]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![x[0] * x[0] + x[1] * x[1] - 1.0] // x^2 + y^2 - 1 <= 0
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        let s = 1.0 / 2.0_f64.sqrt();
        (vec![s, s], vec![1.0 / 2.0_f64.sqrt()]) // (x*, mu*)
    }
}

/// Example 2: Maximize f(x,y) = -x^2 - y^2 subject to x + y >= 1
/// This is equivalent to minimizing x^2 + y^2 s.t. -(x+y) + 1 <= 0
/// Solution: (0.5, 0.5) with mu = 1
pub mod example_linear_constraint {

    pub fn objective(x: &[f64]) -> f64 {
        -x[0] * x[0] - x[1] * x[1]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![1.0 - x[0] - x[1]] // 1 - x - y <= 0  (i.e., x + y >= 1)
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        (vec![0.5, 0.5], vec![1.0])
    }
}

/// Example 3: Maximize f(x,y,z) = x*y*z subject to x + y + z <= 3, x,y,z >= 0
/// Solution: (1, 1, 1) with mu = [1, 0, 0, 0] (only sum constraint active)
pub mod example_box {

    pub fn objective(x: &[f64]) -> f64 {
        x[0] * x[1] * x[2]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![
            x[0] + x[1] + x[2] - 3.0, // sum <= 3
            -x[0],                    // x >= 0
            -x[1],                    // y >= 0
            -x[2],                    // z >= 0
        ]
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        (vec![1.0, 1.0, 1.0], vec![1.0, 0.0, 0.0, 0.0])
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_numerical_gradient() {
        let f = |x: &[f64]| x[0] * x[0] + x[1] * x[1];
        let grad = numerical_gradient(f, &[1.0, 2.0], 1e-6);

        assert!(
            (grad[0] - 2.0).abs() < 1e-4,
            "df/dx = {}, expected 2",
            grad[0]
        );
        assert!(
            (grad[1] - 4.0).abs() < 1e-4,
            "df/dy = {}, expected 4",
            grad[1]
        );
    }

    /// Test 15: Validate KKT conditions for circle-constrained maximization
    #[test]
    fn test_15_kkt_circle_constraint() {
        use example_circle::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(
            kkt.stationarity_residual < 1e-3,
            "Test 15: Stationarity violated, residual = {}",
            kkt.stationarity_residual
        );
        assert!(
            kkt.primal_feasibility,
            "Test 15: Primal feasibility violated"
        );
        assert!(kkt.dual_feasibility, "Test 15: Dual feasibility violated");
        assert!(
            kkt.complementary_slackness_residual < 1e-3,
            "Test 15: Complementary slackness violated, residual = {}",
            kkt.complementary_slackness_residual
        );
        assert!(
            kkt.is_satisfied,
            "Test 15 FAILED: KKT conditions not satisfied at optimal point"
        );

        // Verify the optimal value
        let f_opt = objective(&x_opt);
        assert!(
            (f_opt - 2.0_f64.sqrt()).abs() < 1e-4,
            "Optimal value should be sqrt(2), got {}",
            f_opt
        );
    }

    #[test]
    fn test_kkt_linear_constraint() {
        use example_linear_constraint::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(kkt.is_satisfied, "KKT should be satisfied at (0.5, 0.5)");
    }

    #[test]
    fn test_kkt_infeasible_point() {
        use example_circle::*;

        // Try a point outside the constraint
        let x_bad = vec![2.0, 0.0]; // x^2 + y^2 = 4 > 1
        let mu = vec![1.0];
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(&x_bad, &mu, objective, constraints, grad_f, grad_g, 1e-4);

        assert!(
            !kkt.primal_feasibility,
            "Point outside constraint should be primal infeasible"
        );
        assert!(
            !kkt.is_satisfied,
            "KKT should not be satisfied at infeasible point"
        );
    }

    #[test]
    fn test_kkt_negative_multiplier() {
        use example_circle::*;

        let (x_opt, _) = optimal_point();
        let mu_bad = vec![-1.0]; // Negative multiplier
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_bad,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(
            !kkt.dual_feasibility,
            "Negative multiplier should be dual infeasible"
        );
    }

    #[test]
    fn test_kkt_box_constraint() {
        use example_box::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-3,
        );

        // At (1,1,1): sum constraint is active, others are not
        let g = constraints(&x_opt);
        assert!((g[0]).abs() < 1e-10, "Sum constraint should be active");
        assert!(
            g[1] < 0.0 && g[2] < 0.0 && g[3] < 0.0,
            "Other constraints inactive"
        );

        // Complementary slackness: mu * g = 0
        // mu[0] * g[0] = 1 * 0 = 0 (OK)
        // mu[1] * g[1] = 0 * (-1) = 0 (OK)
        assert!(
            kkt.complementary_slackness_residual < 1e-2,
            "CS residual = {}",
            kkt.complementary_slackness_residual
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__kkt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kkt.rs bytes=8762 sha256=b2e3378de7d5e8b9287a243c530be991fb6db6f960cc31ce9d9d04fa764f3a8c


#[derive(Debug, Clone)]
pub struct KktResult {
    pub stationarity_residual: f64,
    pub primal_feasibility: bool,
    pub dual_feasibility: bool,
    pub complementary_slackness_residual: f64,
    pub is_satisfied: bool,
}

pub fn check_kkt(
    x: &[f64],
    mu: &[f64],
    f: impl Fn(&[f64]) -> f64,
    g: impl Fn(&[f64]) -> Vec<f64>,
    grad_f: impl Fn(&[f64]) -> Vec<f64>,
    grad_g: impl Fn(&[f64]) -> Vec<Vec<f64>>,
    tol: f64,
) -> KktResult {
    let _fx = f(x);
    let gx = g(x);
    let grad_fx = grad_f(x);
    let grad_gx = grad_g(x);

    let n = x.len();
    let m = mu.len();

    assert_eq!(
        gx.len(),
        m,
        "Number of constraints must match number of multipliers"
    );
    assert_eq!(
        grad_gx.len(),
        m,
        "Number of gradient vectors must match constraints"
    );

    let mut stat_vec = grad_fx.clone();
    for (i, &mui) in mu.iter().enumerate() {
        for j in 0..n {
            stat_vec[j] -= mui * grad_gx[i][j];
        }
    }
    let stationarity_residual: f64 = stat_vec.iter().map(|s| s * s).sum::<f64>().sqrt();

    let primal_feasibility = gx.iter().all(|&gi| gi <= tol);

    let dual_feasibility = mu.iter().all(|&mui| mui >= -tol);

    let cs_residual: f64 = mu.iter().zip(&gx).map(|(&mui, &gi)| (mui * gi).abs()).sum();

    let is_satisfied =
        stationarity_residual < tol && primal_feasibility && dual_feasibility && cs_residual < tol;

    KktResult {
        stationarity_residual,
        primal_feasibility,
        dual_feasibility,
        complementary_slackness_residual: cs_residual,
        is_satisfied,
    }
}

pub fn numerical_gradient<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> Vec<f64> {
    let n = x.len();
    (0..n)
        .map(|i| {
            let mut xp = x.to_vec();
            let mut xm = x.to_vec();
            xp[i] += h;
            xm[i] -= h;
            (f(&xp) - f(&xm)) / (2.0 * h)
        })
        .collect()
}

pub fn numerical_jacobian<F: Fn(&[f64]) -> Vec<f64>>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let fx = f(x);
    let m = fx.len();
    let n = x.len();

    (0..m)
        .map(|j| {
            (0..n)
                .map(|i| {
                    let mut xp = x.to_vec();
                    let mut xm = x.to_vec();
                    xp[i] += h;
                    xm[i] -= h;
                    let fp = f(&xp);
                    let fm = f(&xm);
                    (fp[j] - fm[j]) / (2.0 * h)
                })
                .collect()
        })
        .collect()
}

pub mod example_circle {

    pub fn objective(x: &[f64]) -> f64 {
        x[0] + x[1]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![x[0] * x[0] + x[1] * x[1] - 1.0] // x^2 + y^2 - 1 <= 0
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        let s = 1.0 / 2.0_f64.sqrt();
        (vec![s, s], vec![1.0 / 2.0_f64.sqrt()]) // (x*, mu*)
    }
}

pub mod example_linear_constraint {

    pub fn objective(x: &[f64]) -> f64 {
        -x[0] * x[0] - x[1] * x[1]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![1.0 - x[0] - x[1]] // 1 - x - y <= 0  (i.e., x + y >= 1)
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        (vec![0.5, 0.5], vec![1.0])
    }
}

pub mod example_box {

    pub fn objective(x: &[f64]) -> f64 {
        x[0] * x[1] * x[2]
    }

    pub fn constraints(x: &[f64]) -> Vec<f64> {
        vec![
            x[0] + x[1] + x[2] - 3.0, // sum <= 3
            -x[0],                    // x >= 0
            -x[1],                    // y >= 0
            -x[2],                    // z >= 0
        ]
    }

    pub fn optimal_point() -> (Vec<f64>, Vec<f64>) {
        (vec![1.0, 1.0, 1.0], vec![1.0, 0.0, 0.0, 0.0])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_numerical_gradient() {
        let f = |x: &[f64]| x[0] * x[0] + x[1] * x[1];
        let grad = numerical_gradient(f, &[1.0, 2.0], 1e-6);

        assert!(
            (grad[0] - 2.0).abs() < 1e-4,
            "df/dx = {}, expected 2",
            grad[0]
        );
        assert!(
            (grad[1] - 4.0).abs() < 1e-4,
            "df/dy = {}, expected 4",
            grad[1]
        );
    }

    #[test]
    fn test_15_kkt_circle_constraint() {
        use example_circle::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(
            kkt.stationarity_residual < 1e-3,
            "Test 15: Stationarity violated, residual = {}",
            kkt.stationarity_residual
        );
        assert!(
            kkt.primal_feasibility,
            "Test 15: Primal feasibility violated"
        );
        assert!(kkt.dual_feasibility, "Test 15: Dual feasibility violated");
        assert!(
            kkt.complementary_slackness_residual < 1e-3,
            "Test 15: Complementary slackness violated, residual = {}",
            kkt.complementary_slackness_residual
        );
        assert!(
            kkt.is_satisfied,
            "Test 15 FAILED: KKT conditions not satisfied at optimal point"
        );

        let f_opt = objective(&x_opt);
        assert!(
            (f_opt - 2.0_f64.sqrt()).abs() < 1e-4,
            "Optimal value should be sqrt(2), got {}",
            f_opt
        );
    }

    #[test]
    fn test_kkt_linear_constraint() {
        use example_linear_constraint::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(kkt.is_satisfied, "KKT should be satisfied at (0.5, 0.5)");
    }

    #[test]
    fn test_kkt_infeasible_point() {
        use example_circle::*;

        let x_bad = vec![2.0, 0.0]; // x^2 + y^2 = 4 > 1
        let mu = vec![1.0];
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(&x_bad, &mu, objective, constraints, grad_f, grad_g, 1e-4);

        assert!(
            !kkt.primal_feasibility,
            "Point outside constraint should be primal infeasible"
        );
        assert!(
            !kkt.is_satisfied,
            "KKT should not be satisfied at infeasible point"
        );
    }

    #[test]
    fn test_kkt_negative_multiplier() {
        use example_circle::*;

        let (x_opt, _) = optimal_point();
        let mu_bad = vec![-1.0]; // Negative multiplier
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_bad,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-4,
        );

        assert!(
            !kkt.dual_feasibility,
            "Negative multiplier should be dual infeasible"
        );
    }

    #[test]
    fn test_kkt_box_constraint() {
        use example_box::*;

        let (x_opt, mu_opt) = optimal_point();
        let h = 1e-6;

        let grad_f = |x: &[f64]| numerical_gradient(objective, x, h);
        let grad_g = |x: &[f64]| numerical_jacobian(constraints, x, h);

        let kkt = check_kkt(
            &x_opt,
            &mu_opt,
            objective,
            constraints,
            grad_f,
            grad_g,
            1e-3,
        );

        let g = constraints(&x_opt);
        assert!((g[0]).abs() < 1e-10, "Sum constraint should be active");
        assert!(
            g[1] < 0.0 && g[2] < 0.0 && g[3] < 0.0,
            "Other constraints inactive"
        );

        assert!(
            kkt.complementary_slackness_residual < 1e-2,
            "CS residual = {}",
            kkt.complementary_slackness_residual
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kkt.rs
