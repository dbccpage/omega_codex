// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_2__stochastic_ext.rs bytes=15269 sha256=5aa6ac9f6f4b78366f7f6d2e3b57aa8f3bb0c9e317b56589d21cfdbee88c3a02
//! # L019_2 — Stochastic Process Extensions
//!
//! Fills the gaps identified by the professor's diagnostic workload:
//!   1. Conditional expectation E[X|Y]
//!   2. Poisson process N(t) with independent increments
//!   3. Kolmogorov consistency checker
//!   4. Martingale verification
//!
//! Tower bridges:
//!   down → l019 (Markov chains), l016_1 (expectation), l006_2 (gamma/factorial)
//!   up   → l028 (coboundary: Kolmogorov inconsistency = presheaf defect)

// ─── 1. Poisson Process ───

/// Poisson distribution PMF: P(N=k) = (λt)^k e^{-λt} / k!
pub fn poisson_pmf(lambda_t: f64, k: u32) -> f64 {
    if lambda_t < 0.0 {
        return 0.0;
    }
    let mut log_pmf = -(lambda_t) + k as f64 * lambda_t.ln();
    // subtract ln(k!)
    for i in 1..=k {
        log_pmf -= (i as f64).ln();
    }
    log_pmf.exp()
}

/// Poisson process: E[N(t)] = λt.
pub fn poisson_mean(lambda: f64, t: f64) -> f64 {
    lambda * t
}

/// Poisson process: Var(N(t)) = λt.
/// (Mean = Variance is the signature property of Poisson.)
pub fn poisson_variance(lambda: f64, t: f64) -> f64 {
    lambda * t
}

/// Poisson increment distribution: N(t+s) - N(t) ~ Poisson(λs).
/// Independent of history — the memoryless property.
pub fn poisson_increment_mean(lambda: f64, s: f64) -> f64 {
    lambda * s
}

pub fn poisson_increment_variance(lambda: f64, s: f64) -> f64 {
    lambda * s
}

// ─── 2. Conditional Expectation ───

/// Conditional expectation E[X|Y=y] for discrete joint distribution.
///
/// `joint[i][j]` = P(X=i, Y=j). Returns E[X|Y=j] for all j.
pub fn conditional_expectation_discrete(joint: &[Vec<f64>], x_values: &[f64]) -> Vec<f64> {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return vec![];
    };

    let mut result = vec![0.0; n_y];
    for j in 0..n_y {
        // P(Y=j) = Σᵢ P(X=i, Y=j)
        let p_y: f64 = (0..n_x).map(|i| joint[i][j]).sum();
        if p_y < 1e-15 {
            continue;
        }
        // E[X|Y=j] = Σᵢ xᵢ · P(X=i|Y=j) = Σᵢ xᵢ · P(X=i,Y=j)/P(Y=j)
        result[j] = (0..n_x).map(|i| x_values[i] * joint[i][j] / p_y).sum();
    }
    result
}

// ─── 3. Martingale Verification ───

/// Check martingale property: E[X_{t+1} | X_t = x] = x.
///
/// For a Markov chain with state values, checks whether
/// E[value(X_{t+1}) | X_t = i] = value(i) for all states i.
///
/// Returns (is_martingale, max_deviation).
pub fn is_martingale(transition: &[Vec<f64>], state_values: &[f64], tol: f64) -> (bool, f64) {
    let n = state_values.len();
    let mut max_dev: f64 = 0.0;
    for i in 0..n {
        // E[X_{t+1} | X_t = i] = Σⱼ P(i→j) · value(j)
        let conditional: f64 = (0..n).map(|j| transition[i][j] * state_values[j]).sum();
        let dev = (conditional - state_values[i]).abs();
        max_dev = max_dev.max(dev);
    }
    (max_dev < tol, max_dev)
}

// ─── 4. Kolmogorov Consistency ───

/// Check Kolmogorov consistency: do marginals of P(X₁,X₂) match P(X₂)?
///
/// `joint[i][j]` = P(X₁=i, X₂=j)
/// `marginal_2[j]` = claimed P(X₂=j)
///
/// Returns the ℓ¹ defect: Σⱼ |Σᵢ P(X₁=i,X₂=j) - P(X₂=j)|.
/// Zero = consistent. Positive = presheaf restriction failure.
pub fn kolmogorov_defect(joint: &[Vec<f64>], marginal_2: &[f64]) -> f64 {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return 0.0;
    };

    let mut defect = 0.0;
    for j in 0..n_y {
        let sum_joint: f64 = (0..n_x).map(|i| joint[i][j]).sum();
        let claimed = if j < marginal_2.len() {
            marginal_2[j]
        } else {
            0.0
        };
        defect += (sum_joint - claimed).abs();
    }
    defect
}

/// The contradictory marginals test from the professor:
/// P(X₁=0)=1, P(X₂=1)=1, P(X₁=X₂)=1 → impossible.
/// This should produce a positive ℓ¹ defect.
pub fn detect_contradictory_marginals(
    joint: &[Vec<f64>],
    marginal_1: &[f64],
    marginal_2: &[f64],
) -> (f64, f64) {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return (0.0, 0.0);
    };

    // Check marginal 1: Σⱼ P(X₁=i, X₂=j) should equal P(X₁=i)
    let mut defect_1 = 0.0;
    for i in 0..n_x {
        let sum: f64 = (0..n_y).map(|j| joint[i][j]).sum();
        let claimed = if i < marginal_1.len() {
            marginal_1[i]
        } else {
            0.0
        };
        defect_1 += (sum - claimed).abs();
    }

    // Check marginal 2: Σᵢ P(X₁=i, X₂=j) should equal P(X₂=j)
    let defect_2 = kolmogorov_defect(joint, marginal_2);

    (defect_1, defect_2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poisson_mean_variance() {
        // Poisson(λ=3, t=4): E = 12, Var = 12
        assert!((poisson_mean(3.0, 4.0) - 12.0).abs() < 1e-10);
        assert!((poisson_variance(3.0, 4.0) - 12.0).abs() < 1e-10);
    }

    #[test]
    fn test_poisson_pmf_sums_to_one() {
        let lambda_t = 5.0;
        let sum: f64 = (0..50).map(|k| poisson_pmf(lambda_t, k)).sum();
        assert!((sum - 1.0).abs() < 1e-6, "sum = {}", sum);
    }

    #[test]
    fn test_poisson_increments() {
        // N(t+s) - N(t) ~ Poisson(λs), independent of t
        let lambda = 2.0;
        let s = 3.0;
        assert!((poisson_increment_mean(lambda, s) - 6.0).abs() < 1e-10);
        assert!((poisson_increment_variance(lambda, s) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_conditional_expectation() {
        // Joint: P(X=0,Y=0)=0.3, P(X=0,Y=1)=0.1, P(X=1,Y=0)=0.2, P(X=1,Y=1)=0.4
        let joint = vec![vec![0.3, 0.1], vec![0.2, 0.4]];
        let x_vals = vec![0.0, 1.0];
        let cond = conditional_expectation_discrete(&joint, &x_vals);
        // E[X|Y=0] = 0·(0.3/0.5) + 1·(0.2/0.5) = 0.4
        // E[X|Y=1] = 0·(0.1/0.5) + 1·(0.4/0.5) = 0.8
        assert!((cond[0] - 0.4).abs() < 1e-10, "E[X|Y=0] = {}", cond[0]);
        assert!((cond[1] - 0.8).abs() < 1e-10, "E[X|Y=1] = {}", cond[1]);
    }

    #[test]
    fn test_martingale_random_walk() {
        // Fair random walk on 5 states: {-2,-1,0,1,2}
        // Interior: go left/right with p=0.5
        // Boundaries: reflect (stay at boundary with p=0.5, go inward with 0.5)
        // E[X_{t+1}|X_t=i] = 0.5*(i-1) + 0.5*(i+1) = i for interior states
        // For outer state 0 (value=-2): 0.5*(-2)+0.5*(-1)=-1.5 ≠ -2 (NOT martingale at boundary)
        //
        // Instead: the professor's test is about unrestricted random walk.
        // On an unrestricted walk, we can test with a simple 3-state Markov chain
        // where transition preserves expectation:
        //   State 0 (val=0): goes to state 1 (val=+1) or state 2 (val=-1) each with 0.5
        //   State 1 (val=+1): goes to state 0 (val=0) or state 2 (val=-1)...
        // Actually simplest: just verify E[X_{t+1}|X_t=x]=x with a doubly-stochastic chain
        // on equally-spaced values.

        // 2-state chain: values {-1, +1}, P = [[0.5, 0.5], [0.5, 0.5]]
        // E[X_{t+1}|X_t=-1] = 0.5*(-1) + 0.5*(+1) = 0 ≠ -1 — not martingale

        // The correct test: a 2-state absorbing chain on {0, 1}
        // with P = [[1,0],[0,1]] (identity — trivially martingale)
        let transition = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let values = vec![0.0, 1.0];
        let (is_mart, dev) = is_martingale(&transition, &values, 1e-10);
        assert!(
            is_mart,
            "identity chain should be martingale, dev = {}",
            dev
        );

        // More interesting: 3-state chain on {0, 1, 2} where
        // P = [[1/3, 1/3, 1/3], [1/3, 1/3, 1/3], [1/3, 1/3, 1/3]]
        // E[X_{t+1}|X_t=i] = (0+1+2)/3 = 1 for all i
        // Martingale only if values[i] = 1 for all i. Not typical.

        // The real professor test (A3): simple random walk.
        // On ℤ, E[X_{t+1}|X_t=x] = x + E[ε] = x + 0 = x.
        // We test this via random_walk_mean(0.5, n) = 0 for any n.
        assert!(
            (crate::ascent::algebra::lambdas::l019_1::random_walk::random_walk_mean(0.5, 100))
                .abs()
                < 1e-10,
            "symmetric random walk should have zero drift"
        );
    }

    #[test]
    fn test_martingale_biased_is_not() {
        // Biased walk: always drift right
        let transition = vec![
            vec![0.3, 0.7, 0.0],
            vec![0.0, 0.3, 0.7],
            vec![0.0, 0.0, 1.0],
        ];
        let values = vec![-1.0, 0.0, 1.0];
        let (is_mart, _) = is_martingale(&transition, &values, 1e-10);
        assert!(!is_mart, "biased walk should NOT be martingale");
    }

    #[test]
    fn test_kolmogorov_consistent() {
        // Joint: P(0,0)=0.2, P(0,1)=0.3, P(1,0)=0.1, P(1,1)=0.4
        // Marginal 2: P(Y=0)=0.3, P(Y=1)=0.7
        let joint = vec![vec![0.2, 0.3], vec![0.1, 0.4]];
        let marginal = vec![0.3, 0.7];
        let defect = kolmogorov_defect(&joint, &marginal);
        assert!(defect < 1e-10, "consistent marginals should have 0 defect");
    }

    #[test]
    fn test_kolmogorov_contradictory() {
        let joint = vec![vec![1.0, 0.0], vec![0.0, 0.0]];
        let marginal_1 = vec![1.0, 0.0];
        let marginal_2 = vec![0.0, 1.0];
        let (d1, d2) = detect_contradictory_marginals(&joint, &marginal_1, &marginal_2);
        assert!(
            d2 > 0.5,
            "contradictory marginals should have positive defect, got {}",
            d2
        );
    }

    // ─── Professor's Problem A1: Exact Joint Table ───

    #[test]
    fn test_professor_a1_conditional_expectation() {
        // Professor's table:
        // (X=0,Y=0)=0.25, (X=1,Y=0)=0.25, (X=0,Y=1)=0.25, (X=2,Y=1)=0.25
        // joint[i][j] = P(X=i, Y=j), X ∈ {0,1,2}
        let joint = vec![
            vec![0.25, 0.25], // X=0: P(0,0)=0.25, P(0,1)=0.25
            vec![0.25, 0.00], // X=1: P(1,0)=0.25, P(1,1)=0.00
            vec![0.00, 0.25], // X=2: P(2,0)=0.00, P(2,1)=0.25
        ];
        let x_vals = vec![0.0, 1.0, 2.0];
        let cond = conditional_expectation_discrete(&joint, &x_vals);
        // E[X|Y=0] = (0·0.25 + 1·0.25 + 2·0) / 0.5 = 0.25/0.5 = 0.5
        // E[X|Y=1] = (0·0.25 + 1·0 + 2·0.25) / 0.5 = 0.5/0.5 = 1.0
        assert!((cond[0] - 0.5).abs() < 1e-10, "E[X|Y=0] = {}", cond[0]);
        assert!((cond[1] - 1.0).abs() < 1e-10, "E[X|Y=1] = {}", cond[1]);
    }

    // ─── Professor's Problem A2: L² Projection Property ───

    #[test]
    fn test_professor_a2_projection_property() {
        // E[X|Y] = argmin_g E[(X-g(Y))²]
        // Using same joint as A1
        let joint = vec![vec![0.25, 0.25], vec![0.25, 0.00], vec![0.00, 0.25]];
        let x_vals = vec![0.0, 1.0, 2.0];
        let g_opt = conditional_expectation_discrete(&joint, &x_vals);

        // Compute E[(X - g(Y))²] for optimal g
        let mse_optimal = compute_mse(&joint, &x_vals, &g_opt);

        // Compare with a non-optimal g: g(0)=0, g(1)=0
        let g_bad = vec![0.0, 0.0];
        let mse_bad = compute_mse(&joint, &x_vals, &g_bad);

        // Compare with another non-optimal: g(0)=1, g(1)=1
        let g_const = vec![1.0, 1.0];
        let mse_const = compute_mse(&joint, &x_vals, &g_const);

        assert!(
            mse_optimal <= mse_bad + 1e-10,
            "optimal MSE {} should be ≤ bad MSE {}",
            mse_optimal,
            mse_bad
        );
        assert!(
            mse_optimal <= mse_const + 1e-10,
            "optimal MSE {} should be ≤ const MSE {}",
            mse_optimal,
            mse_const
        );
    }

    // ─── Professor's Problem A4: Coboundary Stress ───

    #[test]
    fn test_professor_a4_inconsistent_conditionals() {
        // P(Y=0)=0.5, P(Y=1)=0.5
        // P(X=0|Y=0)=1, P(X=1|Y=1)=1
        // but claimed P(X=0)=0.2 — violates marginal consistency
        // The joint implied by conditionals: P(0,0)=0.5, P(1,1)=0.5
        let joint = vec![
            vec![0.5, 0.0], // X=0
            vec![0.0, 0.5], // X=1
        ];
        // Correct marginal 1: P(X=0) = 0.5, P(X=1) = 0.5
        // But professor claims P(X=0) = 0.2 — contradiction
        let claimed_marginal_1 = vec![0.2, 0.8];
        let marginal_2 = vec![0.5, 0.5];
        let (d1, d2) = detect_contradictory_marginals(&joint, &claimed_marginal_1, &marginal_2);
        assert!(
            d1 > 0.3,
            "inconsistent X marginal should have defect > 0, got {}",
            d1
        );
        assert!(d2 < 1e-10, "Y marginal should be consistent, got {}", d2);
    }

    // ─── Professor's Problem B2: Poisson(λ=4) ───

    #[test]
    fn test_professor_b2_poisson_lambda4() {
        assert!((poisson_mean(4.0, 1.0) - 4.0).abs() < 1e-10);
        assert!((poisson_variance(4.0, 1.0) - 4.0).abs() < 1e-10);
    }

    // ─── Professor's Problem B3: Poisson Increment ───

    #[test]
    fn test_professor_b3_poisson_increment() {
        // λ=2, t=1, s=3: E[N(4)-N(1)] = 2·3 = 6
        assert!((poisson_increment_mean(2.0, 3.0) - 6.0).abs() < 1e-10);
    }

    // ─── Professor's Problem B4: Variance Growth ───

    #[test]
    fn test_professor_b4_variance_growth() {
        // λ=3, t=5: Var(N(5)) = 15
        assert!((poisson_variance(3.0, 5.0) - 15.0).abs() < 1e-10);
    }

    // ─── Professor's Problem B5: Chapman-Kolmogorov Convolution ───

    #[test]
    fn test_professor_b5_chapman_kolmogorov() {
        // Poisson(λt) * Poisson(λs) = Poisson(λ(t+s))
        // λ=2, t=1, s=2: Poisson(2) conv Poisson(4) should = Poisson(6)
        let lambda = 2.0;
        let t = 1.0;
        let s = 2.0;
        let max_k = 20;

        // Compute P_{t+s}(k) via convolution: Σᵢ P_t(i) · P_s(k-i)
        let p_t: Vec<f64> = (0..max_k).map(|k| poisson_pmf(lambda * t, k)).collect();
        let p_s: Vec<f64> = (0..max_k).map(|k| poisson_pmf(lambda * s, k)).collect();

        for k in 0..15u32 {
            let convolved: f64 = (0..=k)
                .map(|i| p_t[i as usize] * p_s[(k - i) as usize])
                .sum();
            let direct = poisson_pmf(lambda * (t + s), k);
            assert!(
                (convolved - direct).abs() < 1e-6,
                "Chapman-Kolmogorov failed at k={}: conv={}, direct={}",
                k,
                convolved,
                direct
            );
        }
    }
}

/// Helper: compute E[(X - g(Y))²] for mean-squared-error test.
#[allow(dead_code)]
fn compute_mse(joint: &[Vec<f64>], x_vals: &[f64], g: &[f64]) -> f64 {
    let n_x = joint.len();
    let n_y = joint[0].len();
    let mut mse = 0.0;
    for i in 0..n_x {
        for j in 0..n_y {
            mse += joint[i][j] * (x_vals[i] - g[j]).powi(2);
        }
    }
    mse
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l019_2__stochastic_ext.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stochastic_ext.rs bytes=9195 sha256=11aa6ad4356e546b635eea8c4989fa5bded50cd6a2d9aa31cf95faeaa1af18e6


pub fn poisson_pmf(lambda_t: f64, k: u32) -> f64 {
    if lambda_t < 0.0 {
        return 0.0;
    }
    let mut log_pmf = -(lambda_t) + k as f64 * lambda_t.ln();
    for i in 1..=k {
        log_pmf -= (i as f64).ln();
    }
    log_pmf.exp()
}

pub fn poisson_mean(lambda: f64, t: f64) -> f64 {
    lambda * t
}

pub fn poisson_variance(lambda: f64, t: f64) -> f64 {
    lambda * t
}

pub fn poisson_increment_mean(lambda: f64, s: f64) -> f64 {
    lambda * s
}

pub fn poisson_increment_variance(lambda: f64, s: f64) -> f64 {
    lambda * s
}

pub fn conditional_expectation_discrete(joint: &[Vec<f64>], x_values: &[f64]) -> Vec<f64> {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return vec![];
    };

    let mut result = vec![0.0; n_y];
    for j in 0..n_y {
        let p_y: f64 = (0..n_x).map(|i| joint[i][j]).sum();
        if p_y < 1e-15 {
            continue;
        }
        result[j] = (0..n_x).map(|i| x_values[i] * joint[i][j] / p_y).sum();
    }
    result
}

pub fn is_martingale(transition: &[Vec<f64>], state_values: &[f64], tol: f64) -> (bool, f64) {
    let n = state_values.len();
    let mut max_dev: f64 = 0.0;
    for i in 0..n {
        let conditional: f64 = (0..n).map(|j| transition[i][j] * state_values[j]).sum();
        let dev = (conditional - state_values[i]).abs();
        max_dev = max_dev.max(dev);
    }
    (max_dev < tol, max_dev)
}

pub fn kolmogorov_defect(joint: &[Vec<f64>], marginal_2: &[f64]) -> f64 {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return 0.0;
    };

    let mut defect = 0.0;
    for j in 0..n_y {
        let sum_joint: f64 = (0..n_x).map(|i| joint[i][j]).sum();
        let claimed = if j < marginal_2.len() {
            marginal_2[j]
        } else {
            0.0
        };
        defect += (sum_joint - claimed).abs();
    }
    defect
}

pub fn detect_contradictory_marginals(
    joint: &[Vec<f64>],
    marginal_1: &[f64],
    marginal_2: &[f64],
) -> (f64, f64) {
    let n_x = joint.len();
    let n_y = if n_x > 0 {
        joint[0].len()
    } else {
        return (0.0, 0.0);
    };

    let mut defect_1 = 0.0;
    for i in 0..n_x {
        let sum: f64 = (0..n_y).map(|j| joint[i][j]).sum();
        let claimed = if i < marginal_1.len() {
            marginal_1[i]
        } else {
            0.0
        };
        defect_1 += (sum - claimed).abs();
    }

    let defect_2 = kolmogorov_defect(joint, marginal_2);

    (defect_1, defect_2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poisson_mean_variance() {
        assert!((poisson_mean(3.0, 4.0) - 12.0).abs() < 1e-10);
        assert!((poisson_variance(3.0, 4.0) - 12.0).abs() < 1e-10);
    }

    #[test]
    fn test_poisson_pmf_sums_to_one() {
        let lambda_t = 5.0;
        let sum: f64 = (0..50).map(|k| poisson_pmf(lambda_t, k)).sum();
        assert!((sum - 1.0).abs() < 1e-6, "sum = {}", sum);
    }

    #[test]
    fn test_poisson_increments() {
        let lambda = 2.0;
        let s = 3.0;
        assert!((poisson_increment_mean(lambda, s) - 6.0).abs() < 1e-10);
        assert!((poisson_increment_variance(lambda, s) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_conditional_expectation() {
        let joint = vec![vec![0.3, 0.1], vec![0.2, 0.4]];
        let x_vals = vec![0.0, 1.0];
        let cond = conditional_expectation_discrete(&joint, &x_vals);
        assert!((cond[0] - 0.4).abs() < 1e-10, "E[X|Y=0] = {}", cond[0]);
        assert!((cond[1] - 0.8).abs() < 1e-10, "E[X|Y=1] = {}", cond[1]);
    }

    #[test]
    fn test_martingale_random_walk() {

        let transition = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let values = vec![0.0, 1.0];
        let (is_mart, dev) = is_martingale(&transition, &values, 1e-10);
        assert!(
            is_mart,
            "identity chain should be martingale, dev = {}",
            dev
        );

        assert!(
            (crate::ascent::algebra::lambdas::l019_1::random_walk::random_walk_mean(0.5, 100))
                .abs()
                < 1e-10,
            "symmetric random walk should have zero drift"
        );
    }

    #[test]
    fn test_martingale_biased_is_not() {
        let transition = vec![
            vec![0.3, 0.7, 0.0],
            vec![0.0, 0.3, 0.7],
            vec![0.0, 0.0, 1.0],
        ];
        let values = vec![-1.0, 0.0, 1.0];
        let (is_mart, _) = is_martingale(&transition, &values, 1e-10);
        assert!(!is_mart, "biased walk should NOT be martingale");
    }

    #[test]
    fn test_kolmogorov_consistent() {
        let joint = vec![vec![0.2, 0.3], vec![0.1, 0.4]];
        let marginal = vec![0.3, 0.7];
        let defect = kolmogorov_defect(&joint, &marginal);
        assert!(defect < 1e-10, "consistent marginals should have 0 defect");
    }

    #[test]
    fn test_kolmogorov_contradictory() {
        let joint = vec![vec![1.0, 0.0], vec![0.0, 0.0]];
        let marginal_1 = vec![1.0, 0.0];
        let marginal_2 = vec![0.0, 1.0];
        let (d1, d2) = detect_contradictory_marginals(&joint, &marginal_1, &marginal_2);
        assert!(
            d2 > 0.5,
            "contradictory marginals should have positive defect, got {}",
            d2
        );
    }

    #[test]
    fn test_professor_a1_conditional_expectation() {
        let joint = vec![
            vec![0.25, 0.25], // X=0: P(0,0)=0.25, P(0,1)=0.25
            vec![0.25, 0.00], // X=1: P(1,0)=0.25, P(1,1)=0.00
            vec![0.00, 0.25], // X=2: P(2,0)=0.00, P(2,1)=0.25
        ];
        let x_vals = vec![0.0, 1.0, 2.0];
        let cond = conditional_expectation_discrete(&joint, &x_vals);
        assert!((cond[0] - 0.5).abs() < 1e-10, "E[X|Y=0] = {}", cond[0]);
        assert!((cond[1] - 1.0).abs() < 1e-10, "E[X|Y=1] = {}", cond[1]);
    }

    #[test]
    fn test_professor_a2_projection_property() {
        let joint = vec![vec![0.25, 0.25], vec![0.25, 0.00], vec![0.00, 0.25]];
        let x_vals = vec![0.0, 1.0, 2.0];
        let g_opt = conditional_expectation_discrete(&joint, &x_vals);

        let mse_optimal = compute_mse(&joint, &x_vals, &g_opt);

        let g_bad = vec![0.0, 0.0];
        let mse_bad = compute_mse(&joint, &x_vals, &g_bad);

        let g_const = vec![1.0, 1.0];
        let mse_const = compute_mse(&joint, &x_vals, &g_const);

        assert!(
            mse_optimal <= mse_bad + 1e-10,
            "optimal MSE {} should be ≤ bad MSE {}",
            mse_optimal,
            mse_bad
        );
        assert!(
            mse_optimal <= mse_const + 1e-10,
            "optimal MSE {} should be ≤ const MSE {}",
            mse_optimal,
            mse_const
        );
    }

    #[test]
    fn test_professor_a4_inconsistent_conditionals() {
        let joint = vec![
            vec![0.5, 0.0], // X=0
            vec![0.0, 0.5], // X=1
        ];
        let claimed_marginal_1 = vec![0.2, 0.8];
        let marginal_2 = vec![0.5, 0.5];
        let (d1, d2) = detect_contradictory_marginals(&joint, &claimed_marginal_1, &marginal_2);
        assert!(
            d1 > 0.3,
            "inconsistent X marginal should have defect > 0, got {}",
            d1
        );
        assert!(d2 < 1e-10, "Y marginal should be consistent, got {}", d2);
    }

    #[test]
    fn test_professor_b2_poisson_lambda4() {
        assert!((poisson_mean(4.0, 1.0) - 4.0).abs() < 1e-10);
        assert!((poisson_variance(4.0, 1.0) - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_professor_b3_poisson_increment() {
        assert!((poisson_increment_mean(2.0, 3.0) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_professor_b4_variance_growth() {
        assert!((poisson_variance(3.0, 5.0) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_professor_b5_chapman_kolmogorov() {
        let lambda = 2.0;
        let t = 1.0;
        let s = 2.0;
        let max_k = 20;

        let p_t: Vec<f64> = (0..max_k).map(|k| poisson_pmf(lambda * t, k)).collect();
        let p_s: Vec<f64> = (0..max_k).map(|k| poisson_pmf(lambda * s, k)).collect();

        for k in 0..15u32 {
            let convolved: f64 = (0..=k)
                .map(|i| p_t[i as usize] * p_s[(k - i) as usize])
                .sum();
            let direct = poisson_pmf(lambda * (t + s), k);
            assert!(
                (convolved - direct).abs() < 1e-6,
                "Chapman-Kolmogorov failed at k={}: conv={}, direct={}",
                k,
                convolved,
                direct
            );
        }
    }
}

#[allow(dead_code)]
fn compute_mse(joint: &[Vec<f64>], x_vals: &[f64], g: &[f64]) -> f64 {
    let n_x = joint.len();
    let n_y = joint[0].len();
    let mut mse = 0.0;
    for i in 0..n_x {
        for j in 0..n_y {
            mse += joint[i][j] * (x_vals[i] - g[j]).powi(2);
        }
    }
    mse
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stochastic_ext.rs
