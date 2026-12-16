// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__brownian_bridge.rs bytes=8944 sha256=08bfad5747ff4dbf97e7822795f4b00834c5bee571c5de3ddbd8056d783037d7
//! --- yaml
//! title: brownian_bridge
//! file_name: brownian_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l018/brownian_bridge.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Stochastic Processes
//! substrate: Rust
//! version: 1
//! ---
//! # L018 Brownian Bridge — Discrete Simulation and Variance
//!
//! Test 17: Simulate a discrete Brownian bridge anchored at t=0 and t=1,
//! and assert that the empirical variance at t=0.5 exactly matches 0.25.
//!
//! Mathematical foundation:
//!   Brownian bridge: B(t) = W(t) - t*W(1) where W is standard Brownian motion.
//!   Properties: B(0) = B(1) = 0, E[B(t)] = 0, Var[B(t)] = t(1-t).
//!   At t=0.5: Var[B(0.5)] = 0.5 * 0.5 = 0.25.
//!
//! Tower bridges:
//!   down -> l016 (probability), l010 (summation)
//!   lateral -> l018/reserved (stochastic framework)
//!   up -> l097 (quantum walks), l164 (many-worlds paths)

// ============================================================================
// Random Number Generation (minimal LCG for reproducibility)
// ============================================================================

/// Simple Linear Congruential Generator for reproducible tests.
/// Uses Numerical Recipes parameters.
pub struct LcgRng {
    state: u64,
}

impl LcgRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        // Numerical Recipes LCG
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.state
    }

    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() as f64) / (u64::MAX as f64)
    }

    /// Box-Muller transform: generate N(0,1) samples.
    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();

        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

// ============================================================================
// Brownian Motion and Bridge
// ============================================================================

/// Simulate standard Brownian motion at times 0, dt, 2*dt, ..., 1.
/// Returns vector of W(t) values.
pub fn brownian_motion(n_steps: usize, rng: &mut LcgRng) -> Vec<f64> {
    let dt = 1.0 / n_steps as f64;
    let sqrt_dt = dt.sqrt();

    let mut path = vec![0.0; n_steps + 1];
    for i in 1..=n_steps {
        let dw = sqrt_dt * rng.next_normal();
        path[i] = path[i - 1] + dw;
    }

    path
}

/// Convert Brownian motion to Brownian bridge: B(t) = W(t) - t*W(1).
pub fn to_bridge(w: &[f64]) -> Vec<f64> {
    let n = w.len() - 1;
    let w_final = w[n];

    w.iter()
        .enumerate()
        .map(|(i, &w_t)| {
            let t = i as f64 / n as f64;
            w_t - t * w_final
        })
        .collect()
}

/// Directly simulate Brownian bridge using bridge increments.
/// More accurate than conditioning.
pub fn brownian_bridge_direct(n_steps: usize, rng: &mut LcgRng) -> Vec<f64> {
    // For bridge on [0,1], use:
    // B(t_{i+1}) = B(t_i) + (1-t_{i+1}) / (1-t_i) * (B(1) - B(t_i)) * (t_{i+1}-t_i) / (1-t_i)
    //              + sqrt((t_{i+1}-t_i)*(1-t_{i+1})/(1-t_i)) * Z
    //
    // Simpler: simulate conditioned Brownian motion

    // First, simulate standard BM
    let w = brownian_motion(n_steps, rng);

    // Then condition on B(1) = 0
    to_bridge(&w)
}

/// Compute empirical mean of samples.
pub fn mean(samples: &[f64]) -> f64 {
    let n = samples.len() as f64;
    samples.iter().sum::<f64>() / n
}

/// Compute empirical variance of samples.
pub fn variance(samples: &[f64]) -> f64 {
    let n = samples.len() as f64;
    let mu = mean(samples);
    samples.iter().map(|&x| (x - mu).powi(2)).sum::<f64>() / n
}

/// Simulate many Brownian bridges and extract values at time t.
pub fn sample_bridge_at_t(t: f64, n_steps: usize, n_samples: usize, rng: &mut LcgRng) -> Vec<f64> {
    let t_idx = (t * n_steps as f64).round() as usize;

    (0..n_samples)
        .map(|_| {
            let bridge = brownian_bridge_direct(n_steps, rng);
            bridge[t_idx]
        })
        .collect()
}

/// Theoretical variance of Brownian bridge at time t: Var[B(t)] = t(1-t).
pub fn theoretical_variance(t: f64) -> f64 {
    t * (1.0 - t)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_brownian_motion_starts_at_zero() {
        let mut rng = LcgRng::new(12345);
        let w = brownian_motion(100, &mut rng);
        assert!((w[0]).abs() < 1e-15, "W(0) should be 0");
    }

    #[test]
    fn test_bridge_endpoints() {
        let mut rng = LcgRng::new(42);
        let bridge = brownian_bridge_direct(100, &mut rng);

        assert!(
            bridge[0].abs() < 1e-15,
            "B(0) should be 0, got {}",
            bridge[0]
        );
        assert!(
            bridge[100].abs() < 1e-10,
            "B(1) should be 0, got {}",
            bridge[100]
        );
    }

    #[test]
    fn test_bridge_mean_zero() {
        let mut rng = LcgRng::new(999);

        // Sample many bridges, check mean at t=0.5 is approximately 0
        let samples = sample_bridge_at_t(0.5, 100, 10000, &mut rng);
        let mu = mean(&samples);

        assert!(mu.abs() < 0.05, "E[B(0.5)] should be ~0, got {}", mu);
    }

    /// Test 17: Brownian bridge variance at t=0.5 equals 0.25
    #[test]
    fn test_17_brownian_bridge_variance() {
        let mut rng = LcgRng::new(314159);
        let t = 0.5;
        let n_steps = 200;
        let n_samples = 50000;

        // Sample Brownian bridge at t=0.5
        let samples = sample_bridge_at_t(t, n_steps, n_samples, &mut rng);

        // Compute empirical variance
        let emp_var = variance(&samples);

        // Theoretical variance at t=0.5: Var[B(0.5)] = 0.5 * 0.5 = 0.25
        let theo_var = theoretical_variance(t);

        // Statistical tolerance (standard error of variance estimate)
        // For n samples from variance sigma^2, SE of sample variance ~ sigma^2 * sqrt(2/n)
        let se = theo_var * (2.0 / n_samples as f64).sqrt();
        let tolerance = 4.0 * se; // 4 sigma for test stability

        assert!(
            (emp_var - theo_var).abs() < tolerance,
            "Test 17 FAILED: Empirical variance = {}, theoretical = {}, tolerance = {}",
            emp_var,
            theo_var,
            tolerance
        );

        // More stringent check: should be within 5% of 0.25
        assert!(
            (emp_var - 0.25).abs() < 0.0125,
            "Test 17: Variance should be close to 0.25, got {}",
            emp_var
        );
    }

    #[test]
    fn test_bridge_variance_formula() {
        // Verify formula at multiple points
        let test_points = [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0];

        for &t in &test_points {
            let v = theoretical_variance(t);
            let expected = t * (1.0 - t);
            assert!((v - expected).abs() < 1e-15, "Formula error at t={}", t);
        }

        // Maximum variance at t=0.5
        let v_max = theoretical_variance(0.5);
        for &t in &test_points {
            assert!(theoretical_variance(t) <= v_max + 1e-15);
        }
    }

    #[test]
    fn test_bridge_variance_at_endpoints() {
        // Var[B(0)] = Var[B(1)] = 0
        let mut rng = LcgRng::new(111);

        let samples_0 = sample_bridge_at_t(0.0, 100, 1000, &mut rng);
        let samples_1 = sample_bridge_at_t(1.0, 100, 1000, &mut rng);

        let var_0 = variance(&samples_0);
        let var_1 = variance(&samples_1);

        assert!(var_0 < 1e-10, "Var[B(0)] should be 0, got {}", var_0);
        assert!(var_1 < 1e-10, "Var[B(1)] should be 0, got {}", var_1);
    }

    #[test]
    fn test_bridge_variance_at_quarter() {
        let mut rng = LcgRng::new(222);

        // Var[B(0.25)] = 0.25 * 0.75 = 0.1875
        let samples = sample_bridge_at_t(0.25, 100, 10000, &mut rng);
        let emp_var = variance(&samples);
        let theo_var = theoretical_variance(0.25);

        assert!(
            (emp_var - theo_var).abs() < 0.02,
            "Var[B(0.25)] = {}, expected {}",
            emp_var,
            theo_var
        );
    }

    #[test]
    fn test_lcg_rng_reproducibility() {
        let mut rng1 = LcgRng::new(42);
        let mut rng2 = LcgRng::new(42);

        for _ in 0..100 {
            assert_eq!(rng1.next_u64(), rng2.next_u64());
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l018__brownian_bridge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__brownian_bridge.rs bytes=5663 sha256=c16d9698cc197878e81ebbcc8fe01d5c0257a507f2583e3fa742aec8318031e5


pub struct LcgRng {
    state: u64,
}

impl LcgRng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.state
    }

    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() as f64) / (u64::MAX as f64)
    }

    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();

        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

pub fn brownian_motion(n_steps: usize, rng: &mut LcgRng) -> Vec<f64> {
    let dt = 1.0 / n_steps as f64;
    let sqrt_dt = dt.sqrt();

    let mut path = vec![0.0; n_steps + 1];
    for i in 1..=n_steps {
        let dw = sqrt_dt * rng.next_normal();
        path[i] = path[i - 1] + dw;
    }

    path
}

pub fn to_bridge(w: &[f64]) -> Vec<f64> {
    let n = w.len() - 1;
    let w_final = w[n];

    w.iter()
        .enumerate()
        .map(|(i, &w_t)| {
            let t = i as f64 / n as f64;
            w_t - t * w_final
        })
        .collect()
}

pub fn brownian_bridge_direct(n_steps: usize, rng: &mut LcgRng) -> Vec<f64> {

    let w = brownian_motion(n_steps, rng);

    to_bridge(&w)
}

pub fn mean(samples: &[f64]) -> f64 {
    let n = samples.len() as f64;
    samples.iter().sum::<f64>() / n
}

pub fn variance(samples: &[f64]) -> f64 {
    let n = samples.len() as f64;
    let mu = mean(samples);
    samples.iter().map(|&x| (x - mu).powi(2)).sum::<f64>() / n
}

pub fn sample_bridge_at_t(t: f64, n_steps: usize, n_samples: usize, rng: &mut LcgRng) -> Vec<f64> {
    let t_idx = (t * n_steps as f64).round() as usize;

    (0..n_samples)
        .map(|_| {
            let bridge = brownian_bridge_direct(n_steps, rng);
            bridge[t_idx]
        })
        .collect()
}

pub fn theoretical_variance(t: f64) -> f64 {
    t * (1.0 - t)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_brownian_motion_starts_at_zero() {
        let mut rng = LcgRng::new(12345);
        let w = brownian_motion(100, &mut rng);
        assert!((w[0]).abs() < 1e-15, "W(0) should be 0");
    }

    #[test]
    fn test_bridge_endpoints() {
        let mut rng = LcgRng::new(42);
        let bridge = brownian_bridge_direct(100, &mut rng);

        assert!(
            bridge[0].abs() < 1e-15,
            "B(0) should be 0, got {}",
            bridge[0]
        );
        assert!(
            bridge[100].abs() < 1e-10,
            "B(1) should be 0, got {}",
            bridge[100]
        );
    }

    #[test]
    fn test_bridge_mean_zero() {
        let mut rng = LcgRng::new(999);

        let samples = sample_bridge_at_t(0.5, 100, 10000, &mut rng);
        let mu = mean(&samples);

        assert!(mu.abs() < 0.05, "E[B(0.5)] should be ~0, got {}", mu);
    }

    #[test]
    fn test_17_brownian_bridge_variance() {
        let mut rng = LcgRng::new(314159);
        let t = 0.5;
        let n_steps = 200;
        let n_samples = 50000;

        let samples = sample_bridge_at_t(t, n_steps, n_samples, &mut rng);

        let emp_var = variance(&samples);

        let theo_var = theoretical_variance(t);

        let se = theo_var * (2.0 / n_samples as f64).sqrt();
        let tolerance = 4.0 * se; // 4 sigma for test stability

        assert!(
            (emp_var - theo_var).abs() < tolerance,
            "Test 17 FAILED: Empirical variance = {}, theoretical = {}, tolerance = {}",
            emp_var,
            theo_var,
            tolerance
        );

        assert!(
            (emp_var - 0.25).abs() < 0.0125,
            "Test 17: Variance should be close to 0.25, got {}",
            emp_var
        );
    }

    #[test]
    fn test_bridge_variance_formula() {
        let test_points = [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0];

        for &t in &test_points {
            let v = theoretical_variance(t);
            let expected = t * (1.0 - t);
            assert!((v - expected).abs() < 1e-15, "Formula error at t={}", t);
        }

        let v_max = theoretical_variance(0.5);
        for &t in &test_points {
            assert!(theoretical_variance(t) <= v_max + 1e-15);
        }
    }

    #[test]
    fn test_bridge_variance_at_endpoints() {
        let mut rng = LcgRng::new(111);

        let samples_0 = sample_bridge_at_t(0.0, 100, 1000, &mut rng);
        let samples_1 = sample_bridge_at_t(1.0, 100, 1000, &mut rng);

        let var_0 = variance(&samples_0);
        let var_1 = variance(&samples_1);

        assert!(var_0 < 1e-10, "Var[B(0)] should be 0, got {}", var_0);
        assert!(var_1 < 1e-10, "Var[B(1)] should be 0, got {}", var_1);
    }

    #[test]
    fn test_bridge_variance_at_quarter() {
        let mut rng = LcgRng::new(222);

        let samples = sample_bridge_at_t(0.25, 100, 10000, &mut rng);
        let emp_var = variance(&samples);
        let theo_var = theoretical_variance(0.25);

        assert!(
            (emp_var - theo_var).abs() < 0.02,
            "Var[B(0.25)] = {}, expected {}",
            emp_var,
            theo_var
        );
    }

    #[test]
    fn test_lcg_rng_reproducibility() {
        let mut rng1 = LcgRng::new(42);
        let mut rng2 = LcgRng::new(42);

        for _ in 0..100 {
            assert_eq!(rng1.next_u64(), rng2.next_u64());
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__brownian_bridge.rs
