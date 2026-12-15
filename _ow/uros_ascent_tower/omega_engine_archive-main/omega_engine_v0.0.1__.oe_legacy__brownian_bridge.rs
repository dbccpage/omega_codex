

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
