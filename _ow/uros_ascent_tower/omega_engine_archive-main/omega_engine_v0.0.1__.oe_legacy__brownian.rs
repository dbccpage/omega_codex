

pub fn brownian_path(n_steps: usize, dt: f64, seed: u64) -> Vec<f64> {
    let scale = dt.sqrt();
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(0.0);
    let mut rng = seed;
    for _ in 0..n_steps {
        rng = rng
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let bit = ((rng >> 33) & 1) as f64; // 0 or 1
        let step = scale * (2.0 * bit - 1.0); // ±√dt
        let prev = *path.last().unwrap();
        path.push(prev + step);
    }
    path
}

pub fn brownian_ensemble_mean(n_paths: usize, n_steps: usize, dt: f64) -> f64 {
    let mut sum = 0.0;
    for seed in 0..n_paths as u64 {
        let path = brownian_path(n_steps, dt, seed * 12345 + 7);
        sum += path[n_steps];
    }
    sum / n_paths as f64
}

pub fn brownian_ensemble_variance(n_paths: usize, n_steps: usize, dt: f64) -> f64 {
    let mean = brownian_ensemble_mean(n_paths, n_steps, dt);
    let mut sum_sq = 0.0;
    for seed in 0..n_paths as u64 {
        let path = brownian_path(n_steps, dt, seed * 12345 + 7);
        let diff = path[n_steps] - mean;
        sum_sq += diff * diff;
    }
    sum_sq / n_paths as f64
}

pub fn brownian_scaling_test(c: f64, n_paths: usize, n_steps: usize, dt: f64) -> (f64, f64, f64) {
    let var_t = brownian_ensemble_variance(n_paths, n_steps, dt);

    let var_ct = brownian_ensemble_variance(n_paths, n_steps, c * dt);

    let ratio = if var_t.abs() > 1e-15 {
        var_ct / (c * var_t)
    } else {
        0.0
    };

    (var_ct, c * var_t, ratio)
}

pub fn stopping_time<F: Fn(f64) -> bool>(path: &[f64], condition: F) -> Option<usize> {
    path.iter().position(|&x| condition(x))
}

pub fn optional_stopping_mean<F: Fn(f64) -> bool + Copy>(
    n_paths: usize,
    n_steps: usize,
    dt: f64,
    stop_condition: F,
) -> f64 {
    let mut sum = 0.0;
    for seed in 0..n_paths as u64 {
        let path = brownian_path(n_steps, dt, seed * 12345 + 7);
        let stop_idx = stopping_time(&path, stop_condition).unwrap_or(n_steps);
        sum += path[stop_idx];
    }
    sum / n_paths as f64
}

pub fn euler_maruyama<A, B>(
    x0: f64,
    a: A, // drift: a(x, t)
    b: B, // diffusion: b(x, t)
    dt: f64,
    n_steps: usize,
    seed: u64,
) -> Vec<f64>
where
    A: Fn(f64, f64) -> f64,
    B: Fn(f64, f64) -> f64,
{
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    let mut rng = seed;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        rng = rng
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let bit = ((rng >> 33) & 1) as f64;
        let dw = dt.sqrt() * (2.0 * bit - 1.0);
        x += a(x, t) * dt + b(x, t) * dw;
        path.push(x);
    }
    path
}

pub trait NoiseSource {
    fn next_gaussian(&mut self) -> f64;

    fn next_uniform(&mut self) -> f64;
}

pub struct Lcg(u64);

impl Lcg {
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }

    fn uniform_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }
}

impl NoiseSource for Lcg {
    fn next_gaussian(&mut self) -> f64 {
        loop {
            let u1 = self.uniform_f64();
            let u2 = self.uniform_f64();
            if u1 > 1e-15 {
                let r = (-2.0 * u1.ln()).sqrt();
                return r * (2.0 * std::f64::consts::PI * u2).cos();
            }
        }
    }

    fn next_uniform(&mut self) -> f64 {
        self.uniform_f64()
    }
}

pub fn brownian_path_with<R: NoiseSource>(n_steps: usize, dt: f64, rng: &mut R) -> Vec<f64> {
    let scale = dt.sqrt();
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(0.0);
    for _ in 0..n_steps {
        let dw = scale * rng.next_gaussian();
        let prev = *path.last().unwrap();
        path.push(prev + dw);
    }
    path
}

pub fn euler_maruyama_with<A, B, R: NoiseSource>(
    x0: f64,
    a: A,
    b: B,
    dt: f64,
    n_steps: usize,
    rng: &mut R,
) -> Vec<f64>
where
    A: Fn(f64, f64) -> f64,
    B: Fn(f64, f64) -> f64,
{
    let mut path = Vec::with_capacity(n_steps + 1);
    path.push(x0);
    let mut x = x0;
    for i in 0..n_steps {
        let t = i as f64 * dt;
        let dw = dt.sqrt() * rng.next_gaussian();
        x += a(x, t) * dt + b(x, t) * dw;
        path.push(x);
    }
    path
}

pub fn gaussian_brownian_path(n_steps: usize, dt: f64, seed: u64) -> Vec<f64> {
    brownian_path_with(n_steps, dt, &mut Lcg::new(seed))
}

pub fn euler_maruyama_gaussian<A, B>(
    x0: f64,
    a: A,
    b: B,
    dt: f64,
    n_steps: usize,
    seed: u64,
) -> Vec<f64>
where
    A: Fn(f64, f64) -> f64,
    B: Fn(f64, f64) -> f64,
{
    euler_maruyama_with(x0, a, b, dt, n_steps, &mut Lcg::new(seed))
}

pub fn double_well_potential(x: f64) -> f64 {
    let r = x * x - 1.0;
    r * r
}

pub fn double_well_gradient(x: f64) -> f64 {
    4.0 * x * (x * x - 1.0)
}

pub fn langevin_double_well_with<R: NoiseSource>(
    x0: f64,
    beta: f64,
    dt: f64,
    n_steps: usize,
    rng: &mut R,
) -> Vec<f64> {
    let sigma = (2.0 / beta).sqrt();
    euler_maruyama_with(
        x0,
        |x, _t| -double_well_gradient(x),
        move |_x, _t| sigma,
        dt,
        n_steps,
        rng,
    )
}

pub fn langevin_double_well(x0: f64, beta: f64, dt: f64, n_steps: usize, seed: u64) -> Vec<f64> {
    langevin_double_well_with(x0, beta, dt, n_steps, &mut Lcg::new(seed))
}

pub fn well_occupancy(path: &[f64]) -> (f64, f64) {
    let n = path.len() as f64;
    let left = path.iter().filter(|&&x| x < 0.0).count() as f64 / n;
    let right = path.iter().filter(|&&x| x >= 0.0).count() as f64 / n;
    (left, right)
}

pub fn barrier_crossings(path: &[f64]) -> usize {
    path.windows(2)
        .filter(|w| (w[0] < 0.0 && w[1] >= 0.0) || (w[0] >= 0.0 && w[1] < 0.0))
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_brownian_mean_near_zero() {
        let mean = brownian_ensemble_mean(1000, 100, 0.01);
        assert!(mean.abs() < 0.15, "E[B(1)] should be ≈ 0, got {}", mean);
    }

    #[test]
    fn test_brownian_variance_equals_t() {
        let var = brownian_ensemble_variance(2000, 100, 0.01);
        assert!(
            (var - 1.0).abs() < 0.3,
            "Var(B(1)) should be ≈ 1.0, got {}",
            var
        );
    }

    #[test]
    fn test_brownian_scaling() {
        let c = 4.0;
        let (var_ct, c_var_t, ratio) = brownian_scaling_test(c, 2000, 100, 0.01);
        assert!((ratio - 1.0).abs() < 0.5,
            "Brownian scaling: Var(B({}t))/({} Var(B(t))) = {} (want ≈1.0); Var(ct)={}, c·Var(t)={}",
            c, c, ratio, var_ct, c_var_t);
    }

    #[test]
    fn test_optional_stopping_bounded() {
        let mean = optional_stopping_mean(2000, 500, 0.01, |x| x.abs() > 2.0);
        assert!(
            mean.abs() < 0.5,
            "Optional stopping: E[X_T] should be ≈ 0, got {}",
            mean
        );
    }

    #[test]
    fn test_stopping_time_first_exit() {
        let path = vec![0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0];
        let tau = stopping_time(&path, |x| x > 1.8);
        assert_eq!(tau, Some(4)); // First index where path > 1.8 is index 4 (value 2.0)
    }

    #[test]
    fn test_euler_maruyama_pure_drift() {
        let path = euler_maruyama(
            0.0,
            |_x, _t| 1.0, // drift = 1
            |_x, _t| 0.0, // no noise
            0.01,
            100,
            42,
        );
        assert!(
            (path[100] - 1.0).abs() < 0.01,
            "Pure drift: X(1) should be ≈ 1.0, got {}",
            path[100]
        );
    }

    #[test]
    fn test_euler_maruyama_ou_process() {
        let theta = 1.0;
        let sigma = 0.5;
        let mut sum_final = 0.0;
        let n_paths = 1000;
        for seed in 0..n_paths as u64 {
            let path = euler_maruyama(
                2.0, // start away from 0
                move |x, _t| -theta * x,
                move |_x, _t| sigma,
                0.01,
                500, // t = 5.0
                seed * 99991 + 13,
            );
            sum_final += path[500];
        }
        let mean = sum_final / n_paths as f64;
        assert!(
            mean.abs() < 0.5,
            "OU process should mean-revert near 0, got {}",
            mean
        );
    }

    #[test]
    fn test_gaussian_brownian_variance() {
        let n_paths = 2000;
        let n_steps = 200;
        let dt = 0.005; // t = 1.0
        let mut sum = 0.0;
        let mut sum_sq = 0.0;
        for seed in 0..n_paths as u64 {
            let path = gaussian_brownian_path(n_steps, dt, seed * 54321 + 11);
            let end = path[n_steps];
            sum += end;
            sum_sq += end * end;
        }
        let mean = sum / n_paths as f64;
        let var = sum_sq / n_paths as f64 - mean * mean;
        assert!(
            mean.abs() < 0.15,
            "Gaussian B(1) mean should be ≈ 0, got {}",
            mean
        );
        assert!(
            (var - 1.0).abs() < 0.25,
            "Gaussian B(1) variance should be ≈ 1.0, got {}",
            var
        );
    }

    #[test]
    fn test_double_well_potential_shape() {
        assert!((double_well_potential(0.0) - 1.0).abs() < 1e-10);
        assert!(double_well_potential(1.0).abs() < 1e-10);
        assert!(double_well_potential(-1.0).abs() < 1e-10);
        assert!((double_well_potential(2.0) - 9.0).abs() < 1e-10);
    }

    #[test]
    fn test_double_well_gradient() {
        assert!(double_well_gradient(0.0).abs() < 1e-10);
        assert!(double_well_gradient(1.0).abs() < 1e-10);
        assert!((double_well_gradient(0.5) - (-1.5)).abs() < 1e-10);
    }

    #[test]
    fn test_langevin_stays_in_well() {
        let beta = 20.0; // cold
        let path = langevin_double_well(1.0, beta, 0.001, 10000, 42);
        let (left, right) = well_occupancy(&path);
        assert!(
            right > 0.8,
            "Cold particle starting at x=1 should stay in right well, got right={}",
            right
        );
    }

    #[test]
    fn test_langevin_hot_crosses_barrier() {
        let beta = 1.0; // hot
        let path = langevin_double_well(1.0, beta, 0.001, 50000, 42);
        let crossings = barrier_crossings(&path);
        assert!(
            crossings > 5,
            "Hot particle should cross barrier frequently, got {} crossings",
            crossings
        );
    }

    #[test]
    fn test_temperature_dependence() {
        let n_steps = 50000;
        let dt = 0.001;

        let path_cold = langevin_double_well(1.0, 10.0, dt, n_steps, 42);
        let path_hot = langevin_double_well(1.0, 1.0, dt, n_steps, 42);

        let crossings_cold = barrier_crossings(&path_cold);
        let crossings_hot = barrier_crossings(&path_hot);

        assert!(
            crossings_hot > crossings_cold,
            "Hot (β=1) should cross more than cold (β=10): hot={}, cold={}",
            crossings_hot,
            crossings_cold
        );
    }
}
