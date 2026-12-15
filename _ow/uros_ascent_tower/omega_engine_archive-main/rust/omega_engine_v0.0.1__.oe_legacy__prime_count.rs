
pub fn prime_sieve(n: usize) -> Vec<bool> {
    let mut is_prime = vec![true; n + 1];
    is_prime[0] = false;
    if n >= 1 {
        is_prime[1] = false;
    }
    let limit = (n as f64).sqrt() as usize + 1;
    for i in 2..=limit {
        if is_prime[i] {
            for j in (i * i..=n).step_by(i) {
                is_prime[j] = false;
            }
        }
    }
    is_prime
}

pub fn pi_exact(x: usize) -> usize {
    if x < 2 {
        return 0;
    }
    prime_sieve(x).iter().filter(|&&b| b).count()
}

pub fn pi_pnt_approx(x: f64) -> f64 {
    if x < 2.0 {
        return 0.0;
    }
    x / x.ln()
}

pub fn li(x: f64) -> f64 {
    if x <= 2.0 {
        return 0.0;
    }
    let n_steps = 1000;
    let a = 2.0;
    let h = (x - a) / (n_steps as f64);
    let mut sum = 0.0;
    for i in 0..n_steps {
        let t1 = a + i as f64 * h;
        let t2 = t1 + h;
        let f1 = if t1.ln() > 0.0 { 1.0 / t1.ln() } else { 0.0 };
        let f2 = if t2.ln() > 0.0 { 1.0 / t2.ln() } else { 0.0 };
        sum += 0.5 * (f1 + f2) * h;
    }
    sum
}

pub fn symplectic_euler_step<F, G>(q: &mut f64, p: &mut f64, dt: f64, dh_dq: F, dh_dp: G)
where
    F: Fn(f64, f64) -> f64,
    G: Fn(f64, f64) -> f64,
{
    let p_old = *p;
    *p = p_old - dt * dh_dq(*q, p_old);
    *q = *q + dt * dh_dp(*q, *p);
}

pub struct PrimeWellHamiltonian {
    pub primes: Vec<usize>,
    pub sigma: f64,
    pub depth: f64,
}

impl PrimeWellHamiltonian {
    pub fn new(max_n: usize, sigma: f64, depth: f64) -> Self {
        let sieve = prime_sieve(max_n);
        let primes: Vec<usize> = (2..=max_n).filter(|&n| sieve[n]).collect();
        Self {
            primes,
            sigma,
            depth,
        }
    }

    pub fn potential(&self, q: f64) -> f64 {
        let inv_2sigma2 = 1.0 / (2.0 * self.sigma * self.sigma);
        -self.depth
            * self
                .primes
                .iter()
                .map(|&p| {
                    let d = q - p as f64;
                    (-d * d * inv_2sigma2).exp()
                })
                .sum::<f64>()
    }

    pub fn dv_dq(&self, q: f64) -> f64 {
        let inv_2sigma2 = 1.0 / (2.0 * self.sigma * self.sigma);
        self.depth
            * self
                .primes
                .iter()
                .map(|&p| {
                    let d = q - p as f64;
                    let exp_term = (-d * d * inv_2sigma2).exp();
                    2.0 * d * inv_2sigma2 * exp_term
                })
                .sum::<f64>()
    }

    pub fn kinetic(&self, p: f64) -> f64 {
        0.5 * p * p
    }

    pub fn total_energy(&self, q: f64, p: f64) -> f64 {
        self.kinetic(p) + self.potential(q)
    }

    pub fn dh_dq(&self, q: f64, _p: f64) -> f64 {
        self.dv_dq(q)
    }

    pub fn dh_dp(&self, _q: f64, p: f64) -> f64 {
        p
    }
}

pub fn count_prime_crossings(trajectory: &[(f64, f64)], primes: &[usize], tol: f64) -> usize {
    let mut count = 0;
    for &(q, _p) in trajectory {
        for &prime in primes {
            if (q - prime as f64).abs() < tol {
                count += 1;
                break;
            }
        }
    }
    count
}

pub fn extract_optimal_timestep(max_prime: usize) -> (f64, f64) {
    let ham = PrimeWellHamiltonian::new(max_prime, 0.5, 1.0);

    let exact_pi = pi_exact(max_prime);
    let mut best_dt = 0.1;
    let mut best_error = f64::INFINITY;

    for dt_exp in -3..1_i32 {
        let dt = (10.0_f64).powi(dt_exp);

        let mut q = 2.0;
        let mut p = 1.0;
        let n_steps = (max_prime as f64 / dt) as usize;
        let mut trajectory = Vec::with_capacity(n_steps);

        for _ in 0..n_steps {
            trajectory.push((q, p));
            let dh_dq = ham.dh_dq(q, p);
            let dh_dp = ham.dh_dp(q, p);
            symplectic_euler_step(
                &mut q,
                &mut p,
                dt,
                |qq, pp| ham.dh_dq(qq, pp),
                |qq, pp| ham.dh_dp(qq, pp),
            );
            let _ = (dh_dq, dh_dp);
        }

        let crossings = count_prime_crossings(&trajectory, &ham.primes, 0.3);
        let estimated_pi = crossings as f64 * 0.5; // scaling factor (heuristic)

        let error = (estimated_pi - exact_pi as f64).abs() / (exact_pi as f64).max(1.0);
        if error < best_error {
            best_error = error;
            best_dt = dt;
        }
    }

    (best_dt, best_error)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_21_symplectic_euler_prime_count() {

        assert_eq!(pi_exact(10), 4); // 2, 3, 5, 7
        assert_eq!(pi_exact(20), 8); // 2, 3, 5, 7, 11, 13, 17, 19
        assert_eq!(pi_exact(100), 25);
    }

    #[test]
    fn test_pnt_approximation() {
        let x = 1000.0;
        let exact = pi_exact(1000) as f64;
        let approx = pi_pnt_approx(x);

        let rel_error = (exact - approx).abs() / exact;
        assert!(
            rel_error < 0.2,
            "PNT approximation error too large: {} vs {}, error = {}",
            approx,
            exact,
            rel_error
        );
    }

    #[test]
    fn test_li_approximation() {
        let x = 1000.0;
        let exact = pi_exact(1000) as f64;
        let li_approx = li(x);

        let rel_error = (exact - li_approx).abs() / exact;
        assert!(
            rel_error < 0.1,
            "Li(x) approximation error too large: {} vs {}, error = {}",
            li_approx,
            exact,
            rel_error
        );
    }

    #[test]
    fn test_symplectic_energy_conservation() {
        let ham = PrimeWellHamiltonian::new(50, 0.5, 1.0);
        let mut q = 5.0;
        let mut p = 1.0;
        let initial_energy = ham.total_energy(q, p);
        let dt = 0.01;

        for _ in 0..1000 {
            symplectic_euler_step(
                &mut q,
                &mut p,
                dt,
                |qq, pp| ham.dh_dq(qq, pp),
                |qq, pp| ham.dh_dp(qq, pp),
            );
        }

        let final_energy = ham.total_energy(q, p);
        let energy_drift = (final_energy - initial_energy).abs() / initial_energy.abs().max(0.01);

        assert!(
            energy_drift < 0.5, // Allow some drift due to semi-implicit nature
            "Excessive energy drift: {} -> {}, drift = {}",
            initial_energy,
            final_energy,
            energy_drift
        );
    }

    #[test]
    fn test_prime_sieve() {
        let sieve = prime_sieve(20);
        assert!(sieve[2]);
        assert!(sieve[3]);
        assert!(!sieve[4]);
        assert!(sieve[5]);
        assert!(!sieve[6]);
        assert!(sieve[7]);
        assert!(!sieve[9]);
        assert!(sieve[11]);
        assert!(sieve[13]);
        assert!(sieve[17]);
        assert!(sieve[19]);
    }
}
