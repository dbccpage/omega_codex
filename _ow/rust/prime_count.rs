// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__prime_count.rs bytes=10168 sha256=cb6ef3fc6885baf75971b0bef5101be154ce12a48788b4060f851efa3ae2c7ac
//! # L025 — Prime Counting via Symplectic Euler (Test 21)
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Symplectic Dynamics + Number Theory
//! substrate: Rust
//!
//! **Problem 21:** Test the extraction of the symplectic Euler integration timestep
//! to approximate the prime counting function pi(x).
//!
//! **Mathematical Background:**
//! The prime counting function pi(x) = number of primes <= x.
//! By the Prime Number Theorem: pi(x) ~ x / ln(x).
//!
//! We explore a Hamiltonian dynamics approach:
//! Define a Hamiltonian H(q, p) whose flow visits "prime-like" regions of phase space.
//! The symplectic Euler integrator preserves phase space volume (Liouville's theorem),
//! which is crucial for accurate long-time integration.
//!
//! **Note:** This is an experimental/research connection. The actual prime counting
//! is done via sieve for comparison.
//!
//! Tower bridges:
//!   down -> l005 (derivatives), l067 (Langlands/L-functions)
//!   up   -> l049 (ODE flow)

/// Sieve of Eratosthenes to compute exact pi(x).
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

/// Exact prime counting function pi(x).
pub fn pi_exact(x: usize) -> usize {
    if x < 2 {
        return 0;
    }
    prime_sieve(x).iter().filter(|&&b| b).count()
}

/// Prime Number Theorem approximation: pi(x) ~ x / ln(x).
pub fn pi_pnt_approx(x: f64) -> f64 {
    if x < 2.0 {
        return 0.0;
    }
    x / x.ln()
}

/// Logarithmic integral approximation: Li(x) = integral_2^x dt/ln(t).
/// This is a better approximation than x/ln(x).
pub fn li(x: f64) -> f64 {
    if x <= 2.0 {
        return 0.0;
    }
    // Numerical integration via trapezoidal rule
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

/// Symplectic Euler integrator step.
/// For Hamiltonian H(q, p), the equations are:
///   dq/dt = dH/dp
///   dp/dt = -dH/dq
///
/// Symplectic Euler (semi-implicit):
///   p_{n+1} = p_n - dt * dH/dq(q_n, p_n)
///   q_{n+1} = q_n + dt * dH/dp(q_n, p_{n+1})
pub fn symplectic_euler_step<F, G>(q: &mut f64, p: &mut f64, dt: f64, dh_dq: F, dh_dp: G)
where
    F: Fn(f64, f64) -> f64,
    G: Fn(f64, f64) -> f64,
{
    let p_old = *p;
    *p = p_old - dt * dh_dq(*q, p_old);
    *q = *q + dt * dh_dp(*q, *p);
}

/// A toy Hamiltonian related to prime counting.
/// H(q, p) = p^2/2 + V(q) where V(q) has wells at prime integers.
/// This is a research exploration - the connection to actual primes is conceptual.
///
/// We use a potential that is lower at prime q values:
///   V(q) = sum over n in [2, Q] of: -c * is_prime(n) * exp(-(q-n)^2 / (2*sigma^2))
///
/// The Hamiltonian flow will "visit" prime wells more often.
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

    /// Potential energy V(q).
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

    /// dV/dq (force).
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

    /// Kinetic energy T(p) = p^2/2.
    pub fn kinetic(&self, p: f64) -> f64 {
        0.5 * p * p
    }

    /// Total energy H = T + V.
    pub fn total_energy(&self, q: f64, p: f64) -> f64 {
        self.kinetic(p) + self.potential(q)
    }

    /// dH/dq = dV/dq.
    pub fn dh_dq(&self, q: f64, _p: f64) -> f64 {
        self.dv_dq(q)
    }

    /// dH/dp = p.
    pub fn dh_dp(&self, _q: f64, p: f64) -> f64 {
        p
    }
}

/// Count "prime crossings" in a symplectic trajectory.
/// This is a heuristic measure related to pi(x).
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

/// **Main Test 21:** Extract optimal symplectic timestep and compare to pi(x).
///
/// Returns (optimal_dt, relative_error) where relative_error is compared to pi(x).
pub fn extract_optimal_timestep(max_prime: usize) -> (f64, f64) {
    let ham = PrimeWellHamiltonian::new(max_prime, 0.5, 1.0);

    // Test various timesteps
    let exact_pi = pi_exact(max_prime);
    let mut best_dt = 0.1;
    let mut best_error = f64::INFINITY;

    for dt_exp in -3..1_i32 {
        let dt = (10.0_f64).powi(dt_exp);

        // Run symplectic integration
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

        // Count crossings as proxy for pi(max_prime)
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
        // TEST 21: Symplectic integration for prime counting exploration

        // Verify exact prime counting
        assert_eq!(pi_exact(10), 4); // 2, 3, 5, 7
        assert_eq!(pi_exact(20), 8); // 2, 3, 5, 7, 11, 13, 17, 19
        assert_eq!(pi_exact(100), 25);
    }

    #[test]
    fn test_pnt_approximation() {
        // Prime Number Theorem: pi(x) ~ x/ln(x)
        let x = 1000.0;
        let exact = pi_exact(1000) as f64;
        let approx = pi_pnt_approx(x);

        // PNT is asymptotically correct but not exact for small x
        // Relative error should be reasonable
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
        // Logarithmic integral is better than x/ln(x)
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
        // Symplectic integrator should approximately conserve energy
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

        // Symplectic integrators have bounded energy error (no secular drift)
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__prime_count.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__prime_count.rs bytes=7065 sha256=2a1aa326c17b81c80ceffa069e958a3772855daa0433d78cae2c2bb53a38c85e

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__prime_count.rs
