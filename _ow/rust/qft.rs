// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059__qft.rs bytes=13803 sha256=040374e16f4fd779d539b9a1d4074b4395701499126b8955c3bacdc8585e5eb5
//! # L059 — Quantum Field Theory (Basics)
//! status: Coal
//! QFT = quantum mechanics with infinitely many degrees of freedom.
//! The path integral, Feynman diagrams, renormalization group.
//! Tower: down → l058 (QM), l025 (symplectic = classical field theory)
//! up → l066 (TQFT), l097/bv_algebra (BRST QFT), l166 (MERA = RG)

use std::collections::HashMap;
use std::f64::consts::PI;

/// Path integral weight: exp(-S[φ]/ℏ) for Euclidean action S.
pub fn path_integral_weight(action: f64, hbar: f64) -> f64 {
    (-action / hbar).exp()
}

/// Propagator in p-space for massive scalar: Δ(p) = 1/(p² + m²).
pub fn scalar_propagator(p_squared: f64, mass: f64) -> f64 {
    1.0 / (p_squared + mass * mass)
}

/// Renormalization group beta function estimate (one-loop, φ⁴ theory).
/// dλ/d(log μ) = β(λ) ≈ (3/16π²)λ².
pub fn beta_function_phi4(lambda: f64) -> f64 {
    3.0 * lambda * lambda / (16.0 * PI * PI)
}

/// Fixed point of RG flow: β(λ*) = 0. Only at λ=0 for φ⁴ (Gaussian fixed point).
pub fn rg_fixed_point_phi4() -> f64 {
    0.0
}

/// Wilson effective action: integrate out modes above scale Λ.
/// Coarse-graining step → effective coupling at lower scale μ.
pub fn wilson_rg_step(lambda: f64, d_log_mu: f64) -> f64 {
    lambda + beta_function_phi4(lambda) * d_log_mu
}

/// Normal ordering of operators: :A: removes vacuum fluctuations.
/// ⟨0|:A:|0⟩ = 0 by definition.
pub fn normal_ordered_expect() -> f64 {
    0.0
}

// ============================================================================
// DISCRETE GRAPH PATH INTEGRAL (execute_03)
// ============================================================================
//
// Implements a discrete quantum walk as a lattice path integral:
//
//   At each time step, the walker moves left or right on a 1D lattice.
//   Each "turn" (direction change) accumulates a phase e^{iα}.
//   The probability at each position is P(x) = |ψ(x)|² where ψ(x) is
//   the coherent sum of all path amplitudes reaching x.
//
// Key results:
//   - α = 0: real amplitudes only → classical binomial walk (no interference)
//   - α ≠ 0: complex phases → quantum interference (non-classical distribution)
//   - α = 2π: periodicity → equivalent to α = 0
//   - The transition from classical to quantum is continuous in α
//
// Derivation chain:
//   execute_03 → discrete path integral with phase kicks
//   This is the lattice version of the Feynman path integral:
//     K(x_f, x_i; T) = Σ_{paths} e^{iS[path]/ℏ}
//   where S[path] counts the number of turns multiplied by α.

/// State of a quantum walker: maps (position, last_direction) → complex amplitude.
type WalkerState = HashMap<(i64, i8), (f64, f64)>;

/// Result of a discrete path integral computation.
#[derive(Debug, Clone)]
pub struct DiscretePathIntegralResult {
    /// Phase parameter α.
    pub alpha: f64,
    /// Total time steps T.
    pub t_total: usize,
    /// Position-space probability distribution: (position, probability).
    pub probabilities: Vec<(i64, f64)>,
    /// Classical binomial prediction: (position, probability).
    pub classical_probs: Vec<(i64, f64)>,
    /// Maximum interference deviation |P_quantum - P_classical|.
    pub max_interference: f64,
    /// Whether interference is detected (max_interference > threshold).
    pub has_interference: bool,
    /// Whether amplitudes are purely real (true when α=0 or α=2π).
    pub amplitudes_real: bool,
}

/// Complex multiplication: (a+bi)(c+di)
fn cmul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// Complex addition
fn cadd(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

/// Complex modulus squared |z|²
fn cnorm_sq(z: (f64, f64)) -> f64 {
    z.0 * z.0 + z.1 * z.1
}

/// e^{iθ}
fn cexp_i(theta: f64) -> (f64, f64) {
    (theta.cos(), theta.sin())
}

/// Evolve a quantum walk on a 1D lattice for T time steps.
///
/// At each step, the walker can move left (-1) or right (+1).
/// Each direction change ("turn") accumulates a phase e^{iα}.
/// Returns the position-space wavefunction |ψ(x)|.
fn evolve_quantum_walk(t_total: usize, alpha: f64) -> HashMap<i64, (f64, f64)> {
    let mut state = WalkerState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no prior direction

    for _t in 1..=t_total {
        let mut new_state = WalkerState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        state = new_state;
    }

    // Collapse direction degree of freedom
    let mut psi: HashMap<i64, (f64, f64)> = HashMap::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

/// Compute classical binomial probabilities for a symmetric random walk.
///
/// After T steps, the walker is at position x = -T, -T+2, ..., T-2, T.
/// P(x) = C(T, (T+x)/2) / 2^T
fn classical_binomial(t_total: usize) -> Vec<(i64, f64)> {
    let two_pow_t = (1u64 << t_total.min(62)) as f64;

    // Compute binomial coefficients using Pascal's triangle
    let mut coeffs = vec![1.0_f64];
    for _ in 0..t_total {
        let mut new_coeffs = vec![0.0; coeffs.len() + 1];
        for (j, &c) in coeffs.iter().enumerate() {
            new_coeffs[j] += c;
            new_coeffs[j + 1] += c;
        }
        coeffs = new_coeffs;
    }

    coeffs
        .iter()
        .enumerate()
        .map(|(k, &c)| {
            let x = k as i64 - t_total as i64; // position = k - T
            (x, c / two_pow_t)
        })
        .filter(|&(_, p)| p > 1e-15)
        .collect()
}

/// Run a discrete path integral experiment.
///
/// Compares the quantum walk (with phase α) against the classical
/// binomial walk (α=0), measuring interference.
pub fn run_discrete_path_integral(t_total: usize, alpha: f64) -> DiscretePathIntegralResult {
    let psi = evolve_quantum_walk(t_total, alpha);

    // Convert to probabilities
    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    let mut probs: Vec<(i64, f64)> = if norm > 1e-30 {
        psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
    } else {
        Vec::new()
    };
    probs.sort_by_key(|&(x, _)| x);

    // Check if amplitudes are purely real
    let max_imag: f64 = psi
        .values()
        .map(|&(_, im)| im.abs())
        .fold(0.0_f64, f64::max);
    let amplitudes_real = max_imag < 1e-10;

    // Classical comparison
    let classical_probs = classical_binomial(t_total);

    // Build lookup for classical probs
    let classical_map: HashMap<i64, f64> = classical_probs.iter().copied().collect();
    let quantum_map: HashMap<i64, f64> = probs.iter().copied().collect();

    // Compute interference: max |P_quantum - P_classical|
    let mut all_positions: Vec<i64> = quantum_map
        .keys()
        .chain(classical_map.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let max_interference = all_positions
        .iter()
        .map(|&x| {
            let pq = quantum_map.get(&x).unwrap_or(&0.0);
            let pc = classical_map.get(&x).unwrap_or(&0.0);
            (pq - pc).abs()
        })
        .fold(0.0_f64, f64::max);

    let has_interference = max_interference > 0.01;

    DiscretePathIntegralResult {
        alpha,
        t_total,
        probabilities: probs,
        classical_probs,
        max_interference,
        has_interference,
        amplitudes_real,
    }
}

/// Sweep over phase parameter α to map the classical-to-quantum transition.
///
/// Returns (α, max_interference) pairs showing how interference strength
/// varies with the phase parameter.
pub fn phase_sweep(t_total: usize, n_alpha: usize) -> Vec<(f64, f64)> {
    (0..=n_alpha)
        .map(|i| {
            let alpha = 2.0 * PI * i as f64 / n_alpha as f64;
            let result = run_discrete_path_integral(t_total, alpha);
            (alpha, result.max_interference)
        })
        .collect()
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_propagator_massive() {
        // Massive particle: Δ(0) = 1/m²
        assert!((scalar_propagator(0.0, 2.0) - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_rg_fixed_point() {
        assert!(rg_fixed_point_phi4().abs() < 1e-10);
    }

    // -----------------------------------------------------------------------
    // Discrete Path Integral Tests (execute_03)
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_phase_is_classical() {
        // α = 0: no phase kicks → all amplitudes real → classical walk
        let result = run_discrete_path_integral(10, 0.0);

        assert!(
            result.amplitudes_real,
            "α=0 should produce purely real amplitudes"
        );
        assert!(
            !result.has_interference,
            "α=0 should show no interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_nonzero_phase_gives_interference() {
        // α = π/2: complex phases → interference
        let result = run_discrete_path_integral(12, PI / 2.0);

        assert!(
            result.has_interference,
            "α=π/2 should produce interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_2pi_periodicity() {
        // α = 2π should be equivalent to α = 0 (periodicity of e^{iα})
        let result = run_discrete_path_integral(10, 2.0 * PI);

        assert!(
            result.amplitudes_real,
            "α=2π should produce real amplitudes (periodicity)"
        );
        assert!(
            !result.has_interference,
            "α=2π should show no interference (periodicity): max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = run_discrete_path_integral(12, PI / 3.0);
        let total: f64 = result.probabilities.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-6,
            "Probabilities must sum to 1: got {:.6}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_normalized() {
        let probs = classical_binomial(10);
        let total: f64 = probs.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-10,
            "Classical binomial must sum to 1: got {:.10}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_symmetric() {
        // Symmetric walk: P(x) = P(-x)
        let probs = classical_binomial(10);
        let map: HashMap<i64, f64> = probs.into_iter().collect();

        for (&x, &p) in &map {
            if let Some(&p_neg) = map.get(&(-x)) {
                assert!(
                    (p - p_neg).abs() < 1e-12,
                    "Classical walk should be symmetric: P({})={:.6} ≠ P({})={:.6}",
                    x,
                    p,
                    -x,
                    p_neg
                );
            }
        }
    }

    #[test]
    fn test_phase_sweep_structure() {
        // Phase sweep should show: zero at α=0, peak somewhere in middle, zero at α=2π
        let sweep = phase_sweep(8, 20);

        // α=0 (first point) should have negligible interference
        assert!(
            sweep[0].1 < 0.01,
            "α=0 should have no interference: got {:.4}",
            sweep[0].1
        );

        // α=2π (last point) should have negligible interference
        assert!(
            sweep.last().unwrap().1 < 0.01,
            "α=2π should have no interference: got {:.4}",
            sweep.last().unwrap().1
        );

        // At least one intermediate point should show interference
        let max_mid = sweep[1..sweep.len() - 1]
            .iter()
            .map(|&(_, v)| v)
            .fold(0.0_f64, f64::max);
        assert!(
            max_mid > 0.01,
            "Some intermediate α should show interference: max={:.4}",
            max_mid
        );
    }

    #[test]
    fn test_walker_position_parity() {
        // After T steps, walker can only be at positions with same parity as T
        let t = 8;
        let result = run_discrete_path_integral(t, PI / 4.0);
        let t_parity = t as i64 % 2;

        for &(x, p) in &result.probabilities {
            if p > 1e-10 {
                assert_eq!(
                    x.rem_euclid(2),
                    t_parity,
                    "Position {} has wrong parity for T={}",
                    x,
                    t
                );
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l059__qft.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__qft.rs bytes=8891 sha256=4b5f6c69e0975c321bd267917b9979bf1524b254475ffa7c406796482f90c863

use std::collections::HashMap;
use std::f64::consts::PI;

pub fn path_integral_weight(action: f64, hbar: f64) -> f64 {
    (-action / hbar).exp()
}

pub fn scalar_propagator(p_squared: f64, mass: f64) -> f64 {
    1.0 / (p_squared + mass * mass)
}

pub fn beta_function_phi4(lambda: f64) -> f64 {
    3.0 * lambda * lambda / (16.0 * PI * PI)
}

pub fn rg_fixed_point_phi4() -> f64 {
    0.0
}

pub fn wilson_rg_step(lambda: f64, d_log_mu: f64) -> f64 {
    lambda + beta_function_phi4(lambda) * d_log_mu
}

pub fn normal_ordered_expect() -> f64 {
    0.0
}

type WalkerState = HashMap<(i64, i8), (f64, f64)>;

#[derive(Debug, Clone)]
pub struct DiscretePathIntegralResult {
    pub alpha: f64,
    pub t_total: usize,
    pub probabilities: Vec<(i64, f64)>,
    pub classical_probs: Vec<(i64, f64)>,
    pub max_interference: f64,
    pub has_interference: bool,
    pub amplitudes_real: bool,
}

fn cmul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn cadd(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

fn cnorm_sq(z: (f64, f64)) -> f64 {
    z.0 * z.0 + z.1 * z.1
}

fn cexp_i(theta: f64) -> (f64, f64) {
    (theta.cos(), theta.sin())
}

fn evolve_quantum_walk(t_total: usize, alpha: f64) -> HashMap<i64, (f64, f64)> {
    let mut state = WalkerState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no prior direction

    for _t in 1..=t_total {
        let mut new_state = WalkerState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        state = new_state;
    }

    let mut psi: HashMap<i64, (f64, f64)> = HashMap::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

fn classical_binomial(t_total: usize) -> Vec<(i64, f64)> {
    let two_pow_t = (1u64 << t_total.min(62)) as f64;

    let mut coeffs = vec![1.0_f64];
    for _ in 0..t_total {
        let mut new_coeffs = vec![0.0; coeffs.len() + 1];
        for (j, &c) in coeffs.iter().enumerate() {
            new_coeffs[j] += c;
            new_coeffs[j + 1] += c;
        }
        coeffs = new_coeffs;
    }

    coeffs
        .iter()
        .enumerate()
        .map(|(k, &c)| {
            let x = k as i64 - t_total as i64; // position = k - T
            (x, c / two_pow_t)
        })
        .filter(|&(_, p)| p > 1e-15)
        .collect()
}

pub fn run_discrete_path_integral(t_total: usize, alpha: f64) -> DiscretePathIntegralResult {
    let psi = evolve_quantum_walk(t_total, alpha);

    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    let mut probs: Vec<(i64, f64)> = if norm > 1e-30 {
        psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
    } else {
        Vec::new()
    };
    probs.sort_by_key(|&(x, _)| x);

    let max_imag: f64 = psi
        .values()
        .map(|&(_, im)| im.abs())
        .fold(0.0_f64, f64::max);
    let amplitudes_real = max_imag < 1e-10;

    let classical_probs = classical_binomial(t_total);

    let classical_map: HashMap<i64, f64> = classical_probs.iter().copied().collect();
    let quantum_map: HashMap<i64, f64> = probs.iter().copied().collect();

    let mut all_positions: Vec<i64> = quantum_map
        .keys()
        .chain(classical_map.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let max_interference = all_positions
        .iter()
        .map(|&x| {
            let pq = quantum_map.get(&x).unwrap_or(&0.0);
            let pc = classical_map.get(&x).unwrap_or(&0.0);
            (pq - pc).abs()
        })
        .fold(0.0_f64, f64::max);

    let has_interference = max_interference > 0.01;

    DiscretePathIntegralResult {
        alpha,
        t_total,
        probabilities: probs,
        classical_probs,
        max_interference,
        has_interference,
        amplitudes_real,
    }
}

pub fn phase_sweep(t_total: usize, n_alpha: usize) -> Vec<(f64, f64)> {
    (0..=n_alpha)
        .map(|i| {
            let alpha = 2.0 * PI * i as f64 / n_alpha as f64;
            let result = run_discrete_path_integral(t_total, alpha);
            (alpha, result.max_interference)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_propagator_massive() {
        assert!((scalar_propagator(0.0, 2.0) - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_rg_fixed_point() {
        assert!(rg_fixed_point_phi4().abs() < 1e-10);
    }

    #[test]
    fn test_zero_phase_is_classical() {
        let result = run_discrete_path_integral(10, 0.0);

        assert!(
            result.amplitudes_real,
            "α=0 should produce purely real amplitudes"
        );
        assert!(
            !result.has_interference,
            "α=0 should show no interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_nonzero_phase_gives_interference() {
        let result = run_discrete_path_integral(12, PI / 2.0);

        assert!(
            result.has_interference,
            "α=π/2 should produce interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_2pi_periodicity() {
        let result = run_discrete_path_integral(10, 2.0 * PI);

        assert!(
            result.amplitudes_real,
            "α=2π should produce real amplitudes (periodicity)"
        );
        assert!(
            !result.has_interference,
            "α=2π should show no interference (periodicity): max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = run_discrete_path_integral(12, PI / 3.0);
        let total: f64 = result.probabilities.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-6,
            "Probabilities must sum to 1: got {:.6}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_normalized() {
        let probs = classical_binomial(10);
        let total: f64 = probs.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-10,
            "Classical binomial must sum to 1: got {:.10}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_symmetric() {
        let probs = classical_binomial(10);
        let map: HashMap<i64, f64> = probs.into_iter().collect();

        for (&x, &p) in &map {
            if let Some(&p_neg) = map.get(&(-x)) {
                assert!(
                    (p - p_neg).abs() < 1e-12,
                    "Classical walk should be symmetric: P({})={:.6} ≠ P({})={:.6}",
                    x,
                    p,
                    -x,
                    p_neg
                );
            }
        }
    }

    #[test]
    fn test_phase_sweep_structure() {
        let sweep = phase_sweep(8, 20);

        assert!(
            sweep[0].1 < 0.01,
            "α=0 should have no interference: got {:.4}",
            sweep[0].1
        );

        assert!(
            sweep.last().unwrap().1 < 0.01,
            "α=2π should have no interference: got {:.4}",
            sweep.last().unwrap().1
        );

        let max_mid = sweep[1..sweep.len() - 1]
            .iter()
            .map(|&(_, v)| v)
            .fold(0.0_f64, f64::max);
        assert!(
            max_mid > 0.01,
            "Some intermediate α should show interference: max={:.4}",
            max_mid
        );
    }

    #[test]
    fn test_walker_position_parity() {
        let t = 8;
        let result = run_discrete_path_integral(t, PI / 4.0);
        let t_parity = t as i64 % 2;

        for &(x, p) in &result.probabilities {
            if p > 1e-10 {
                assert_eq!(
                    x.rem_euclid(2),
                    t_parity,
                    "Position {} has wrong parity for T={}",
                    x,
                    t
                );
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__qft.rs
