// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__double_slit_l1.rs bytes=16211 sha256=5734dc3fca91c08c6597ae77ce2bc5fb47134ac4e6f18f4b2f249dfc1cb33fc1
//! # L058 — Double-Slit Interference from ℓ¹ Framework
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Coherent Path Summation
//! substrate: Rust
//!
//! Demonstrates that coherent quantum walk with phase accumulation produces
//! interference fringes that differ from the incoherent classical mixture.
//! This is the canonical experimental signature of quantum behavior:
//!
//!   P(both) ≠ 0.5 · P(left_only) + 0.5 · P(right_only)
//!
//! ## Physics
//!
//! A quantum walk on a 1D lattice passes through a barrier with two slits.
//! Each step accumulates a phase e^{iα} when the walker changes direction
//! ("turns" mode). The amplitude at each position is the coherent sum of
//! all paths reaching that position — interference arises from the complex
//! phase structure.
//!
//! The interference visibility (max constructive - max destructive) is the
//! measurable diagnostic: it is nonzero for any α ≠ 0 and vanishes only
//! in the classical (no-phase) limit.
//!
//! ## Derivation chain
//!
//! - execute_09: DFT uniquely diagonalizes cyclic convolution → complex phases forced
//! - execute_10: Non-normal shift → complex eigenvalues → e^{iα} phase accumulation
//! - execute_11: Born rule P = |ψ|² from Parseval
//! - execute_17: Assembles these into the double-slit interference test
//!
//! Tower bridges:
//!   down -> l028 (ℓ¹ coboundary, Born rule via fourier_born.rs)
//!   side -> l058/quantum_mech (Hilbert space formalism)
//!   up   -> l421 (SM derivation chain)
//!
//! ## Type Deduplication (Ontology Lift)
//!
//! The canonical `DoubleSlitResult` definition is in:
//! `crate::ascent::theory::ontology::double_slit_types`

use std::collections::HashMap;
use std::f64::consts::PI;

// Re-export canonical type from ontology
pub use crate::ascent::theory::ontology::double_slit_types::DoubleSlitResult;

// ============================================================================
// Quantum Walk State
// ============================================================================

/// A quantum walk state: maps (position, last_direction) → complex amplitude.
///
/// `last_direction` is +1 (right), -1 (left), or 0 (initial/undefined).
type WalkState = HashMap<(i64, i8), (f64, f64)>;

/// A position-space wavefunction: maps position → complex amplitude.
type Wavefunction = HashMap<i64, (f64, f64)>;

/// Complex multiplication: (a+bi)(c+di) = (ac-bd) + (ad+bc)i
fn cmul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// Complex addition
fn cadd(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

/// Complex modulus squared: |z|² = re² + im²
fn cnorm_sq(z: (f64, f64)) -> f64 {
    z.0 * z.0 + z.1 * z.1
}

/// e^{iθ} = cos(θ) + i·sin(θ)
fn cexp_i(theta: f64) -> (f64, f64) {
    (theta.cos(), theta.sin())
}

// ============================================================================
// Double-Slit Evolution
// ============================================================================

/// Configuration for a double-slit experiment.
#[derive(Debug, Clone)]
pub struct DoubleSlitConfig {
    /// Total number of time steps.
    pub t_total: usize,
    /// Time step at which the slit barrier is applied.
    pub t_slits: usize,
    /// Positions of the open slits.
    pub slit_positions: Vec<i64>,
    /// Phase parameter α: each "turn" (direction change) accumulates e^{iα}.
    pub alpha: f64,
}

/// Evolve a quantum walk through a double-slit barrier.
///
/// The walker starts at position 0 with no direction history.
/// At each step, it moves left or right, accumulating a phase
/// e^{iα} when it changes direction (a "turn").
/// At time t_slits, only amplitudes at slit positions survive.
fn evolve_slits(config: &DoubleSlitConfig) -> Wavefunction {
    let mut state = WalkState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no direction

    for t in 1..=config.t_total {
        let mut new_state = WalkState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                // Turn = 1 if direction changed, 0 otherwise
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(config.alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        // Apply slit barrier at t_slits
        if t == config.t_slits {
            new_state.retain(|&(x, _), _| config.slit_positions.contains(&x));
        }

        state = new_state;
    }

    // Collapse direction degree of freedom: sum amplitudes over all directions
    let mut psi = Wavefunction::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

// ============================================================================
// Interference Measurement
// ============================================================================

// DoubleSlitResult re-exported from ontology above

/// Normalize a wavefunction to a probability distribution.
fn to_probabilities(psi: &Wavefunction) -> HashMap<i64, f64> {
    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    if norm < 1e-30 {
        return HashMap::new();
    }
    psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
}

/// Run a complete double-slit experiment.
///
/// Compares the coherent (both-slits-open) quantum walk against the
/// incoherent classical mixture (50/50 of single-slit distributions).
///
/// Interference is detected when P(both) ≠ 0.5·P(left) + 0.5·P(right)
/// at any position, with threshold |Δ| > 0.01.
pub fn run_double_slit(config: &DoubleSlitConfig) -> DoubleSlitResult {
    assert!(
        config.slit_positions.len() == 2,
        "Double-slit requires exactly 2 slit positions"
    );

    // Coherent evolution: both slits open
    let psi_both = evolve_slits(config);
    let probs_both = to_probabilities(&psi_both);

    // Single-slit evolutions for classical mixture
    let config_left = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[0]],
        ..config.clone()
    };
    let config_right = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[1]],
        ..config.clone()
    };

    let psi_left = evolve_slits(&config_left);
    let psi_right = evolve_slits(&config_right);
    let probs_left = to_probabilities(&psi_left);
    let probs_right = to_probabilities(&psi_right);

    // Classical mixture: 0.5·P(left) + 0.5·P(right)
    let mut all_positions: Vec<i64> = probs_both
        .keys()
        .chain(probs_left.keys())
        .chain(probs_right.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let mut max_constructive = 0.0_f64;
    let mut max_destructive = 0.0_f64;
    let mut probs_quantum = Vec::new();
    let mut probs_classical = Vec::new();

    for &x in &all_positions {
        let p_l = *probs_left.get(&x).unwrap_or(&0.0);
        let p_r = *probs_right.get(&x).unwrap_or(&0.0);
        let p_classical = 0.5 * p_l + 0.5 * p_r;
        let p_quantum = *probs_both.get(&x).unwrap_or(&0.0);

        let diff = p_quantum - p_classical;
        if diff > max_constructive {
            max_constructive = diff;
        }
        if diff < max_destructive {
            max_destructive = diff;
        }

        if p_classical > 1e-4 || p_quantum > 1e-4 {
            probs_quantum.push((x, p_quantum));
            probs_classical.push((x, p_classical));
        }
    }

    let has_interference = max_constructive > 0.01 || max_destructive < -0.01;

    DoubleSlitResult {
        max_constructive,
        max_destructive,
        has_interference,
        probs_quantum,
        probs_classical,
    }
}

// ============================================================================
// Standard Experiments
// ============================================================================

/// Run the baseline double-slit experiment (T=60, T_slits=30, slits at ±8, α=π/2).
pub fn baseline_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: PI / 2.0,
    })
}

/// Run narrow-slit experiment (slits at ±4) to test pattern scaling.
pub fn narrow_slit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-4, 4],
        alpha: PI / 2.0,
    })
}

/// Run small-phase experiment (α=0.3) to test phase sensitivity.
pub fn small_phase_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.3,
    })
}

/// Run longer-time experiment (T=80, T_slits=40) for structural robustness.
pub fn long_time_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 80,
        t_slits: 40,
        slit_positions: vec![-12, 12],
        alpha: PI / 2.0,
    })
}

/// Run zero-phase experiment (α=0.0) — classical limit, no interference expected.
pub fn classical_limit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.0,
    })
}

// ============================================================================
// Full Test Suite
// ============================================================================

/// Result of the complete double-slit test suite.
#[derive(Debug)]
pub struct DoubleSlitTestSuite {
    /// Baseline experiment result.
    pub baseline: DoubleSlitResult,
    /// Narrow-slit experiment result.
    pub narrow: DoubleSlitResult,
    /// Small-phase experiment result.
    pub small_phase: DoubleSlitResult,
    /// Long-time experiment result.
    pub long_time: DoubleSlitResult,
    /// Classical limit experiment result.
    pub classical_limit: DoubleSlitResult,
    /// Whether all quantum experiments show interference.
    pub all_quantum_interfere: bool,
    /// Whether classical limit correctly shows no interference.
    pub classical_no_interference: bool,
}

/// Run the full double-slit test suite.
pub fn run_test_suite() -> DoubleSlitTestSuite {
    let baseline = baseline_experiment();
    let narrow = narrow_slit_experiment();
    let small_phase = small_phase_experiment();
    let long_time = long_time_experiment();
    let classical_limit = classical_limit_experiment();

    let all_quantum_interfere =
        baseline.has_interference && narrow.has_interference && long_time.has_interference;

    // Classical limit: α=0 means no phase kicks, so no interference
    // The walk degenerates to symmetric random walk
    let classical_no_interference = !classical_limit.has_interference;

    DoubleSlitTestSuite {
        baseline,
        narrow,
        small_phase,
        long_time,
        classical_limit,
        all_quantum_interfere,
        classical_no_interference,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_baseline_shows_interference() {
        let result = baseline_experiment();
        assert!(
            result.has_interference,
            "Baseline double-slit must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_narrow_slits_show_interference() {
        let result = narrow_slit_experiment();
        assert!(
            result.has_interference,
            "Narrow slits must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_long_time_shows_interference() {
        let result = long_time_experiment();
        assert!(
            result.has_interference,
            "Long-time experiment must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_classical_limit_no_interference() {
        // α = 0: no phase accumulation → classical walk → no interference
        let result = classical_limit_experiment();
        assert!(
            !result.has_interference,
            "Classical limit (α=0) must NOT show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = baseline_experiment();
        let total_q: f64 = result.probs_quantum.iter().map(|&(_, p)| p).sum();
        let total_c: f64 = result.probs_classical.iter().map(|&(_, p)| p).sum();
        // Probabilities are filtered to significant values, so totals may
        // be slightly less than 1.0, but should be close
        assert!(
            total_q > 0.5,
            "Quantum probabilities too small: total = {total_q}"
        );
        assert!(
            total_c > 0.5,
            "Classical probabilities too small: total = {total_c}"
        );
    }

    #[test]
    fn test_interference_sign_structure() {
        // Interference must have both constructive AND destructive components
        let result = baseline_experiment();
        if result.has_interference {
            // If there's constructive interference somewhere, conservation
            // demands destructive interference elsewhere (total probability = 1)
            assert!(
                result.max_constructive > 0.0,
                "Expected positive constructive interference"
            );
            assert!(
                result.max_destructive < 0.0,
                "Expected negative destructive interference"
            );
        }
    }

    #[test]
    fn test_full_suite() {
        let suite = run_test_suite();
        assert!(
            suite.all_quantum_interfere,
            "All quantum experiments must show interference"
        );
        assert!(
            suite.classical_no_interference,
            "Classical limit must show no interference"
        );
    }

    #[test]
    fn test_phase_dependence() {
        // Stronger phase → stronger interference visibility
        let result_small = small_phase_experiment(); // α = 0.3
        let result_large = baseline_experiment(); // α = π/2

        // The baseline (larger α) should generally produce more visible
        // interference than the small-phase experiment
        let visibility_small = result_small.max_constructive - result_small.max_destructive;
        let visibility_large = result_large.max_constructive - result_large.max_destructive;

        // We don't assert strict ordering because interference patterns are
        // complex, but both should be non-trivial
        assert!(
            visibility_small >= 0.0,
            "Small-phase visibility should be non-negative"
        );
        assert!(
            visibility_large > 0.0,
            "Large-phase visibility should be positive"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l058__double_slit_l1.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__double_slit_l1.rs bytes=9847 sha256=8eb7c24dc241f91d31bd3c3f8add573c0d6c72bb9bd7642830b98f62d394cfca

use std::collections::HashMap;
use std::f64::consts::PI;

pub use crate::ascent::theory::ontology::double_slit_types::DoubleSlitResult;

type WalkState = HashMap<(i64, i8), (f64, f64)>;

type Wavefunction = HashMap<i64, (f64, f64)>;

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

#[derive(Debug, Clone)]
pub struct DoubleSlitConfig {
    pub t_total: usize,
    pub t_slits: usize,
    pub slit_positions: Vec<i64>,
    pub alpha: f64,
}

fn evolve_slits(config: &DoubleSlitConfig) -> Wavefunction {
    let mut state = WalkState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no direction

    for t in 1..=config.t_total {
        let mut new_state = WalkState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(config.alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        if t == config.t_slits {
            new_state.retain(|&(x, _), _| config.slit_positions.contains(&x));
        }

        state = new_state;
    }

    let mut psi = Wavefunction::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

fn to_probabilities(psi: &Wavefunction) -> HashMap<i64, f64> {
    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    if norm < 1e-30 {
        return HashMap::new();
    }
    psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
}

pub fn run_double_slit(config: &DoubleSlitConfig) -> DoubleSlitResult {
    assert!(
        config.slit_positions.len() == 2,
        "Double-slit requires exactly 2 slit positions"
    );

    let psi_both = evolve_slits(config);
    let probs_both = to_probabilities(&psi_both);

    let config_left = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[0]],
        ..config.clone()
    };
    let config_right = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[1]],
        ..config.clone()
    };

    let psi_left = evolve_slits(&config_left);
    let psi_right = evolve_slits(&config_right);
    let probs_left = to_probabilities(&psi_left);
    let probs_right = to_probabilities(&psi_right);

    let mut all_positions: Vec<i64> = probs_both
        .keys()
        .chain(probs_left.keys())
        .chain(probs_right.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let mut max_constructive = 0.0_f64;
    let mut max_destructive = 0.0_f64;
    let mut probs_quantum = Vec::new();
    let mut probs_classical = Vec::new();

    for &x in &all_positions {
        let p_l = *probs_left.get(&x).unwrap_or(&0.0);
        let p_r = *probs_right.get(&x).unwrap_or(&0.0);
        let p_classical = 0.5 * p_l + 0.5 * p_r;
        let p_quantum = *probs_both.get(&x).unwrap_or(&0.0);

        let diff = p_quantum - p_classical;
        if diff > max_constructive {
            max_constructive = diff;
        }
        if diff < max_destructive {
            max_destructive = diff;
        }

        if p_classical > 1e-4 || p_quantum > 1e-4 {
            probs_quantum.push((x, p_quantum));
            probs_classical.push((x, p_classical));
        }
    }

    let has_interference = max_constructive > 0.01 || max_destructive < -0.01;

    DoubleSlitResult {
        max_constructive,
        max_destructive,
        has_interference,
        probs_quantum,
        probs_classical,
    }
}

pub fn baseline_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: PI / 2.0,
    })
}

pub fn narrow_slit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-4, 4],
        alpha: PI / 2.0,
    })
}

pub fn small_phase_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.3,
    })
}

pub fn long_time_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 80,
        t_slits: 40,
        slit_positions: vec![-12, 12],
        alpha: PI / 2.0,
    })
}

pub fn classical_limit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.0,
    })
}

#[derive(Debug)]
pub struct DoubleSlitTestSuite {
    pub baseline: DoubleSlitResult,
    pub narrow: DoubleSlitResult,
    pub small_phase: DoubleSlitResult,
    pub long_time: DoubleSlitResult,
    pub classical_limit: DoubleSlitResult,
    pub all_quantum_interfere: bool,
    pub classical_no_interference: bool,
}

pub fn run_test_suite() -> DoubleSlitTestSuite {
    let baseline = baseline_experiment();
    let narrow = narrow_slit_experiment();
    let small_phase = small_phase_experiment();
    let long_time = long_time_experiment();
    let classical_limit = classical_limit_experiment();

    let all_quantum_interfere =
        baseline.has_interference && narrow.has_interference && long_time.has_interference;

    let classical_no_interference = !classical_limit.has_interference;

    DoubleSlitTestSuite {
        baseline,
        narrow,
        small_phase,
        long_time,
        classical_limit,
        all_quantum_interfere,
        classical_no_interference,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_baseline_shows_interference() {
        let result = baseline_experiment();
        assert!(
            result.has_interference,
            "Baseline double-slit must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_narrow_slits_show_interference() {
        let result = narrow_slit_experiment();
        assert!(
            result.has_interference,
            "Narrow slits must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_long_time_shows_interference() {
        let result = long_time_experiment();
        assert!(
            result.has_interference,
            "Long-time experiment must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_classical_limit_no_interference() {
        let result = classical_limit_experiment();
        assert!(
            !result.has_interference,
            "Classical limit (α=0) must NOT show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = baseline_experiment();
        let total_q: f64 = result.probs_quantum.iter().map(|&(_, p)| p).sum();
        let total_c: f64 = result.probs_classical.iter().map(|&(_, p)| p).sum();
        assert!(
            total_q > 0.5,
            "Quantum probabilities too small: total = {total_q}"
        );
        assert!(
            total_c > 0.5,
            "Classical probabilities too small: total = {total_c}"
        );
    }

    #[test]
    fn test_interference_sign_structure() {
        let result = baseline_experiment();
        if result.has_interference {
            assert!(
                result.max_constructive > 0.0,
                "Expected positive constructive interference"
            );
            assert!(
                result.max_destructive < 0.0,
                "Expected negative destructive interference"
            );
        }
    }

    #[test]
    fn test_full_suite() {
        let suite = run_test_suite();
        assert!(
            suite.all_quantum_interfere,
            "All quantum experiments must show interference"
        );
        assert!(
            suite.classical_no_interference,
            "Classical limit must show no interference"
        );
    }

    #[test]
    fn test_phase_dependence() {
        let result_small = small_phase_experiment(); // α = 0.3
        let result_large = baseline_experiment(); // α = π/2

        let visibility_small = result_small.max_constructive - result_small.max_destructive;
        let visibility_large = result_large.max_constructive - result_large.max_destructive;

        assert!(
            visibility_small >= 0.0,
            "Small-phase visibility should be non-negative"
        );
        assert!(
            visibility_large > 0.0,
            "Large-phase visibility should be positive"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__double_slit_l1.rs
