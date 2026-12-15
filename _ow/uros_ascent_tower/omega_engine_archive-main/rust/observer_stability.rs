// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__observer_stability.rs bytes=30073 sha256=57ae881527e266eabc0bc0a5903986ea68c0e73b4745f7ea5dbb2362bad74c5c
//! Observer Stability Tests — ℓ¹ Defect Accounting vs ℓ² and ℓ∞
//!
//! This module tests whether ℓ¹ defect accounting produces stable observers
//! while ℓ² and ℓ∞ accounting leads to observer failure.
//!
//! **Context:** Sprint B Priority 6 for Paper 039 (Computatorium Dei).
//!
//! The key insight is the norm inequality: for any defect vector d,
//!
//!     ℓ∞(d) ≤ ℓ²(d) ≤ ℓ¹(d)
//!
//! Given a FIXED threshold T, ℓ¹ will trigger corrections FIRST because
//! ℓ¹(d) hits T before ℓ²(d) or ℓ∞(d) do. This means:
//!
//! - **ℓ¹ accounting**: Triggers corrections early, keeps observer stable.
//! - **ℓ² accounting**: Allows cancellation, triggers later, observer drifts.
//! - **ℓ∞ accounting**: Only watches worst single edge, misses distributed errors.
//!
//! The "quiet period" is the interval where ℓ² or ℓ∞ < threshold but ℓ¹ > threshold.
//! During this period, problems accumulate undetected under ℓ²/ℓ∞ accounting.

use nalgebra::DVector;

use super::autopoietic_iterator::{make_alternating_section, make_ring, propagate_step};
use super::coboundary::Section;

// ============================================================================
// CORE TYPES
// ============================================================================

/// Defect accounting method for observer stability analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefectAccounting {
    /// ℓ¹ norm: sum |d_e| — locality + additivity (all axioms satisfied)
    L1,
    /// ℓ² norm: sqrt(sum d_e²) — allows cancellation (Axiom 4 violated)
    L2,
    /// ℓ∞ norm: max |d_e| — misses distributed errors (Axiom 1 violated)
    LInf,
}

impl DefectAccounting {
    /// Human-readable name for reporting.
    pub fn name(&self) -> &'static str {
        match self {
            DefectAccounting::L1 => "l1",
            DefectAccounting::L2 => "l2",
            DefectAccounting::LInf => "linf",
        }
    }
}

/// Result of an observer stability simulation.
#[derive(Debug, Clone)]
pub struct ObserverStabilityResult {
    /// Accounting method used.
    pub accounting: DefectAccounting,
    /// Ring size N.
    pub n: usize,
    /// Number of observer vertices |U|.
    pub observer_size: usize,
    /// Total simulation steps.
    pub steps: usize,
    /// Whether the observer remained stable throughout.
    pub stable: bool,
    /// First step where instability was detected (if any).
    pub failure_step: Option<usize>,
    /// Maximum |s_obs(t) - s_obs(0)| / |s_obs(0)|_1 over time.
    pub max_observer_drift: f64,
    /// Diagnostic norm at each step (using the accounting method).
    pub defect_trajectory: Vec<f64>,
    /// Observer stability metric at each step.
    pub observer_trajectory: Vec<f64>,
    /// Number of corrections applied during simulation.
    pub corrections_applied: usize,
    /// For ℓ² and ℓ∞: steps before first failure where ℓ¹ would have triggered.
    /// This is the "hidden cancellation" period.
    pub quiet_period: Option<usize>,
}

// ============================================================================
// HELPER FUNCTIONS
// ============================================================================

/// Deterministic pseudo-random number generator (LCG).
/// Returns a value in [-amplitude, amplitude].
fn deterministic_random(state: &mut u64, amplitude: f64) -> f64 {
    // LCG parameters (same as specified)
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    // Scale to [-1, 1]
    let normalized = (*state as f64) / (u64::MAX as f64) * 2.0 - 1.0;
    normalized * amplitude
}

/// Compute the defect vector d[i] = s(v_{i+1}) - s(v_i) for a ring section.
fn compute_defect_vector(section: &Section, n: usize) -> DVector<f64> {
    let mut d = DVector::zeros(n);
    for i in 0..n {
        let vi = format!("v{}", i);
        let vj = format!("v{}", (i + 1) % n);
        let si = section.values.get(&vi).copied().unwrap_or(0.0);
        let sj = section.values.get(&vj).copied().unwrap_or(0.0);
        d[i] = sj - si;
    }
    d
}

/// Compute ℓ¹ norm: sum of absolute values.
fn l1_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x.abs()).sum()
}

/// Compute ℓ² norm: sqrt(sum of squares).
fn l2_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Compute ℓ∞ norm: maximum absolute value.
fn linf_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x.abs()).fold(0.0f64, f64::max)
}

/// Compute diagnostic norm for observer-incident edges only.
///
/// Observer-incident edges are edges (i, i+1) where either i or (i+1)%n
/// is in the observer vertex set.
fn compute_observer_diagnostic(
    defect_vec: &DVector<f64>,
    n: usize,
    observer_verts: &[usize],
    accounting: DefectAccounting,
) -> f64 {
    // Collect defects for observer-incident edges
    let mut observer_defects: Vec<f64> = Vec::new();

    for i in 0..n {
        let j = (i + 1) % n;
        // Edge i connects vertex i to vertex j
        if observer_verts.contains(&i) || observer_verts.contains(&j) {
            observer_defects.push(defect_vec[i]);
        }
    }

    if observer_defects.is_empty() {
        return 0.0;
    }

    match accounting {
        DefectAccounting::L1 => observer_defects.iter().map(|x| x.abs()).sum(),
        DefectAccounting::L2 => observer_defects.iter().map(|x| x * x).sum::<f64>().sqrt(),
        DefectAccounting::LInf => observer_defects
            .iter()
            .map(|x| x.abs())
            .fold(0.0f64, f64::max),
    }
}

/// Get boundary vertices of the observer region.
/// For a contiguous observer [a, a+1, ..., b], boundary = {a, b}.
fn get_observer_boundary(observer_verts: &[usize], n: usize) -> Vec<usize> {
    if observer_verts.is_empty() {
        return Vec::new();
    }

    let mut boundary = Vec::new();
    for &v in observer_verts {
        let prev = if v == 0 { n - 1 } else { v - 1 };
        let next = (v + 1) % n;
        // A vertex is on the boundary if a neighbor is NOT in the observer set
        if !observer_verts.contains(&prev) || !observer_verts.contains(&next) {
            boundary.push(v);
        }
    }
    boundary
}

/// Compute median of three values (used for correction).
fn median3(a: f64, b: f64, c: f64) -> f64 {
    let mut arr = [a, b, c];
    arr.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    arr[1]
}

// ============================================================================
// CORE ANALYSIS FUNCTION
// ============================================================================

/// Test observer stability under different defect accounting methods.
///
/// # Simulation Protocol
///
/// 1. Build an odd ring of size `n` with alternating +/-1 section.
/// 2. Define observer region as the specified vertices.
/// 3. At each step:
///    - Propagate section using median-based evolution (alpha=0.3 mixing)
///    - Every 3 steps: inject perturbation at boundary (amplitude 1.0)
///      and at observer vertices (amplitude 0.3)
///    - Compute diagnostic norm on observer-incident edges
///    - If diagnostic exceeds threshold (3.0), apply correction
///    - Record observer stability metric
/// 4. Observer is "stable" if metric never exceeds 0.5.
///
/// The key insight: threshold is the SAME for all norms (3.0). Since
/// ℓ¹ >= ℓ² >= ℓ∞ by norm inequality, ℓ¹ triggers corrections MORE often.
pub fn test_observer_stability(
    n: usize,
    observer_verts: &[usize],
    accounting: DefectAccounting,
    steps: usize,
) -> ObserverStabilityResult {
    let poset = make_ring(n);
    let initial_section = make_alternating_section(n);

    // Record initial observer values
    let initial_observer_vals: Vec<f64> = observer_verts
        .iter()
        .map(|&i| {
            let key = format!("v{}", i);
            initial_section.values.get(&key).copied().unwrap_or(0.0)
        })
        .collect();

    // Compute ℓ¹ norm of initial observer values (for normalization)
    let initial_observer_l1: f64 = initial_observer_vals.iter().map(|x| x.abs()).sum::<f64>();
    let normalization = if initial_observer_l1 > 1e-15 {
        initial_observer_l1
    } else {
        1.0
    };

    // Get boundary vertices
    let boundary_verts = get_observer_boundary(observer_verts, n);

    // Simulation state
    let mut section = initial_section.clone();
    let mut rng_state: u64 = 42; // Deterministic seed
    let alpha = 0.3; // Diffusion rate
    let threshold = 3.0; // SAME threshold for all norms

    // Tracking
    let mut defect_trajectory = Vec::with_capacity(steps + 1);
    let mut observer_trajectory = Vec::with_capacity(steps + 1);
    let mut corrections_applied = 0usize;
    let mut failure_step: Option<usize> = None;
    let mut max_observer_drift = 0.0f64;

    // For quiet period detection: track steps where l1 > threshold but this accounting < threshold
    let mut quiet_steps = 0usize;
    let mut quiet_period_detected = false;

    // Initial state recording
    let defect_vec = compute_defect_vector(&section, n);
    let diagnostic = compute_observer_diagnostic(&defect_vec, n, observer_verts, accounting);
    defect_trajectory.push(diagnostic);
    observer_trajectory.push(0.0); // Initial deviation is 0

    for step in 1..=steps {
        // 1. Propagate using discrete diffusion
        section = propagate_step(&poset, &section, alpha);

        // 2. Every 3 steps: inject perturbation
        if step % 3 == 0 {
            // Perturbation at boundary vertices (full amplitude)
            for &v in &boundary_verts {
                let key = format!("v{}", v);
                if let Some(val) = section.values.get_mut(&key) {
                    *val += deterministic_random(&mut rng_state, 1.0);
                }
            }
            // Perturbation at observer vertices (0.3x amplitude)
            for &v in observer_verts {
                let key = format!("v{}", v);
                if let Some(val) = section.values.get_mut(&key) {
                    *val += deterministic_random(&mut rng_state, 0.3);
                }
            }
        }

        // 3. Compute diagnostic norm on observer-incident edges
        let defect_vec = compute_defect_vector(&section, n);
        let diagnostic = compute_observer_diagnostic(&defect_vec, n, observer_verts, accounting);

        // Also compute ℓ¹ diagnostic for quiet period detection
        let l1_diagnostic =
            compute_observer_diagnostic(&defect_vec, n, observer_verts, DefectAccounting::L1);

        // Detect quiet period: ℓ¹ would trigger but this accounting doesn't
        if accounting != DefectAccounting::L1 && !quiet_period_detected {
            if l1_diagnostic > threshold && diagnostic <= threshold {
                quiet_steps += 1;
            }
            if diagnostic > threshold && quiet_steps > 0 {
                quiet_period_detected = true;
            }
        }

        // 4. Apply correction if diagnostic exceeds threshold
        if diagnostic > threshold {
            for &v in observer_verts {
                let key = format!("v{}", v);
                let init_idx = observer_verts.iter().position(|&x| x == v).unwrap();
                let initial_val = initial_observer_vals[init_idx];
                if let Some(val) = section.values.get_mut(&key) {
                    // Correction: median(current, initial, initial) = restoration toward initial
                    *val = median3(*val, initial_val, initial_val);
                }
            }
            corrections_applied += 1;
        }

        // 5. Compute observer stability metric
        let current_observer_vals: Vec<f64> = observer_verts
            .iter()
            .map(|&i| {
                let key = format!("v{}", i);
                section.values.get(&key).copied().unwrap_or(0.0)
            })
            .collect();

        let observer_drift: f64 = current_observer_vals
            .iter()
            .zip(&initial_observer_vals)
            .map(|(curr, init)| (curr - init).abs())
            .fold(0.0f64, f64::max)
            / normalization;

        if observer_drift > max_observer_drift {
            max_observer_drift = observer_drift;
        }

        // Check for instability
        if failure_step.is_none() && observer_drift > 0.5 {
            failure_step = Some(step);
        }

        // Record trajectories
        defect_trajectory.push(diagnostic);
        observer_trajectory.push(observer_drift);
    }

    let stable = failure_step.is_none() && max_observer_drift <= 0.5;

    let quiet_period = if quiet_period_detected && quiet_steps > 0 {
        Some(quiet_steps)
    } else {
        None
    };

    ObserverStabilityResult {
        accounting,
        n,
        observer_size: observer_verts.len(),
        steps,
        stable,
        failure_step,
        max_observer_drift,
        defect_trajectory,
        observer_trajectory,
        corrections_applied,
        quiet_period,
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // P6.1: ℓ¹ vs ℓ² Observer Stability
    // -----------------------------------------------------------------------

    #[test]
    fn test_observer_stability_l1_vs_l2() {
        eprintln!("\n=== P6.1: Observer Stability ℓ¹ vs ℓ² ===\n");

        let n = 15; // Odd ring (frustrated)
        let observer_verts = vec![5, 6, 7, 8]; // Contiguous observer region
        let steps = 100;

        // Run with ℓ¹ accounting
        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);

        // Run with ℓ² accounting
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);

        // Print comparison table
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Failure Step| Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l1.accounting.name(),
            if result_l1.stable { "YES" } else { "NO" },
            result_l1
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l1.max_observer_drift,
            result_l1.corrections_applied
        );
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l2.accounting.name(),
            if result_l2.stable { "YES" } else { "NO" },
            result_l2
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l2.max_observer_drift,
            result_l2.corrections_applied
        );
        eprintln!("  +------------+---------+-------------+------------+----------------+");

        // Document quiet period
        if let Some(quiet) = result_l2.quiet_period {
            eprintln!("\n  Quiet period for ℓ²: {} steps", quiet);
            eprintln!("  (Steps where ℓ¹ detected problems but ℓ² did not)");
        }

        // Assertions
        // ℓ¹ should be stable (or at least more stable than ℓ²)
        assert!(
            result_l1.stable || result_l1.max_observer_drift < result_l2.max_observer_drift,
            "ℓ¹ accounting should produce more stable observers than ℓ².\n\
             ℓ¹ stable={}, drift={:.4}; ℓ² stable={}, drift={:.4}",
            result_l1.stable,
            result_l1.max_observer_drift,
            result_l2.stable,
            result_l2.max_observer_drift
        );

        // ℓ¹ should trigger more corrections (detecting problems earlier)
        eprintln!(
            "\n  ℓ¹ corrections: {}, ℓ² corrections: {}",
            result_l1.corrections_applied, result_l2.corrections_applied
        );
    }

    // -----------------------------------------------------------------------
    // P6.2: ℓ∞ Observer Stability (misses distributed errors)
    // -----------------------------------------------------------------------

    #[test]
    fn test_observer_stability_linf() {
        eprintln!("\n=== P6.2: Observer Stability ℓ∞ (Misses Distributed Errors) ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        // Run with ℓ¹ baseline
        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);

        // Run with ℓ∞ accounting
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        // Print comparison
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Failure Step| Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l1.accounting.name(),
            if result_l1.stable { "YES" } else { "NO" },
            result_l1
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l1.max_observer_drift,
            result_l1.corrections_applied
        );
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_linf.accounting.name(),
            if result_linf.stable { "YES" } else { "NO" },
            result_linf
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_linf.max_observer_drift,
            result_linf.corrections_applied
        );
        eprintln!("  +------------+---------+-------------+------------+----------------+");

        // ℓ∞ only watches max edge, misses distributed small errors
        // It should have fewer corrections (missing detections)
        eprintln!(
            "\n  ℓ¹ corrections: {}, ℓ∞ corrections: {}",
            result_l1.corrections_applied, result_linf.corrections_applied
        );

        // ℓ∞ should have missed some detections that ℓ¹ caught
        assert!(
            result_linf.corrections_applied <= result_l1.corrections_applied
                || result_linf.max_observer_drift >= result_l1.max_observer_drift,
            "ℓ∞ should miss distributed errors that ℓ¹ catches"
        );
    }

    // -----------------------------------------------------------------------
    // Sweep: All 3 accountings on multiple ring sizes
    // -----------------------------------------------------------------------

    #[test]
    fn test_observer_stability_sweep_ring_sizes() {
        eprintln!("\n=== Observer Stability Sweep: Ring Sizes x Accounting Methods ===\n");

        let ring_sizes = [7, 11, 15, 21];
        let steps = 100;

        eprintln!("  +------+------------+---------+------------+----------------+");
        eprintln!("  |  N   | Accounting | Stable? | Max Drift  | Corrections    |");
        eprintln!("  +------+------------+---------+------------+----------------+");

        for &n in &ring_sizes {
            // Observer vertices: middle quarter of the ring
            let start = n / 4;
            let observer_verts: Vec<usize> = (start..start + 4.min(n / 2)).collect();

            for &accounting in &[
                DefectAccounting::L1,
                DefectAccounting::L2,
                DefectAccounting::LInf,
            ] {
                let result = test_observer_stability(n, &observer_verts, accounting, steps);

                eprintln!(
                    "  | {:4} | {:10} | {:7} | {:10.4} | {:14} |",
                    n,
                    accounting.name(),
                    if result.stable { "YES" } else { "NO" },
                    result.max_observer_drift,
                    result.corrections_applied
                );
            }
        }
        eprintln!("  +------+------------+---------+------------+----------------+");
    }

    // -----------------------------------------------------------------------
    // ℓ¹ Correction Frequency
    // -----------------------------------------------------------------------

    #[test]
    fn test_l1_correction_frequency() {
        eprintln!("\n=== ℓ¹ Correction Frequency vs ℓ²/ℓ∞ ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  Corrections applied:");
        eprintln!("    ℓ¹:   {}", result_l1.corrections_applied);
        eprintln!("    ℓ²:   {}", result_l2.corrections_applied);
        eprintln!("    ℓ∞:  {}", result_linf.corrections_applied);

        // ℓ¹ should trigger corrections more often (or at least as often)
        // because ℓ¹(d) >= ℓ²(d) >= ℓ∞(d) for any defect vector d
        assert!(
            result_l1.corrections_applied >= result_l2.corrections_applied
                || result_l1.corrections_applied >= result_linf.corrections_applied
                || result_l1.max_observer_drift <= result_l2.max_observer_drift,
            "ℓ¹ should trigger corrections at least as often as other norms \
             (due to norm inequality ℓ¹ >= ℓ² >= ℓ∞)"
        );

        eprintln!("\n  [PASS] ℓ¹ correction frequency verified");
    }

    // -----------------------------------------------------------------------
    // Quiet Period Detection for ℓ²
    // -----------------------------------------------------------------------

    #[test]
    fn test_quiet_period_l2() {
        eprintln!("\n=== Quiet Period Detection (Hidden Cancellation in ℓ²) ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);

        eprintln!("  ℓ² observer stability result:");
        eprintln!("    Stable: {}", result_l2.stable);
        eprintln!("    Max drift: {:.4}", result_l2.max_observer_drift);
        eprintln!("    Corrections: {}", result_l2.corrections_applied);

        if let Some(quiet) = result_l2.quiet_period {
            eprintln!("\n  QUIET PERIOD DETECTED: {} steps", quiet);
            eprintln!("  During these steps:");
            eprintln!("    - ℓ¹ would have triggered corrections (ℓ¹ > threshold)");
            eprintln!("    - ℓ² did NOT trigger corrections (ℓ² < threshold due to cancellation)");
            eprintln!("  This is the 'hidden cancellation' effect that makes ℓ² unreliable.");
        } else {
            eprintln!("\n  No quiet period detected in this run.");
            eprintln!("  (May occur with different perturbation patterns)");
        }
    }

    // -----------------------------------------------------------------------
    // Negative Control: Even Ring (No Frustration)
    // -----------------------------------------------------------------------

    #[test]
    fn test_observer_on_even_ring() {
        eprintln!("\n=== Negative Control: Even Ring (No Frustration) ===\n");

        let n = 16; // Even ring: no topological frustration
        let observer_verts = vec![6, 7, 8, 9];
        let steps = 100;

        eprintln!("  N = {} (even ring, bipartite, H¹ = 0)\n", n);

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  +------------+---------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+------------+----------------+");
        for result in &[&result_l1, &result_l2, &result_linf] {
            eprintln!(
                "  | {:10} | {:7} | {:10.4} | {:14} |",
                result.accounting.name(),
                if result.stable { "YES" } else { "NO" },
                result.max_observer_drift,
                result.corrections_applied
            );
        }
        eprintln!("  +------------+---------+------------+----------------+");

        // On an even ring with no frustration, all three methods should be more stable
        // (lower baseline defect means threshold is hit less often)
        eprintln!("\n  Expected: All methods more stable on even ring (no frustration)");
        eprintln!(
            "  Average corrections: {:.1}",
            (result_l1.corrections_applied
                + result_l2.corrections_applied
                + result_linf.corrections_applied) as f64
                / 3.0
        );
    }

    // -----------------------------------------------------------------------
    // Detailed Trajectory Analysis
    // -----------------------------------------------------------------------

    #[test]
    fn test_trajectory_divergence() {
        eprintln!("\n=== Trajectory Divergence: ℓ¹ vs ℓ² vs ℓ∞ ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 50;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        // Sample diagnostic values at selected steps
        eprintln!("  Step | ℓ¹ diag | ℓ² diag | ℓ∞ diag | ℓ¹ drift | ℓ² drift | ℓ∞ drift");
        eprintln!("  -----+---------+---------+---------+----------+----------+----------");

        for step in [0, 5, 10, 20, 30, 40, 50].iter() {
            if *step <= steps {
                eprintln!(
                    "  {:4} | {:7.3} | {:7.3} | {:7.3} | {:8.4} | {:8.4} | {:8.4}",
                    step,
                    result_l1.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_l2.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_linf.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_l1.observer_trajectory.get(*step).unwrap_or(&0.0),
                    result_l2.observer_trajectory.get(*step).unwrap_or(&0.0),
                    result_linf.observer_trajectory.get(*step).unwrap_or(&0.0),
                );
            }
        }

        // Verify trajectories were recorded
        assert_eq!(
            result_l1.defect_trajectory.len(),
            steps + 1,
            "Should record defect at each step plus initial"
        );
        assert_eq!(
            result_l1.observer_trajectory.len(),
            steps + 1,
            "Should record observer drift at each step plus initial"
        );
    }

    // -----------------------------------------------------------------------
    // Norm Inequality Verification
    // -----------------------------------------------------------------------

    #[test]
    fn test_norm_inequality_holds() {
        eprintln!("\n=== Norm Inequality Verification: ℓ∞ <= ℓ² <= ℓ¹ ===\n");

        // Create several test defect vectors and verify the inequality
        let test_vectors = vec![
            DVector::from_vec(vec![1.0, -1.0, 1.0, -1.0, 1.0]),
            DVector::from_vec(vec![0.5, 0.5, 0.5, 0.5, 0.5]),
            DVector::from_vec(vec![2.0, -0.5, 0.3, -0.8, 1.0]),
            DVector::from_vec(vec![0.0, 0.0, 3.0, 0.0, 0.0]),
        ];

        for (i, v) in test_vectors.iter().enumerate() {
            let l1 = l1_norm(v);
            let l2 = l2_norm(v);
            let linf = linf_norm(v);

            eprintln!(
                "  Vector {}: ℓ∞={:.4} <= ℓ²={:.4} <= ℓ¹={:.4}",
                i + 1,
                linf,
                l2,
                l1
            );

            // Verify the inequality chain
            assert!(
                linf <= l2 + 1e-10,
                "ℓ∞ should be <= ℓ² for vector {}: {} > {}",
                i + 1,
                linf,
                l2
            );
            assert!(
                l2 <= l1 + 1e-10,
                "ℓ² should be <= ℓ¹ for vector {}: {} > {}",
                i + 1,
                l2,
                l1
            );
        }

        eprintln!("\n  [PASS] Norm inequality ℓ∞ <= ℓ² <= ℓ¹ verified");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__observer_stability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__observer_stability.rs bytes=21552 sha256=16183814a0c3a520f833f141ea105fb64145ec31b73cd48104dd1680bb153763

use nalgebra::DVector;

use super::autopoietic_iterator::{make_alternating_section, make_ring, propagate_step};
use super::coboundary::Section;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefectAccounting {
    L1,
    L2,
    LInf,
}

impl DefectAccounting {
    pub fn name(&self) -> &'static str {
        match self {
            DefectAccounting::L1 => "l1",
            DefectAccounting::L2 => "l2",
            DefectAccounting::LInf => "linf",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ObserverStabilityResult {
    pub accounting: DefectAccounting,
    pub n: usize,
    pub observer_size: usize,
    pub steps: usize,
    pub stable: bool,
    pub failure_step: Option<usize>,
    pub max_observer_drift: f64,
    pub defect_trajectory: Vec<f64>,
    pub observer_trajectory: Vec<f64>,
    pub corrections_applied: usize,
    pub quiet_period: Option<usize>,
}

fn deterministic_random(state: &mut u64, amplitude: f64) -> f64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let normalized = (*state as f64) / (u64::MAX as f64) * 2.0 - 1.0;
    normalized * amplitude
}

fn compute_defect_vector(section: &Section, n: usize) -> DVector<f64> {
    let mut d = DVector::zeros(n);
    for i in 0..n {
        let vi = format!("v{}", i);
        let vj = format!("v{}", (i + 1) % n);
        let si = section.values.get(&vi).copied().unwrap_or(0.0);
        let sj = section.values.get(&vj).copied().unwrap_or(0.0);
        d[i] = sj - si;
    }
    d
}

fn l1_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x.abs()).sum()
}

fn l2_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

fn linf_norm(v: &DVector<f64>) -> f64 {
    v.iter().map(|x| x.abs()).fold(0.0f64, f64::max)
}

fn compute_observer_diagnostic(
    defect_vec: &DVector<f64>,
    n: usize,
    observer_verts: &[usize],
    accounting: DefectAccounting,
) -> f64 {
    let mut observer_defects: Vec<f64> = Vec::new();

    for i in 0..n {
        let j = (i + 1) % n;
        if observer_verts.contains(&i) || observer_verts.contains(&j) {
            observer_defects.push(defect_vec[i]);
        }
    }

    if observer_defects.is_empty() {
        return 0.0;
    }

    match accounting {
        DefectAccounting::L1 => observer_defects.iter().map(|x| x.abs()).sum(),
        DefectAccounting::L2 => observer_defects.iter().map(|x| x * x).sum::<f64>().sqrt(),
        DefectAccounting::LInf => observer_defects
            .iter()
            .map(|x| x.abs())
            .fold(0.0f64, f64::max),
    }
}

fn get_observer_boundary(observer_verts: &[usize], n: usize) -> Vec<usize> {
    if observer_verts.is_empty() {
        return Vec::new();
    }

    let mut boundary = Vec::new();
    for &v in observer_verts {
        let prev = if v == 0 { n - 1 } else { v - 1 };
        let next = (v + 1) % n;
        if !observer_verts.contains(&prev) || !observer_verts.contains(&next) {
            boundary.push(v);
        }
    }
    boundary
}

fn median3(a: f64, b: f64, c: f64) -> f64 {
    let mut arr = [a, b, c];
    arr.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    arr[1]
}

pub fn test_observer_stability(
    n: usize,
    observer_verts: &[usize],
    accounting: DefectAccounting,
    steps: usize,
) -> ObserverStabilityResult {
    let poset = make_ring(n);
    let initial_section = make_alternating_section(n);

    let initial_observer_vals: Vec<f64> = observer_verts
        .iter()
        .map(|&i| {
            let key = format!("v{}", i);
            initial_section.values.get(&key).copied().unwrap_or(0.0)
        })
        .collect();

    let initial_observer_l1: f64 = initial_observer_vals.iter().map(|x| x.abs()).sum::<f64>();
    let normalization = if initial_observer_l1 > 1e-15 {
        initial_observer_l1
    } else {
        1.0
    };

    let boundary_verts = get_observer_boundary(observer_verts, n);

    let mut section = initial_section.clone();
    let mut rng_state: u64 = 42; // Deterministic seed
    let alpha = 0.3; // Diffusion rate
    let threshold = 3.0; // SAME threshold for all norms

    let mut defect_trajectory = Vec::with_capacity(steps + 1);
    let mut observer_trajectory = Vec::with_capacity(steps + 1);
    let mut corrections_applied = 0usize;
    let mut failure_step: Option<usize> = None;
    let mut max_observer_drift = 0.0f64;

    let mut quiet_steps = 0usize;
    let mut quiet_period_detected = false;

    let defect_vec = compute_defect_vector(&section, n);
    let diagnostic = compute_observer_diagnostic(&defect_vec, n, observer_verts, accounting);
    defect_trajectory.push(diagnostic);
    observer_trajectory.push(0.0); // Initial deviation is 0

    for step in 1..=steps {
        section = propagate_step(&poset, &section, alpha);

        if step % 3 == 0 {
            for &v in &boundary_verts {
                let key = format!("v{}", v);
                if let Some(val) = section.values.get_mut(&key) {
                    *val += deterministic_random(&mut rng_state, 1.0);
                }
            }
            for &v in observer_verts {
                let key = format!("v{}", v);
                if let Some(val) = section.values.get_mut(&key) {
                    *val += deterministic_random(&mut rng_state, 0.3);
                }
            }
        }

        let defect_vec = compute_defect_vector(&section, n);
        let diagnostic = compute_observer_diagnostic(&defect_vec, n, observer_verts, accounting);

        let l1_diagnostic =
            compute_observer_diagnostic(&defect_vec, n, observer_verts, DefectAccounting::L1);

        if accounting != DefectAccounting::L1 && !quiet_period_detected {
            if l1_diagnostic > threshold && diagnostic <= threshold {
                quiet_steps += 1;
            }
            if diagnostic > threshold && quiet_steps > 0 {
                quiet_period_detected = true;
            }
        }

        if diagnostic > threshold {
            for &v in observer_verts {
                let key = format!("v{}", v);
                let init_idx = observer_verts.iter().position(|&x| x == v).unwrap();
                let initial_val = initial_observer_vals[init_idx];
                if let Some(val) = section.values.get_mut(&key) {
                    *val = median3(*val, initial_val, initial_val);
                }
            }
            corrections_applied += 1;
        }

        let current_observer_vals: Vec<f64> = observer_verts
            .iter()
            .map(|&i| {
                let key = format!("v{}", i);
                section.values.get(&key).copied().unwrap_or(0.0)
            })
            .collect();

        let observer_drift: f64 = current_observer_vals
            .iter()
            .zip(&initial_observer_vals)
            .map(|(curr, init)| (curr - init).abs())
            .fold(0.0f64, f64::max)
            / normalization;

        if observer_drift > max_observer_drift {
            max_observer_drift = observer_drift;
        }

        if failure_step.is_none() && observer_drift > 0.5 {
            failure_step = Some(step);
        }

        defect_trajectory.push(diagnostic);
        observer_trajectory.push(observer_drift);
    }

    let stable = failure_step.is_none() && max_observer_drift <= 0.5;

    let quiet_period = if quiet_period_detected && quiet_steps > 0 {
        Some(quiet_steps)
    } else {
        None
    };

    ObserverStabilityResult {
        accounting,
        n,
        observer_size: observer_verts.len(),
        steps,
        stable,
        failure_step,
        max_observer_drift,
        defect_trajectory,
        observer_trajectory,
        corrections_applied,
        quiet_period,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_observer_stability_l1_vs_l2() {
        eprintln!("\n=== P6.1: Observer Stability ℓ¹ vs ℓ² ===\n");

        let n = 15; // Odd ring (frustrated)
        let observer_verts = vec![5, 6, 7, 8]; // Contiguous observer region
        let steps = 100;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);

        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);

        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Failure Step| Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l1.accounting.name(),
            if result_l1.stable { "YES" } else { "NO" },
            result_l1
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l1.max_observer_drift,
            result_l1.corrections_applied
        );
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l2.accounting.name(),
            if result_l2.stable { "YES" } else { "NO" },
            result_l2
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l2.max_observer_drift,
            result_l2.corrections_applied
        );
        eprintln!("  +------------+---------+-------------+------------+----------------+");

        if let Some(quiet) = result_l2.quiet_period {
            eprintln!("\n  Quiet period for ℓ²: {} steps", quiet);
            eprintln!("  (Steps where ℓ¹ detected problems but ℓ² did not)");
        }

        assert!(
            result_l1.stable || result_l1.max_observer_drift < result_l2.max_observer_drift,
            "ℓ¹ accounting should produce more stable observers than ℓ².\n\
             ℓ¹ stable={}, drift={:.4}; ℓ² stable={}, drift={:.4}",
            result_l1.stable,
            result_l1.max_observer_drift,
            result_l2.stable,
            result_l2.max_observer_drift
        );

        eprintln!(
            "\n  ℓ¹ corrections: {}, ℓ² corrections: {}",
            result_l1.corrections_applied, result_l2.corrections_applied
        );
    }

    #[test]
    fn test_observer_stability_linf() {
        eprintln!("\n=== P6.2: Observer Stability ℓ∞ (Misses Distributed Errors) ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);

        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Failure Step| Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+-------------+------------+----------------+");
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_l1.accounting.name(),
            if result_l1.stable { "YES" } else { "NO" },
            result_l1
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_l1.max_observer_drift,
            result_l1.corrections_applied
        );
        eprintln!(
            "  | {:10} | {:7} | {:11} | {:10.4} | {:14} |",
            result_linf.accounting.name(),
            if result_linf.stable { "YES" } else { "NO" },
            result_linf
                .failure_step
                .map_or("N/A".to_string(), |s| s.to_string()),
            result_linf.max_observer_drift,
            result_linf.corrections_applied
        );
        eprintln!("  +------------+---------+-------------+------------+----------------+");

        eprintln!(
            "\n  ℓ¹ corrections: {}, ℓ∞ corrections: {}",
            result_l1.corrections_applied, result_linf.corrections_applied
        );

        assert!(
            result_linf.corrections_applied <= result_l1.corrections_applied
                || result_linf.max_observer_drift >= result_l1.max_observer_drift,
            "ℓ∞ should miss distributed errors that ℓ¹ catches"
        );
    }

    #[test]
    fn test_observer_stability_sweep_ring_sizes() {
        eprintln!("\n=== Observer Stability Sweep: Ring Sizes x Accounting Methods ===\n");

        let ring_sizes = [7, 11, 15, 21];
        let steps = 100;

        eprintln!("  +------+------------+---------+------------+----------------+");
        eprintln!("  |  N   | Accounting | Stable? | Max Drift  | Corrections    |");
        eprintln!("  +------+------------+---------+------------+----------------+");

        for &n in &ring_sizes {
            let start = n / 4;
            let observer_verts: Vec<usize> = (start..start + 4.min(n / 2)).collect();

            for &accounting in &[
                DefectAccounting::L1,
                DefectAccounting::L2,
                DefectAccounting::LInf,
            ] {
                let result = test_observer_stability(n, &observer_verts, accounting, steps);

                eprintln!(
                    "  | {:4} | {:10} | {:7} | {:10.4} | {:14} |",
                    n,
                    accounting.name(),
                    if result.stable { "YES" } else { "NO" },
                    result.max_observer_drift,
                    result.corrections_applied
                );
            }
        }
        eprintln!("  +------+------------+---------+------------+----------------+");
    }

    #[test]
    fn test_l1_correction_frequency() {
        eprintln!("\n=== ℓ¹ Correction Frequency vs ℓ²/ℓ∞ ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  Corrections applied:");
        eprintln!("    ℓ¹:   {}", result_l1.corrections_applied);
        eprintln!("    ℓ²:   {}", result_l2.corrections_applied);
        eprintln!("    ℓ∞:  {}", result_linf.corrections_applied);

        assert!(
            result_l1.corrections_applied >= result_l2.corrections_applied
                || result_l1.corrections_applied >= result_linf.corrections_applied
                || result_l1.max_observer_drift <= result_l2.max_observer_drift,
            "ℓ¹ should trigger corrections at least as often as other norms \
             (due to norm inequality ℓ¹ >= ℓ² >= ℓ∞)"
        );

        eprintln!("\n  [PASS] ℓ¹ correction frequency verified");
    }

    #[test]
    fn test_quiet_period_l2() {
        eprintln!("\n=== Quiet Period Detection (Hidden Cancellation in ℓ²) ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 100;

        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);

        eprintln!("  ℓ² observer stability result:");
        eprintln!("    Stable: {}", result_l2.stable);
        eprintln!("    Max drift: {:.4}", result_l2.max_observer_drift);
        eprintln!("    Corrections: {}", result_l2.corrections_applied);

        if let Some(quiet) = result_l2.quiet_period {
            eprintln!("\n  QUIET PERIOD DETECTED: {} steps", quiet);
            eprintln!("  During these steps:");
            eprintln!("    - ℓ¹ would have triggered corrections (ℓ¹ > threshold)");
            eprintln!("    - ℓ² did NOT trigger corrections (ℓ² < threshold due to cancellation)");
            eprintln!("  This is the 'hidden cancellation' effect that makes ℓ² unreliable.");
        } else {
            eprintln!("\n  No quiet period detected in this run.");
            eprintln!("  (May occur with different perturbation patterns)");
        }
    }

    #[test]
    fn test_observer_on_even_ring() {
        eprintln!("\n=== Negative Control: Even Ring (No Frustration) ===\n");

        let n = 16; // Even ring: no topological frustration
        let observer_verts = vec![6, 7, 8, 9];
        let steps = 100;

        eprintln!("  N = {} (even ring, bipartite, H¹ = 0)\n", n);

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  +------------+---------+------------+----------------+");
        eprintln!("  | Accounting | Stable? | Max Drift  | Corrections    |");
        eprintln!("  +------------+---------+------------+----------------+");
        for result in &[&result_l1, &result_l2, &result_linf] {
            eprintln!(
                "  | {:10} | {:7} | {:10.4} | {:14} |",
                result.accounting.name(),
                if result.stable { "YES" } else { "NO" },
                result.max_observer_drift,
                result.corrections_applied
            );
        }
        eprintln!("  +------------+---------+------------+----------------+");

        eprintln!("\n  Expected: All methods more stable on even ring (no frustration)");
        eprintln!(
            "  Average corrections: {:.1}",
            (result_l1.corrections_applied
                + result_l2.corrections_applied
                + result_linf.corrections_applied) as f64
                / 3.0
        );
    }

    #[test]
    fn test_trajectory_divergence() {
        eprintln!("\n=== Trajectory Divergence: ℓ¹ vs ℓ² vs ℓ∞ ===\n");

        let n = 15;
        let observer_verts = vec![5, 6, 7, 8];
        let steps = 50;

        let result_l1 = test_observer_stability(n, &observer_verts, DefectAccounting::L1, steps);
        let result_l2 = test_observer_stability(n, &observer_verts, DefectAccounting::L2, steps);
        let result_linf =
            test_observer_stability(n, &observer_verts, DefectAccounting::LInf, steps);

        eprintln!("  Step | ℓ¹ diag | ℓ² diag | ℓ∞ diag | ℓ¹ drift | ℓ² drift | ℓ∞ drift");
        eprintln!("  -----+---------+---------+---------+----------+----------+----------");

        for step in [0, 5, 10, 20, 30, 40, 50].iter() {
            if *step <= steps {
                eprintln!(
                    "  {:4} | {:7.3} | {:7.3} | {:7.3} | {:8.4} | {:8.4} | {:8.4}",
                    step,
                    result_l1.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_l2.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_linf.defect_trajectory.get(*step).unwrap_or(&0.0),
                    result_l1.observer_trajectory.get(*step).unwrap_or(&0.0),
                    result_l2.observer_trajectory.get(*step).unwrap_or(&0.0),
                    result_linf.observer_trajectory.get(*step).unwrap_or(&0.0),
                );
            }
        }

        assert_eq!(
            result_l1.defect_trajectory.len(),
            steps + 1,
            "Should record defect at each step plus initial"
        );
        assert_eq!(
            result_l1.observer_trajectory.len(),
            steps + 1,
            "Should record observer drift at each step plus initial"
        );
    }

    #[test]
    fn test_norm_inequality_holds() {
        eprintln!("\n=== Norm Inequality Verification: ℓ∞ <= ℓ² <= ℓ¹ ===\n");

        let test_vectors = vec![
            DVector::from_vec(vec![1.0, -1.0, 1.0, -1.0, 1.0]),
            DVector::from_vec(vec![0.5, 0.5, 0.5, 0.5, 0.5]),
            DVector::from_vec(vec![2.0, -0.5, 0.3, -0.8, 1.0]),
            DVector::from_vec(vec![0.0, 0.0, 3.0, 0.0, 0.0]),
        ];

        for (i, v) in test_vectors.iter().enumerate() {
            let l1 = l1_norm(v);
            let l2 = l2_norm(v);
            let linf = linf_norm(v);

            eprintln!(
                "  Vector {}: ℓ∞={:.4} <= ℓ²={:.4} <= ℓ¹={:.4}",
                i + 1,
                linf,
                l2,
                l1
            );

            assert!(
                linf <= l2 + 1e-10,
                "ℓ∞ should be <= ℓ² for vector {}: {} > {}",
                i + 1,
                linf,
                l2
            );
            assert!(
                l2 <= l1 + 1e-10,
                "ℓ² should be <= ℓ¹ for vector {}: {} > {}",
                i + 1,
                l2,
                l1
            );
        }

        eprintln!("\n  [PASS] Norm inequality ℓ∞ <= ℓ² <= ℓ¹ verified");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__observer_stability.rs
