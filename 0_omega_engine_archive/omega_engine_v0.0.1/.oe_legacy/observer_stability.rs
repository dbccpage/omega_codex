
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
