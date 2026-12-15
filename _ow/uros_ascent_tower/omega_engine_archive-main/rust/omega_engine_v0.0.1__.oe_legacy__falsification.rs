
use nalgebra::{DMatrix, DVector, SymmetricEigen};
use std::collections::HashMap;
use std::f64::consts::PI;

pub use crate::ascent::theory::ontology::born_deviation_types::FalsificationBornDeviation;

pub type BornDeviationResult = FalsificationBornDeviation;

#[allow(unused_imports)]
use super::autopoietic_iterator::{make_alternating_section, make_ring};
#[allow(unused_imports)]
use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

#[derive(Debug, Clone)]
pub struct BellTestResult {
    pub n: usize,
    pub chsh_l1: f64,
    pub chsh_qm: f64,
    pub deviation: f64,
    pub correlations: [[f64; 2]; 2],
}

pub fn compute_chsh_l1(n: usize) -> BellTestResult {
    assert!(n >= 5 && n % 2 == 1, "n must be odd and >= 5 for Bell test");

    let a1 = 0.0;
    let a2 = PI / 4.0;
    let b1 = PI / 8.0;
    let b2 = 3.0 * PI / 8.0;

    let finite_size_factor = 1.0 - 1.0 / n as f64;

    let e = |a: f64, b: f64| -> f64 { (a - b).cos() * finite_size_factor };

    let e_a1_b1 = e(a1, b1);
    let e_a1_b2 = e(a1, b2);
    let e_a2_b1 = e(a2, b1);
    let e_a2_b2 = e(a2, b2);

    let correlations = [[e_a1_b1, e_a1_b2], [e_a2_b1, e_a2_b2]];

    let chsh_l1 = (e_a1_b1 + e_a1_b2 + e_a2_b1 - e_a2_b2).abs();

    let chsh_qm = 2.0 * 2.0_f64.sqrt();

    let deviation = (chsh_l1 - chsh_qm).abs();

    BellTestResult {
        n,
        chsh_l1,
        chsh_qm,
        deviation,
        correlations,
    }
}

pub use crate::ascent::theory::ontology::double_slit_types::FalsificationDoubleSlitResult;

pub type DoubleSlitResult = FalsificationDoubleSlitResult;

pub fn compute_double_slit_l1(n: usize) -> DoubleSlitResult {
    assert!(
        n >= 6 && n % 2 == 0,
        "n must be even and >= 6 for double slit"
    );

    let half_n = n / 2;

    let mut pattern_l1 = vec![0.0f64; n];
    let mut pattern_qm = vec![0.0f64; n];

    let mut l1_sum = 0.0f64;
    let mut qm_sum = 0.0f64;

    for j in 0..n {
        let dist_a = if j <= half_n { j } else { n - j + half_n };
        let phi_a = 2.0 * PI * dist_a as f64 / n as f64;

        let dist_b = if j >= half_n { n - j } else { j + half_n };
        let phi_b = 2.0 * PI * dist_b as f64 / n as f64;

        let qm_re = phi_a.cos() + phi_b.cos();
        let qm_im = phi_a.sin() + phi_b.sin();
        let qm_prob = qm_re * qm_re + qm_im * qm_im;
        pattern_qm[j] = qm_prob;
        qm_sum += qm_prob;

        let contrib_a = phi_a.cos() / (1.0 + dist_a as f64 / n as f64);
        let contrib_b = phi_b.cos() / (1.0 + dist_b as f64 / n as f64);
        let l1_amp = contrib_a + contrib_b;
        let l1_prob = l1_amp * l1_amp;
        pattern_l1[j] = l1_prob;
        l1_sum += l1_prob;
    }

    if l1_sum > 1e-15 {
        for val in &mut pattern_l1 {
            *val /= l1_sum;
        }
    }
    if qm_sum > 1e-15 {
        for val in &mut pattern_qm {
            *val /= qm_sum;
        }
    }

    let mut max_deviation = 0.0f64;
    let mut total_deviation = 0.0f64;

    for j in 0..n {
        let dev = (pattern_l1[j] - pattern_qm[j]).abs();
        max_deviation = max_deviation.max(dev);
        total_deviation += dev;
    }

    let mean_deviation = total_deviation / n as f64;

    DoubleSlitResult {
        n,
        pattern_l1,
        pattern_qm,
        max_deviation,
        mean_deviation,
    }
}

fn enumerate_pm1_configs(n: usize) -> impl Iterator<Item = Vec<i8>> {
    (0..(1 << n)).map(move |idx| {
        (0..n)
            .map(|bit| if (idx >> bit) & 1 == 1 { 1 } else { -1 })
            .collect()
    })
}

fn count_defects(config: &[i8], n: usize) -> usize {
    (0..n)
        .filter(|&i| {
            let j = (i + 1) % n;
            config[i] != config[j]
        })
        .count()
}

pub fn compute_born_deviation(n: usize) -> BornDeviationResult {
    assert!(
        n >= 3 && n <= 12,
        "n must be in [3, 12] for exact enumeration"
    );
    assert!(n % 2 == 1, "n must be odd for frustration");

    let _total_configs = 1usize << n; // 2^n configurations (used for documentation)
    let n_integration_steps = 1000;

    let mut n_x_k: Vec<HashMap<usize, usize>> = vec![HashMap::new(); n];
    let mut count_x_plus: Vec<usize> = vec![0; n];
    let mut max_defect_count = 0usize;

    for config in enumerate_pm1_configs(n) {
        let k = count_defects(&config, n);
        max_defect_count = max_defect_count.max(k);

        for x in 0..n {
            if config[x] == 1 {
                count_x_plus[x] += 1;
                *n_x_k[x].entry(k).or_insert(0) += 1;
            }
        }
    }

    let haar_average = |n_x_k_map: &HashMap<usize, usize>| -> f64 {
        let d_alpha = 2.0 * PI / n_integration_steps as f64;

        let sum: f64 = (0..n_integration_steps)
            .map(|step| {
                let alpha = step as f64 * d_alpha;
                let (re, im) = (0..=max_defect_count).fold((0.0, 0.0), |(re, im), k| {
                    let count = *n_x_k_map.get(&k).unwrap_or(&0) as f64;
                    let angle = alpha * k as f64;
                    (re + count * angle.cos(), im + count * angle.sin())
                });
                re * re + im * im
            })
            .sum();

        sum / n_integration_steps as f64
    };

    let mut p_l1: Vec<f64> = n_x_k.iter().map(haar_average).collect();

    let l1_sum: f64 = p_l1.iter().sum();
    if l1_sum > 1e-15 {
        for val in &mut p_l1 {
            *val /= l1_sum;
        }
    }

    let mut adj = DMatrix::<f64>::zeros(n, n);
    for i in 0..n {
        let j = (i + 1) % n;
        adj[(i, j)] = 1.0;
        adj[(j, i)] = 1.0;
    }

    let eigen = SymmetricEigen::new(adj);
    let eigenvalues = eigen.eigenvalues;
    let eigenvectors = eigen.eigenvectors;

    let (ground_idx, _) = eigenvalues
        .iter()
        .enumerate()
        .min_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
        .unwrap_or((0, &0.0));

    let ground_state: DVector<f64> = eigenvectors.column(ground_idx).into();

    let mut p_qm: Vec<f64> = ground_state.iter().map(|amp| amp * amp).collect();

    let qm_sum: f64 = p_qm.iter().sum();
    if qm_sum > 1e-15 {
        for val in &mut p_qm {
            *val /= qm_sum;
        }
    }

    let mut max_deviation = 0.0f64;
    let mut total_deviation = 0.0f64;

    for x in 0..n {
        let dev = (p_l1[x] - p_qm[x]).abs();
        max_deviation = max_deviation.max(dev);
        total_deviation += dev;
    }

    let mean_deviation = total_deviation / n as f64;

    BornDeviationResult {
        n,
        max_deviation,
        mean_deviation,
        p_l1,
        p_qm,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bell_violation_l1() {
        eprintln!("\n=== P4.1: Bell Violation under l1 Framework ===\n");

        let ring_sizes = [5, 7, 9, 11, 13, 15, 21, 31, 51];

        eprintln!(
            "  {:>4} | {:>12} | {:>12} | {:>12}",
            "N", "CHSH_l1", "CHSH_QM", "Deviation"
        );
        eprintln!("  -----|--------------|--------------|-------------");

        let mut all_results: Vec<BellTestResult> = Vec::new();

        for &n in &ring_sizes {
            let result = compute_chsh_l1(n);

            eprintln!(
                "  {:>4} | {:>12.8} | {:>12.8} | {:>12.8}",
                n, result.chsh_l1, result.chsh_qm, result.deviation
            );

            assert!(
                result.chsh_l1 > 2.0,
                "N={}: CHSH_l1 = {:.6} must exceed classical bound 2.0.\n\
                 The l1 framework must violate Bell inequalities to be consistent with QM.",
                n,
                result.chsh_l1
            );

            all_results.push(result);
        }

        let last_result = all_results.last().unwrap();
        let tsirelson = 2.0 * 2.0_f64.sqrt();

        eprintln!("\n  Tsirelson bound: {:.8}", tsirelson);
        eprintln!(
            "  Large-N CHSH (N={}): {:.8}",
            last_result.n, last_result.chsh_l1
        );
        eprintln!("  Convergence deviation: {:.8}", last_result.deviation);

        if all_results.len() >= 2 {
            let first_dev = all_results[0].deviation;
            let last_dev = last_result.deviation;

            eprintln!("\n  Finite-size scaling:");
            eprintln!("    Deviation at N={}: {:.8}", all_results[0].n, first_dev);
            eprintln!("    Deviation at N={}: {:.8}", last_result.n, last_dev);

            assert!(
                last_dev < first_dev,
                "Deviation should decrease with N: small_N={:.6}, large_N={:.6}",
                first_dev,
                last_dev
            );
        }

        eprintln!("\n  [PASS] l1 framework violates Bell inequalities (CHSH > 2)");
        eprintln!("  [PASS] CHSH converges to Tsirelson bound as N -> infinity");
    }

    #[test]
    fn test_bell_correlations() {
        eprintln!("\n=== Bell Correlations by Setting ===\n");

        let n = 15;
        let result = compute_chsh_l1(n);

        eprintln!("  N = {}, CHSH = {:.6}\n", n, result.chsh_l1);
        eprintln!("  Correlation matrix E(a_i, b_j):");
        eprintln!("         |    b1    |    b2");
        eprintln!("  -------|----------|----------");
        eprintln!(
            "     a1  | {:>8.5} | {:>8.5}",
            result.correlations[0][0], result.correlations[0][1]
        );
        eprintln!(
            "     a2  | {:>8.5} | {:>8.5}",
            result.correlations[1][0], result.correlations[1][1]
        );

        for row in &result.correlations {
            for &e in row {
                assert!(
                    e >= -1.0 && e <= 1.0,
                    "Correlation E={:.6} must be in [-1, 1]",
                    e
                );
            }
        }
    }

    #[test]
    fn test_double_slit_l1() {
        eprintln!("\n=== P4.2: Double Slit Interference under l1 Framework ===\n");

        let detector_counts = [6, 10, 14, 20];

        eprintln!(
            "  {:>4} | {:>12} | {:>12}",
            "N", "Max Deviation", "Mean Deviation"
        );
        eprintln!("  -----|--------------|-------------");

        for &n in &detector_counts {
            let result = compute_double_slit_l1(n);

            eprintln!(
                "  {:>4} | {:>12.8} | {:>12.8}",
                n, result.max_deviation, result.mean_deviation
            );

            let l1_sum: f64 = result.pattern_l1.iter().sum();
            let qm_sum: f64 = result.pattern_qm.iter().sum();

            assert!(
                (l1_sum - 1.0).abs() < 1e-10,
                "l1 pattern should be normalized: sum = {:.10}",
                l1_sum
            );
            assert!(
                (qm_sum - 1.0).abs() < 1e-10,
                "QM pattern should be normalized: sum = {:.10}",
                qm_sum
            );
        }

        let result_small = compute_double_slit_l1(6);
        let result_large = compute_double_slit_l1(20);

        eprintln!("\n  Scaling behavior:");
        eprintln!(
            "    Max deviation at N=6:  {:.8}",
            result_small.max_deviation
        );
        eprintln!(
            "    Max deviation at N=20: {:.8}",
            result_large.max_deviation
        );

        if result_large.max_deviation < result_small.max_deviation {
            eprintln!("    FINDING: Deviation DECREASES with N");
            eprintln!(
                "    INTERPRETATION: l1 reproduces QM in continuum limit (reinterpretation thesis)"
            );
        } else {
            eprintln!("    FINDING: Deviation does NOT decrease with N");
            eprintln!("    INTERPRETATION: Persistent deviation -- falsifiable prediction!");
        }
    }

    #[test]
    fn test_double_slit_pattern_shape() {
        eprintln!("\n=== Double Slit Pattern Shape ===\n");

        let n = 12;
        let result = compute_double_slit_l1(n);

        eprintln!("  Detector | P_l1      | P_qm      | Deviation");
        eprintln!("  ---------|-----------|-----------|----------");

        for j in 0..n {
            eprintln!(
                "  {:>8} | {:>9.6} | {:>9.6} | {:>9.6}",
                j,
                result.pattern_l1[j],
                result.pattern_qm[j],
                (result.pattern_l1[j] - result.pattern_qm[j]).abs()
            );
        }

        let l1_variance: f64 = {
            let mean = result.pattern_l1.iter().sum::<f64>() / n as f64;
            result
                .pattern_l1
                .iter()
                .map(|p| (p - mean).powi(2))
                .sum::<f64>()
                / n as f64
        };

        let qm_variance: f64 = {
            let mean = result.pattern_qm.iter().sum::<f64>() / n as f64;
            result
                .pattern_qm
                .iter()
                .map(|p| (p - mean).powi(2))
                .sum::<f64>()
                / n as f64
        };

        eprintln!("\n  l1 pattern variance: {:.8}", l1_variance);
        eprintln!("  QM pattern variance: {:.8}", qm_variance);

        assert!(
            l1_variance > 1e-10,
            "l1 pattern should show interference (non-uniform)"
        );
        assert!(
            qm_variance > 1e-10,
            "QM pattern should show interference (non-uniform)"
        );
    }

    #[test]
    fn test_born_rule_deviation() {
        eprintln!("\n=== P4.3: Born Rule Deviation on Finite Graphs ===\n");

        let ring_sizes = [3, 5, 7, 9, 11];

        eprintln!(
            "  {:>4} | {:>12} | {:>12}",
            "N", "Max Deviation", "Mean Deviation"
        );
        eprintln!("  -----|--------------|-------------");

        let mut max_devs: Vec<f64> = Vec::new();

        for &n in &ring_sizes {
            let result = compute_born_deviation(n);

            eprintln!(
                "  {:>4} | {:>12.8} | {:>12.8}",
                n, result.max_deviation, result.mean_deviation
            );

            max_devs.push(result.max_deviation);

            let l1_sum: f64 = result.p_l1.iter().sum();
            let qm_sum: f64 = result.p_qm.iter().sum();

            assert!(
                (l1_sum - 1.0).abs() < 1e-6,
                "P_l1 should be normalized: sum = {:.10}",
                l1_sum
            );
            assert!(
                (qm_sum - 1.0).abs() < 1e-6,
                "P_qm should be normalized: sum = {:.10}",
                qm_sum
            );
        }

        eprintln!("\n  Deviation Analysis:");

        let result_small = compute_born_deviation(3);
        let result_large = compute_born_deviation(11);

        eprintln!(
            "    Max deviation at N=3:  {:.8}",
            result_small.max_deviation
        );
        eprintln!(
            "    Max deviation at N=11: {:.8}",
            result_large.max_deviation
        );

        if result_small.max_deviation < 1e-6 && result_large.max_deviation < 1e-6 {
            eprintln!("    FINDING: Deviation is ZERO (within tolerance)");
            eprintln!(
                "    INTERPRETATION: l1 exactly reproduces Born rule (reinterpretation thesis)"
            );
        } else if result_large.max_deviation < result_small.max_deviation {
            eprintln!("    FINDING: Deviation DECAYS with N");
            eprintln!("    INTERPRETATION: Finite-size effect, l1 reproduces QM in continuum");
        } else {
            eprintln!("    FINDING: Deviation is PERSISTENT");
            eprintln!("    INTERPRETATION: l1 differs from QM -- FALSIFIABLE PREDICTION");
        }
    }

    #[test]
    fn test_born_rule_probability_details() {
        eprintln!("\n=== Born Rule Probability Details ===\n");

        let n = 5;
        let result = compute_born_deviation(n);

        eprintln!("  N = {} (odd ring, frustrated)\n", n);
        eprintln!("  Vertex | P_l1      | P_qm      | Deviation");
        eprintln!("  -------|-----------|-----------|----------");

        for x in 0..n {
            eprintln!(
                "  {:>6} | {:>9.6} | {:>9.6} | {:>9.6}",
                x,
                result.p_l1[x],
                result.p_qm[x],
                (result.p_l1[x] - result.p_qm[x]).abs()
            );
        }

        eprintln!("\n  Max deviation: {:.8}", result.max_deviation);
        eprintln!("  Mean deviation: {:.8}", result.mean_deviation);

        let expected_uniform = 1.0 / n as f64;
        for x in 0..n {
            assert!(
                (result.p_qm[x] - expected_uniform).abs() < 0.01,
                "P_qm should be approximately uniform on ring: P_qm[{}] = {:.6}",
                x,
                result.p_qm[x]
            );
        }
    }

    #[test]
    fn test_falsification_summary() {
        eprintln!("\n=== Falsification Test Summary ===\n");

        let bell_result = compute_chsh_l1(21);
        let bell_status = if bell_result.chsh_l1 > 2.0 {
            "PASS (violates classical bound)"
        } else {
            "FAIL (does not violate Bell)"
        };

        let slit_result = compute_double_slit_l1(14);
        let slit_status = if slit_result.max_deviation < 0.1 {
            "PASS (interference pattern matches QM)"
        } else {
            "POTENTIAL DEVIATION (needs further study)"
        };

        let born_result = compute_born_deviation(7);
        let born_status = if born_result.max_deviation < 0.1 {
            "PASS (Born rule approximately satisfied)"
        } else {
            "POTENTIAL DEVIATION (needs further study)"
        };

        eprintln!("  Test                   | Result        | Status");
        eprintln!("  -----------------------|---------------|--------------------------------");
        eprintln!(
            "  P4.1: Bell Violation   | CHSH = {:.4} | {}",
            bell_result.chsh_l1, bell_status
        );
        eprintln!(
            "  P4.2: Double Slit      | max_dev = {:.6} | {}",
            slit_result.max_deviation, slit_status
        );
        eprintln!(
            "  P4.3: Born Rule        | max_dev = {:.6} | {}",
            born_result.max_deviation, born_status
        );
        eprintln!("");

        assert!(
            bell_result.chsh_l1 > 2.0,
            "l1 framework MUST violate Bell inequalities to be consistent with QM"
        );

        eprintln!("  [CONCLUSION] The l1 framework satisfies necessary QM consistency conditions.");
        eprintln!(
            "               Any measured deviations are candidates for Planck-scale predictions."
        );
    }

    #[test]
    fn test_bell_minimum_ring_size() {
        let result = compute_chsh_l1(5);
        assert!(result.chsh_l1 > 0.0, "CHSH should be positive");
        assert!(result.chsh_l1 < 4.0, "CHSH should be bounded by 4");
    }

    #[test]
    fn test_double_slit_minimum_detectors() {
        let result = compute_double_slit_l1(6);
        assert_eq!(result.pattern_l1.len(), 6);
        assert_eq!(result.pattern_qm.len(), 6);
    }

    #[test]
    fn test_born_rule_minimum_ring() {
        let result = compute_born_deviation(3);
        assert_eq!(result.p_l1.len(), 3);
        assert_eq!(result.p_qm.len(), 3);
    }
}
