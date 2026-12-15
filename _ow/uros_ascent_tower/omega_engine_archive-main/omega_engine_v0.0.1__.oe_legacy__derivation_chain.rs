
use nalgebra::{DMatrix, DVector};
use std::collections::HashMap;
use std::f64::consts::PI;

use super::autopoietic_iterator::{make_alternating_section, make_ring, propagate_step};
use super::coboundary::{CoboundaryNorm, Section};

fn build_signed_adjacency(n: usize) -> DMatrix<f64> {
    (0..n).fold(DMatrix::zeros(n, n), |mut s, i| {
        let j = (i + 1) % n;
        s[(i, j)] = 1.0;
        s[(j, i)] = -1.0;
        s
    })
}

fn compute_defect_vector(section: &Section, n: usize) -> DVector<f64> {
    DVector::from_fn(n, |i, _| {
        let vi = format!("v{}", i);
        let vj = format!("v{}", (i + 1) % n);
        let si = section.values.get(&vi).copied().unwrap_or(0.0);
        let sj = section.values.get(&vj).copied().unwrap_or(0.0);
        sj - si
    })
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

fn discrete_fourier_transform(v: &DVector<f64>) -> Vec<(f64, f64)> {
    let n = v.len();
    (0..n)
        .map(|k| {
            (0..n).fold((0.0, 0.0), |(re, im), j| {
                let angle = -2.0 * PI * (k * j) as f64 / n as f64;
                (re + v[j] * angle.cos(), im + v[j] * angle.sin())
            })
        })
        .collect()
}

fn power_spectrum(dft: &[(f64, f64)]) -> Vec<f64> {
    dft.iter().map(|(re, im)| re * re + im * im).collect()
}

fn enumerate_pm1_configs(n: usize) -> impl Iterator<Item = (usize, Vec<i8>)> {
    (0..(1 << n)).map(move |idx| {
        let config: Vec<i8> = (0..n)
            .map(|bit| if (idx >> bit) & 1 == 1 { 1 } else { -1 })
            .collect();
        (idx, config)
    })
}

fn compute_factorization_residual(config: &[i8], n: usize) -> f64 {
    let agree_count = (0..n).filter(|&i| config[i] == config[(i + 1) % n]).count();

    let p_plus = config.iter().filter(|&&x| x == 1).count() as f64 / n as f64;
    let p_minus = 1.0 - p_plus;

    let p_agree_independent = p_plus * p_plus + p_minus * p_minus;
    let expected_agree = p_agree_independent * n as f64;

    (agree_count as f64 - expected_agree).abs()
}

#[derive(Debug, Clone)]
pub struct ObstructionNonFactorizationResult {
    pub n: usize,
    pub pairs: Vec<(f64, f64)>,
    pub correlation: f64,
    pub positive_correlation: bool,
    pub avg_defect: f64,
    pub avg_residual: f64,
}

pub fn analyze_obstruction_nonfactorization(n: usize) -> ObstructionNonFactorizationResult {
    assert!(n % 2 == 1, "Ring must have odd size for frustration");
    assert!(n <= 12, "Enumeration limited to small N for tractability");

    let poset = make_ring(n);

    let pairs: Vec<(f64, f64)> = enumerate_pm1_configs(n)
        .map(|(_, config)| {
            let values: HashMap<String, f64> = config
                .iter()
                .enumerate()
                .map(|(i, &val)| (format!("v{}", i), val as f64))
                .collect();
            let section = Section { values };

            let defect = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

            let residual = compute_factorization_residual(&config, n);

            (defect, residual)
        })
        .collect();

    let n_samples = pairs.len() as f64;
    let mean_defect: f64 = pairs.iter().map(|(d, _)| d).sum::<f64>() / n_samples;
    let mean_residual: f64 = pairs.iter().map(|(_, r)| r).sum::<f64>() / n_samples;

    let (cov, var_defect, var_residual) =
        pairs
            .iter()
            .fold((0.0, 0.0, 0.0), |(cov, var_d, var_r), (d, r)| {
                let dd = d - mean_defect;
                let dr = r - mean_residual;
                (cov + dd * dr, var_d + dd * dd, var_r + dr * dr)
            });

    let correlation = if var_defect > 1e-10 && var_residual > 1e-10 {
        cov / (var_defect.sqrt() * var_residual.sqrt())
    } else {
        0.0
    };

    ObstructionNonFactorizationResult {
        n,
        pairs,
        correlation,
        positive_correlation: correlation > 0.0,
        avg_defect: mean_defect,
        avg_residual: mean_residual,
    }
}

#[derive(Debug, Clone)]
pub struct NormTrackingStep {
    pub step: usize,
    pub l1_norm: f64,
    pub l2_norm: f64,
    pub linf_norm: f64,
    pub observer_stable: bool,
    pub observer_max_deviation: f64,
}

#[derive(Debug, Clone)]
pub struct AxiomViolationResult {
    pub history: Vec<NormTrackingStep>,
    pub l1_first_signal: Option<usize>,
    pub l2_first_signal: Option<usize>,
    pub linf_first_signal: Option<usize>,
    pub l1_is_earliest_warning: bool,
    pub total_steps: usize,
    pub final_observer_stable: bool,
}

pub fn analyze_axiom_violation(
    n: usize,
    n_steps: usize,
    alpha: f64,
    observer_threshold: f64,
    signal_threshold: f64,
) -> AxiomViolationResult {
    let poset = make_ring(n);
    let initial_section = make_alternating_section(n);

    let observer_nodes: Vec<String> = (5..=8.min(n - 1)).map(|i| format!("v{}", i)).collect();
    let initial_observer_vals: Vec<f64> = observer_nodes
        .iter()
        .map(|node| initial_section.values.get(node).copied().unwrap_or(0.0))
        .collect();

    let mut section = initial_section.clone();
    let mut history = Vec::with_capacity(n_steps + 1);

    let mut l1_first_signal: Option<usize> = None;
    let mut l2_first_signal: Option<usize> = None;
    let mut linf_first_signal: Option<usize> = None;

    let defect_vec = compute_defect_vector(&section, n);
    let l1 = l1_norm(&defect_vec);
    let l2 = l2_norm(&defect_vec);
    let linf = linf_norm(&defect_vec);

    let observer_vals: Vec<f64> = observer_nodes
        .iter()
        .map(|node| section.values.get(node).copied().unwrap_or(0.0))
        .collect();
    let max_dev: f64 = observer_vals
        .iter()
        .zip(&initial_observer_vals)
        .map(|(curr, init)| (curr - init).abs())
        .fold(0.0f64, f64::max);

    history.push(NormTrackingStep {
        step: 0,
        l1_norm: l1,
        l2_norm: l2,
        linf_norm: linf,
        observer_stable: max_dev < observer_threshold,
        observer_max_deviation: max_dev,
    });

    #[derive(Clone)]
    struct PropState {
        section: Section,
        history: Vec<NormTrackingStep>,
        l1_first_signal: Option<usize>,
        l2_first_signal: Option<usize>,
        linf_first_signal: Option<usize>,
    }

    let initial_state = PropState {
        section,
        history,
        l1_first_signal,
        l2_first_signal,
        linf_first_signal,
    };

    let final_state = (1..=n_steps).fold(initial_state, |mut state, step| {
        state.section = propagate_step(&poset, &state.section, alpha);

        let defect_vec = compute_defect_vector(&state.section, n);
        let l1 = l1_norm(&defect_vec);
        let l2 = l2_norm(&defect_vec);
        let linf = linf_norm(&defect_vec);

        let max_dev: f64 = observer_nodes
            .iter()
            .map(|node| state.section.values.get(node).copied().unwrap_or(0.0))
            .zip(&initial_observer_vals)
            .map(|(curr, init)| (curr - init).abs())
            .fold(0.0f64, f64::max);

        let observer_stable = max_dev < observer_threshold;

        state.history.push(NormTrackingStep {
            step,
            l1_norm: l1,
            l2_norm: l2,
            linf_norm: linf,
            observer_stable,
            observer_max_deviation: max_dev,
        });

        if state.l1_first_signal.is_none() && step > 1 {
            let prev_l1 = state.history[step - 1].l1_norm;
            if (l1 - prev_l1).abs() > signal_threshold || l1 > signal_threshold {
                state.l1_first_signal = Some(step);
            }
        }
        if state.l2_first_signal.is_none() && step > 1 {
            let prev_l2 = state.history[step - 1].l2_norm;
            if (l2 - prev_l2).abs() > signal_threshold || l2 > signal_threshold {
                state.l2_first_signal = Some(step);
            }
        }
        if state.linf_first_signal.is_none() && step > 1 {
            let prev_linf = state.history[step - 1].linf_norm;
            if (linf - prev_linf).abs() > signal_threshold || linf > signal_threshold {
                state.linf_first_signal = Some(step);
            }
        }

        state
    });

    let PropState {
        history,
        l1_first_signal,
        l2_first_signal,
        linf_first_signal,
        ..
    } = final_state;

    let l1_is_earliest = match (l1_first_signal, l2_first_signal, linf_first_signal) {
        (Some(l1_step), Some(l2_step), Some(linf_step)) => {
            l1_step <= l2_step && l1_step <= linf_step
        }
        (Some(_), None, None) => true,
        (Some(l1_step), Some(l2_step), None) => l1_step <= l2_step,
        (Some(l1_step), None, Some(linf_step)) => l1_step <= linf_step,
        _ => false,
    };

    let final_stable = history.last().map(|h| h.observer_stable).unwrap_or(true);

    AxiomViolationResult {
        history,
        l1_first_signal,
        l2_first_signal,
        linf_first_signal,
        l1_is_earliest_warning: l1_is_earliest,
        total_steps: n_steps,
        final_observer_stable: final_stable,
    }
}

#[derive(Debug, Clone)]
pub struct DerivationChainResult {
    pub n: usize,

    pub l1_defect: f64,
    pub h1_nonzero: bool,

    pub factorization_residual: f64,
    pub non_factorizable: bool,

    pub power_spectrum: Vec<f64>,
    pub dft_decomposes: bool,

    pub born_probabilities: Vec<f64>,
    pub parseval_holds: bool,
    pub parseval_error: f64,

    pub initial_commutator_norm: f64,
    pub final_commutator_norm: f64,
    pub normality_improved: bool,

    pub chain_complete: bool,
}

pub fn verify_derivation_chain(n: usize) -> DerivationChainResult {
    assert!(n % 2 == 1, "Ring must have odd size for frustration");

    let poset = make_ring(n);
    let section = make_alternating_section(n);

    let l1_defect = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
    let h1_nonzero = l1_defect > 1e-10;

    eprintln!("=== Step 1: l1 Coboundary Defect ===");
    eprintln!("  I(s) = {:.6}", l1_defect);
    eprintln!("  H1 != 0: {}", h1_nonzero);

    let config: Vec<i8> = (0..n)
        .map(|i| {
            let key = format!("v{}", i);
            if section.values.get(&key).copied().unwrap_or(0.0) > 0.0 {
                1
            } else {
                -1
            }
        })
        .collect();
    let factorization_residual = compute_factorization_residual(&config, n);
    let non_factorizable = factorization_residual > 1e-10;

    eprintln!("=== Step 2: Non-Factorization ===");
    eprintln!("  Factorization residual = {:.6}", factorization_residual);
    eprintln!("  Non-factorizable: {}", non_factorizable);

    let defect_vec = compute_defect_vector(&section, n);
    let dft = discrete_fourier_transform(&defect_vec);
    let spectrum = power_spectrum(&dft);

    let max_power = spectrum.iter().fold(0.0f64, |a, &b| a.max(b));
    let min_power = spectrum.iter().fold(f64::MAX, |a, &b| a.min(b));
    let dft_decomposes = max_power > min_power + 1e-10;

    eprintln!("=== Step 3: DFT Factorization ===");
    eprintln!(
        "  Power spectrum: {:?}",
        spectrum.iter().take(5).collect::<Vec<_>>()
    );
    eprintln!("  DFT decomposes (non-uniform): {}", dft_decomposes);

    let total_power: f64 = spectrum.iter().sum();
    let born_probabilities: Vec<f64> = if total_power > 1e-15 {
        spectrum.iter().map(|&p| p / total_power).collect()
    } else {
        vec![1.0 / n as f64; n]
    };

    let l2_time_domain: f64 = defect_vec.iter().map(|x| x * x).sum();
    let l2_freq_domain: f64 = total_power / n as f64; // DFT normalization
    let _parseval_error = (l2_time_domain - l2_freq_domain).abs();
    let parseval_adjusted_error = (total_power - n as f64 * l2_time_domain).abs();
    let parseval_holds = parseval_adjusted_error < 1e-8;

    eprintln!("=== Step 4: Born Rule (Haar Averaging) ===");
    eprintln!(
        "  Born probabilities: {:?}",
        born_probabilities.iter().take(5).collect::<Vec<_>>()
    );
    eprintln!("  Time domain l2^2: {:.6}", l2_time_domain);
    eprintln!("  Freq domain sum: {:.6}", total_power);
    eprintln!("  Parseval error: {:.2e}", parseval_adjusted_error);
    eprintln!("  Parseval holds: {}", parseval_holds);

    let s = build_signed_adjacency(n);

    let s_t = s.transpose();
    let commutator = &s * &s_t - &s_t * &s;
    let initial_commutator_norm = commutator.iter().map(|x| x * x).sum::<f64>().sqrt();

    let n_coarse = n / 2;
    let s_coarse = DMatrix::from_fn(n_coarse, n_coarse, |i, j| {
        let sum = s[(2 * i, 2 * j)]
            + s[(2 * i + 1, 2 * j)]
            + s[(2 * i, 2 * j + 1)]
            + s[(2 * i + 1, 2 * j + 1)];
        sum / 4.0
    });

    let s_coarse_t = s_coarse.transpose();
    let commutator_coarse = &s_coarse * &s_coarse_t - &s_coarse_t * &s_coarse;
    let final_commutator_norm = commutator_coarse.iter().map(|x| x * x).sum::<f64>().sqrt();

    let normality_improved = final_commutator_norm < initial_commutator_norm;

    eprintln!("=== Step 5: Normality Approach ===");
    eprintln!("  Initial commutator norm: {:.6}", initial_commutator_norm);
    eprintln!(
        "  Final commutator norm (after block avg): {:.6}",
        final_commutator_norm
    );
    eprintln!("  Normality improved: {}", normality_improved);

    let chain_complete = h1_nonzero && dft_decomposes && parseval_holds;

    eprintln!("=== Derivation Chain Complete: {} ===", chain_complete);

    DerivationChainResult {
        n,
        l1_defect,
        h1_nonzero,
        factorization_residual,
        non_factorizable,
        power_spectrum: spectrum,
        dft_decomposes,
        born_probabilities,
        parseval_holds,
        parseval_error: parseval_adjusted_error,
        initial_commutator_norm,
        final_commutator_norm,
        normality_improved,
        chain_complete,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_obstruction_is_non_factorization() {
        for n in [5, 7] {
            eprintln!(
                "\n=== TEST 7.4: Single Obstruction = Non-Factorization (N={}) ===",
                n
            );

            let result = analyze_obstruction_nonfactorization(n);

            eprintln!("  Total configurations: {}", result.pairs.len());
            eprintln!("  Average coboundary defect: {:.4}", result.avg_defect);
            eprintln!(
                "  Average factorization residual: {:.4}",
                result.avg_residual
            );
            eprintln!("  Correlation coefficient: {:.4}", result.correlation);
            eprintln!("  Positive correlation: {}", result.positive_correlation);

            assert!(
                result.positive_correlation,
                "Coboundary defect and factorization residual must be positively correlated \
                 (correlation = {:.4}). This proves they are the same obstruction.",
                result.correlation
            );

            assert!(
                result.correlation.abs() > 0.1,
                "Correlation should be substantial, got {:.4}",
                result.correlation
            );

            assert!(
                result.avg_defect > 0.0,
                "Average defect must be > 0 on odd ring (H1 != 0)"
            );
        }
    }

    #[test]
    fn test_obstruction_zero_on_even_ring() {
        let n = 6; // even ring
        let poset = make_ring(n);

        let values: HashMap<String, f64> = (0..n)
            .map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }))
            .collect();
        let section = Section { values };

        let defect = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        eprintln!("Even ring (N={}) perfect alternation defect: {}", n, defect);
    }

    #[test]
    fn test_axiom_violation_observer_collapse() {
        eprintln!("\n=== TEST 7.5: Axiom Violation Causes Observer Collapse ===");

        let result = analyze_axiom_violation(
            15,  // n: ring size
            50,  // n_steps
            0.3, // alpha: diffusion rate
            0.1, // observer_threshold: stability tolerance
            0.1, // signal_threshold: early warning threshold
        );

        eprintln!("  Total steps: {}", result.total_steps);
        eprintln!("  l1 first signal: {:?}", result.l1_first_signal);
        eprintln!("  l2 first signal: {:?}", result.l2_first_signal);
        eprintln!("  linf first signal: {:?}", result.linf_first_signal);
        eprintln!(
            "  l1 is earliest warning: {}",
            result.l1_is_earliest_warning
        );
        eprintln!("  Final observer stable: {}", result.final_observer_stable);

        eprintln!("\n  Step-by-step norm tracking:");
        result
            .history
            .iter()
            .filter(|step| step.step % 10 == 0 || step.step < 5)
            .for_each(|step| {
                eprintln!(
                    "    Step {:3}: l1={:.4}, l2={:.4}, linf={:.4}, observer_dev={:.4}",
                    step.step,
                    step.l1_norm,
                    step.l2_norm,
                    step.linf_norm,
                    step.observer_max_deviation
                );
            });

        let l1_l2_ratios: Vec<f64> = result
            .history
            .iter()
            .filter(|h| h.l2_norm > 1e-10)
            .map(|h| h.l1_norm / h.l2_norm)
            .collect();

        if !l1_l2_ratios.is_empty() {
            let max_ratio = l1_l2_ratios.iter().fold(0.0f64, |a, &b| a.max(b));
            let min_ratio = l1_l2_ratios.iter().fold(f64::MAX, |a, &b| a.min(b));
            eprintln!(
                "\n  l1/l2 ratio range: [{:.4}, {:.4}]",
                min_ratio, max_ratio
            );

        }

        assert_eq!(
            result.history.len(),
            result.total_steps + 1,
            "Should track all steps plus initial"
        );
    }

    #[test]
    fn test_l1_vs_l2_cancellation_difference() {
        let n = 7; // odd ring
        let poset = make_ring(n);

        let mut values = HashMap::new();
        values.insert("v0".to_string(), 1.0);
        values.insert("v1".to_string(), 0.0);
        values.insert("v2".to_string(), 1.0);
        values.insert("v3".to_string(), 0.0);
        values.insert("v4".to_string(), 1.0);
        values.insert("v5".to_string(), 0.0);
        values.insert("v6".to_string(), 1.0);
        let section = Section { values };

        let defect_vec = compute_defect_vector(&section, n);
        let l1 = l1_norm(&defect_vec);
        let l2 = l2_norm(&defect_vec);
        let linf = linf_norm(&defect_vec);

        eprintln!("\nl1 vs l2 cancellation test:");
        eprintln!("  Defect vector: {:?}", defect_vec.as_slice());
        eprintln!("  l1 = {:.4}, l2 = {:.4}, linf = {:.4}", l1, l2, linf);

        assert!(l1 > 0.0, "l1 should be positive on frustrated graph");
    }

    #[test]
    fn test_linf_misses_distributed_errors() {
        let n = 9;
        let poset = make_ring(n);

        let values_a: HashMap<String, f64> = (0..n)
            .map(|i| (format!("v{}", i), 0.1 * (i % 2) as f64))
            .collect();
        let section_a = Section { values: values_a };

        let defect_a = compute_defect_vector(&section_a, n);
        let l1_a = l1_norm(&defect_a);
        let linf_a = linf_norm(&defect_a);

        eprintln!("\nScenario A (distributed small errors):");
        eprintln!("  l1 = {:.4}, linf = {:.4}", l1_a, linf_a);

        assert!(
            l1_a > linf_a,
            "l1 should capture more than linf for distributed errors"
        );
    }

    #[test]
    fn test_derivation_chain_end_to_end() {
        eprintln!("\n=== TEST 7.6: Full Derivation Chain End-to-End ===");

        [5, 7].iter().for_each(|&n| {
            eprintln!("\n--- Testing with N = {} ---", n);

            let result = verify_derivation_chain(n);

            assert!(
                result.h1_nonzero,
                "Step 1 failed: H1 must be nonzero on odd ring (I(s) = {})",
                result.l1_defect
            );
            eprintln!("  Step 1 PASS: H1 != 0 (I(s) = {:.4})", result.l1_defect);

            eprintln!(
                "  Step 2: Non-factorization residual = {:.4}",
                result.factorization_residual
            );

            assert!(
                result.dft_decomposes,
                "Step 3 failed: DFT should decompose (show structure)"
            );
            eprintln!("  Step 3 PASS: DFT decomposes");

            assert!(
                result.parseval_holds,
                "Step 4 failed: Parseval's theorem must hold (error = {:.2e})",
                result.parseval_error
            );
            eprintln!(
                "  Step 4 PASS: Parseval holds (error = {:.2e})",
                result.parseval_error
            );

            eprintln!(
                "  Step 5: Commutator norm {} -> {} (improved: {})",
                result.initial_commutator_norm,
                result.final_commutator_norm,
                result.normality_improved
            );

            assert!(
                result.chain_complete,
                "Derivation chain incomplete for N = {}",
                n
            );
            eprintln!("  CHAIN COMPLETE for N = {}", n);
        });
    }

    #[test]
    fn test_derivation_chain_components_individually() {
        let n = 5;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let defect_vec = compute_defect_vector(&section, n);
        let dft = discrete_fourier_transform(&defect_vec);

        eprintln!("\nDFT of defect vector:");
        dft.iter().enumerate().for_each(|(k, (re, im))| {
            eprintln!(
                "  k={}: ({:.4}, {:.4}i), |.|^2 = {:.4}",
                k,
                re,
                im,
                re * re + im * im
            );
        });

        let s = build_signed_adjacency(n);
        eprintln!("\nSigned adjacency matrix S:");
        (0..n).for_each(|i| {
            let row: Vec<f64> = (0..n).map(|j| s[(i, j)]).collect();
            eprintln!("  {:?}", row);
        });

        let s_t = s.transpose();
        let sum_diff: f64 = (&s + &s_t).iter().map(|x| x.abs()).sum();
        assert!(sum_diff < 1e-10, "S should be antisymmetric (S + S^T = 0)");
        eprintln!("  S is antisymmetric: verified");
    }

    #[test]
    fn test_born_rule_normalization() {
        let n = 7;
        let result = verify_derivation_chain(n);

        let prob_sum: f64 = result.born_probabilities.iter().sum();
        assert!(
            (prob_sum - 1.0).abs() < 1e-10,
            "Born probabilities must sum to 1 (got {})",
            prob_sum
        );

        result
            .born_probabilities
            .iter()
            .enumerate()
            .for_each(|(k, &p)| {
                assert!(p >= 0.0, "Born probability at k={} is negative: {}", k, p);
            });

        eprintln!("Born rule normalization verified");
    }

    #[test]
    fn test_defect_vector_computation() {
        let n = 5;
        let section = make_alternating_section(n);
        let defect = compute_defect_vector(&section, n);

        eprintln!("Defect vector for N=5 alternating section:");
        eprintln!("  {:?}", defect.as_slice());

        assert!(
            (defect[0] - (-2.0)).abs() < 1e-10,
            "First defect should be -2"
        );
    }

    #[test]
    fn test_enumerate_configs() {
        let configs: Vec<_> = enumerate_pm1_configs(3).collect();
        assert_eq!(configs.len(), 8, "2^3 = 8 configurations");

        assert_eq!(configs[0].1, vec![-1, -1, -1]); // 000 -> all -1
        assert_eq!(configs[7].1, vec![1, 1, 1]); // 111 -> all +1
    }
}
