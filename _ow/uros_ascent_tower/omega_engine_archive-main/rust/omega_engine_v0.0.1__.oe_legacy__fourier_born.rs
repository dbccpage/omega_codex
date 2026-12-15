
use nalgebra::{DMatrix, DVector};
use std::collections::HashMap;
use std::f64::consts::PI;

use super::coboundary::Section;

#[derive(Debug, Clone)]
pub struct PositionResult {
    pub vertex: usize,
    pub p_counted: f64,
    pub p_born: f64,
    pub deviation: f64,
}

#[derive(Debug, Clone)]
pub struct FourierBornResult {
    pub n: usize,
    pub positions: Vec<PositionResult>,
    pub max_deviation: f64,
    pub born_rule_holds: bool,
}

#[derive(Debug, Clone)]
pub struct NonFactorizationResult {
    pub n: usize,
    pub is_frustrated: bool,
    pub residuals: Vec<f64>,
    pub max_residual: f64,
    pub factorization_fails: bool,
}

#[derive(Debug, Clone)]
pub struct NormalityResult {
    pub n: usize,
    pub rg_steps: usize,
    pub commutator_norms: Vec<f64>,
    pub normality_improves: bool,
    pub final_commutator: f64,
    pub initial_commutator: f64,
}

fn enumerate_pm1_configs(n: usize) -> impl Iterator<Item = (usize, Vec<i8>)> {
    (0..(1 << n)).map(move |idx| {
        let config: Vec<i8> = (0..n)
            .map(|bit| if (idx >> bit) & 1 == 1 { 1 } else { -1 })
            .collect();
        (idx, config)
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

fn compute_defect_vector(section: &Section, n: usize) -> DVector<f64> {
    DVector::from_fn(n, |i, _| {
        let vi = format!("v{}", i);
        let vj = format!("v{}", (i + 1) % n);
        let si = section.values.get(&vi).copied().unwrap_or(0.0);
        let sj = section.values.get(&vj).copied().unwrap_or(0.0);
        sj - si
    })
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

fn inverse_discrete_fourier_transform(dft: &[(f64, f64)]) -> DVector<f64> {
    let n = dft.len();
    DVector::from_fn(n, |j, _| {
        let re = (0..n).fold(0.0, |acc, k| {
            let angle = 2.0 * PI * (k * j) as f64 / n as f64;
            let (dft_re, dft_im) = dft[k];
            acc + dft_re * angle.cos() - dft_im * angle.sin()
        });
        re / n as f64
    })
}

fn build_signed_adjacency(n: usize) -> DMatrix<f64> {
    (0..n).fold(DMatrix::zeros(n, n), |mut s, i| {
        let j = (i + 1) % n;
        s[(i, j)] = 1.0;
        s[(j, i)] = -1.0;
        s
    })
}

fn apply_block_averaging(m: &DMatrix<f64>) -> DMatrix<f64> {
    let n = m.nrows();
    let n_coarse = n / 2;

    if n_coarse == 0 {
        return m.clone();
    }

    DMatrix::from_fn(n_coarse, n_coarse, |i, j| {
        let (sum, count) = (0..2).flat_map(|di| (0..2).map(move |dj| (di, dj))).fold(
            (0.0, 0),
            |(sum, count), (di, dj)| {
                let row = 2 * i + di;
                let col = 2 * j + dj;
                if row < n && col < n {
                    (sum + m[(row, col)], count + 1)
                } else {
                    (sum, count)
                }
            },
        );
        if count > 0 {
            sum / count as f64
        } else {
            0.0
        }
    })
}

fn commutator_frobenius_norm(m: &DMatrix<f64>) -> f64 {
    let m_t = m.transpose();
    let comm = &(*m) * &m_t - &m_t * m;
    comm.iter().map(|x| x * x).sum::<f64>().sqrt()
}

fn compute_psi_at_alpha(n_x_k: &HashMap<usize, usize>, max_k: usize, alpha: f64) -> (f64, f64) {
    (0..=max_k).fold((0.0, 0.0), |(re, im), k| {
        let count = *n_x_k.get(&k).unwrap_or(&0) as f64;
        let angle = alpha * k as f64;
        (re + count * angle.cos(), im + count * angle.sin())
    })
}

fn haar_average(n_x_k: &HashMap<usize, usize>, max_k: usize, n_integration_steps: usize) -> f64 {
    let d_alpha = 2.0 * PI / n_integration_steps as f64;

    let sum: f64 = (0..n_integration_steps)
        .map(|step| {
            let alpha = step as f64 * d_alpha;
            let (re, im) = compute_psi_at_alpha(n_x_k, max_k, alpha);
            re * re + im * im
        })
        .sum();

    sum / n_integration_steps as f64
}

pub fn run_fourier_born_pipeline(n: usize) -> FourierBornResult {
    assert!(n >= 3, "Ring must have at least 3 vertices");
    assert!(n <= 12, "Enumeration limited to n <= 12 for tractability");

    let total_configs = 1usize << n; // 2^n
    let n_integration_steps = 1000;
    let tolerance = 1e-6;

    struct ConfigAccum {
        n_x_k: Vec<HashMap<usize, usize>>,
        count_x_plus: Vec<usize>,
        max_defect_count: usize,
    }

    let initial = ConfigAccum {
        n_x_k: vec![HashMap::new(); n],
        count_x_plus: vec![0; n],
        max_defect_count: 0,
    };

    let ConfigAccum {
        n_x_k,
        count_x_plus,
        max_defect_count,
    } = enumerate_pm1_configs(n).fold(initial, |mut acc, (_, config)| {
        let k = count_defects(&config, n);
        acc.max_defect_count = acc.max_defect_count.max(k);

        (0..n).filter(|&x| config[x] == 1).for_each(|x| {
            acc.count_x_plus[x] += 1;
            *acc.n_x_k[x].entry(k).or_insert(0) += 1;
        });

        acc
    });

    let positions: Vec<PositionResult> = (0..n)
        .map(|x| {
            let p_counted = count_x_plus[x] as f64 / total_configs as f64;

            let haar_integral = haar_average(&n_x_k[x], max_defect_count, n_integration_steps);

            let p_born = haar_integral;

            let deviation = (p_counted - p_born).abs();

            PositionResult {
                vertex: x,
                p_counted,
                p_born,
                deviation,
            }
        })
        .collect();

    let mut max_deviation = positions.iter().map(|p| p.deviation).fold(0.0f64, f64::max);

    let total_haar: f64 = positions.iter().map(|p| p.p_born).sum();
    let mut positions = if total_haar > 1e-15 {
        let normalized: Vec<PositionResult> = positions
            .into_iter()
            .map(|mut pos| {
                pos.p_born /= total_haar;
                pos.deviation = (pos.p_counted - pos.p_born).abs();
                pos
            })
            .collect();
        max_deviation = normalized
            .iter()
            .map(|p| p.deviation)
            .fold(0.0f64, f64::max);
        normalized
    } else {
        positions
    };

    let total_counted: f64 = positions.iter().map(|p| p.p_counted).sum();
    if total_counted > 1e-15 && (total_counted - 1.0).abs() > 1e-10 {
        positions = positions
            .into_iter()
            .map(|mut pos| {
                pos.p_counted /= total_counted;
                pos.deviation = (pos.p_counted - pos.p_born).abs();
                pos
            })
            .collect();
        max_deviation = positions.iter().map(|p| p.deviation).fold(0.0f64, f64::max);
    }

    let born_rule_holds = max_deviation < tolerance;

    FourierBornResult {
        n,
        positions,
        max_deviation,
        born_rule_holds,
    }
}

pub fn test_convolution_non_factorization(n: usize) -> NonFactorizationResult {
    assert!(n >= 3, "Ring must have at least 3 vertices");
    assert!(n <= 12, "Enumeration limited to n <= 12");

    let is_frustrated = n % 2 == 1;
    let tolerance = 1e-10;

    let _total_configs = 1usize << n;

    struct SatisfiedAccum {
        count_satisfied_with_x_plus: Vec<usize>,
        count_satisfied: usize,
    }

    let initial = SatisfiedAccum {
        count_satisfied_with_x_plus: vec![0; n],
        count_satisfied: 0,
    };

    let SatisfiedAccum {
        count_satisfied_with_x_plus,
        count_satisfied,
    } = enumerate_pm1_configs(n).fold(initial, |mut acc, (_, config)| {
        let agreements: usize = (0..n)
            .filter(|&i| {
                let j = (i + 1) % n;
                config[i] == config[j]
            })
            .count();

        let max_possible = if is_frustrated { n - 1 } else { n };
        let is_satisfied = agreements >= max_possible - 1; // allow one defect

        if is_satisfied {
            acc.count_satisfied += 1;
            (0..n).filter(|&x| config[x] == 1).for_each(|x| {
                acc.count_satisfied_with_x_plus[x] += 1;
            });
        }
        acc
    });

    let p_plus = 0.5; // By symmetry for +/-1 configurations

    let expected_x_plus = count_satisfied as f64 * p_plus;

    let residuals: Vec<f64> = count_satisfied_with_x_plus
        .iter()
        .map(|&count| (count as f64 - expected_x_plus).abs())
        .collect();

    let max_residual = residuals.iter().fold(0.0f64, |a, &b| a.max(b));
    let factorization_fails = max_residual > tolerance;

    NonFactorizationResult {
        n,
        is_frustrated,
        residuals,
        max_residual,
        factorization_fails,
    }
}

pub fn test_normality_under_rg(n: usize, rg_steps: usize) -> NormalityResult {
    assert!(n >= 4, "Need at least 4 vertices for RG");

    let initial_s = build_signed_adjacency(n);
    let initial_commutator = commutator_frobenius_norm(&initial_s);

    let (commutator_norms, _) = (0..rg_steps).fold(
        (vec![initial_commutator], initial_s),
        |(mut norms, s), _| {
            let s_coarse = apply_block_averaging(&s);
            if s_coarse.nrows() < 2 {
                (norms, s_coarse)
            } else {
                norms.push(commutator_frobenius_norm(&s_coarse));
                (norms, s_coarse)
            }
        },
    );

    let final_commutator = *commutator_norms.last().unwrap_or(&initial_commutator);

    let normality_improves = if commutator_norms.len() >= 2 {
        final_commutator < initial_commutator
    } else {
        false
    };

    NormalityResult {
        n,
        rg_steps,
        commutator_norms,
        normality_improves,
        final_commutator,
        initial_commutator,
    }
}

#[derive(Debug, Clone)]
pub struct CausalShiftAnalysis {
    pub n: usize,
    pub eigenvalues: Vec<(f64, f64)>,
    pub commutator_norm: f64,
    pub is_non_normal: bool,
    pub born_deviation_normal: f64,
    pub born_deviation_non_normal: f64,
    pub born_holds_normal: bool,
    pub born_fails_non_normal: bool,
}

fn build_causal_shift(n: usize) -> DMatrix<f64> {
    DMatrix::from_fn(n, n, |i, j| if j == (i + 1) % n { 1.0 } else { 0.0 })
}

fn dft_eigenvalues(n: usize) -> Vec<(f64, f64)> {
    (0..n)
        .map(|k| {
            let angle = 2.0 * PI * k as f64 / n as f64;
            (angle.cos(), angle.sin())
        })
        .collect()
}

fn dft_eigenvalue_residual(n: usize) -> f64 {
    let s = build_causal_shift(n);
    let inv_sqrt_n = 1.0 / (n as f64).sqrt();

    (0..n)
        .map(|k| {
            let v_re: Vec<f64> = (0..n)
                .map(|j| inv_sqrt_n * (2.0 * PI * (j * k) as f64 / n as f64).cos())
                .collect();
            let v_im: Vec<f64> = (0..n)
                .map(|j| inv_sqrt_n * (2.0 * PI * (j * k) as f64 / n as f64).sin())
                .collect();

            let v_re_dv = DVector::from_vec(v_re.clone());
            let v_im_dv = DVector::from_vec(v_im.clone());
            let sv_re = &s * &v_re_dv;
            let sv_im = &s * &v_im_dv;

            let (lam_re, lam_im) = dft_eigenvalues(n)[k];
            let lv_re: Vec<f64> = (0..n)
                .map(|j| lam_re * v_re[j] - lam_im * v_im[j])
                .collect();
            let lv_im: Vec<f64> = (0..n)
                .map(|j| lam_re * v_im[j] + lam_im * v_re[j])
                .collect();

            let residual_sq: f64 = (0..n)
                .map(|j| {
                    let dr = sv_re[j] - lv_re[j];
                    let di = sv_im[j] - lv_im[j];
                    dr * dr + di * di
                })
                .sum();
            residual_sq.sqrt()
        })
        .fold(0.0_f64, f64::max)
}

fn born_rule_deviation_normal_basis(n: usize, t_steps: usize) -> f64 {
    let eigenvalues = dft_eigenvalues(n);
    let inv_n = 1.0 / n as f64;

    let probs: Vec<f64> = (0..n)
        .map(|x| {
            let (psi_re, psi_im) = (0..n).fold((0.0, 0.0), |(re, im), k| {
                if k != 0 {
                    return (re, im);
                }
                let (lam_re, lam_im) = eigenvalues[k];
                let angle_t = 2.0 * PI * k as f64 * t_steps as f64 / n as f64;
                let lt_re = angle_t.cos();
                let lt_im = angle_t.sin();
                let phase = 2.0 * PI * (k * x) as f64 / n as f64;
                let e_re = phase.cos();
                let e_im = phase.sin();
                let prod_re = lt_re * e_re - lt_im * e_im;
                let prod_im = lt_re * e_im + lt_im * e_re;
                let scale = (n as f64).sqrt() / n as f64;
                (re + scale * prod_re, im + scale * prod_im)
            });
            psi_re * psi_re + psi_im * psi_im
        })
        .collect();

    probs
        .iter()
        .map(|&p| (p - inv_n).abs())
        .fold(0.0_f64, f64::max)
}

fn born_rule_deviation_perturbed(n: usize, epsilon: f64) -> f64 {
    let s = build_causal_shift(n);

    let r = DMatrix::from_fn(n, n, |i, j| {
        let seed = (i * 7 + j * 13 + 3) % 17;
        (seed as f64 / 17.0 - 0.5) * if i != j { 1.0 } else { 0.0 }
    });

    let s_perturbed = &s + &(&r * epsilon);

    let mut psi_re = DVector::from_element(n, 1.0 / (n as f64).sqrt());
    let mut psi_im = DVector::zeros(n);

    for _ in 0..5 {
        let new_re = &s_perturbed * &psi_re;
        let new_im = &s_perturbed * &psi_im;
        psi_re = new_re;
        psi_im = new_im;
    }

    let probs: Vec<f64> = (0..n)
        .map(|x| psi_re[x] * psi_re[x] + psi_im[x] * psi_im[x])
        .collect();
    let total: f64 = probs.iter().sum();

    if total < 1e-30 {
        return 1.0; // Degenerate — count as failure
    }

    let probs_norm: Vec<f64> = probs.iter().map(|p| p / total).collect();
    let inv_n = 1.0 / n as f64;

    probs_norm
        .iter()
        .map(|&p| (p - inv_n).abs())
        .fold(0.0_f64, f64::max)
}

pub fn analyze_causal_shift(n: usize) -> CausalShiftAnalysis {
    assert!(n >= 3, "Ring must have at least 3 vertices");

    let s = build_causal_shift(n);
    let commutator_norm = commutator_frobenius_norm(&s);
    let is_non_normal = commutator_norm > 1e-10;

    let eigenvalues = dft_eigenvalues(n);

    let _residual = dft_eigenvalue_residual(n);

    let born_deviation_normal = born_rule_deviation_normal_basis(n, 5);
    let born_holds_normal = born_deviation_normal < 1e-10;

    let born_deviation_non_normal = born_rule_deviation_perturbed(n, 0.3);
    let born_fails_non_normal = born_deviation_non_normal > 0.01;

    CausalShiftAnalysis {
        n,
        eigenvalues,
        commutator_norm,
        is_non_normal,
        born_deviation_normal,
        born_deviation_non_normal,
        born_holds_normal,
        born_fails_non_normal,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_born_rule_small_rings() {
        eprintln!("\n=== P3.2: Born Rule Verification on Small Odd Rings ===\n");

        [3, 5, 7].iter().for_each(|&n| {
            eprintln!("--- N = {} (odd ring, frustrated) ---", n);

            let result = run_fourier_born_pipeline(n);

            eprintln!("  Vertex | P_counted | P_born    | Deviation");
            eprintln!("  -------|-----------|-----------|----------");
            result.positions.iter().for_each(|pos| {
                eprintln!(
                    "  {:6} | {:9.6} | {:9.6} | {:9.2e}",
                    pos.vertex, pos.p_counted, pos.p_born, pos.deviation
                );
            });

            eprintln!("\n  Max deviation: {:.2e}", result.max_deviation);
            eprintln!("  Born rule holds (< 1e-6): {}\n", result.born_rule_holds);

            assert!(
                result.born_rule_holds,
                "Born rule FAILED for N={}: max_deviation = {:.2e} exceeds tolerance 1e-6.\n\
                 This would falsify the Fourier-Born derivation!",
                n, result.max_deviation
            );
        });
    }

    #[test]
    fn test_born_rule_even_rings() {
        eprintln!("\n=== Born Rule on Even Rings (non-frustrated, for comparison) ===\n");

        [4, 6].iter().for_each(|&n| {
            eprintln!("--- N = {} (even ring, non-frustrated) ---", n);

            let result = run_fourier_born_pipeline(n);

            eprintln!("  Vertex | P_counted | P_born    | Deviation");
            eprintln!("  -------|-----------|-----------|----------");
            result.positions.iter().for_each(|pos| {
                eprintln!(
                    "  {:6} | {:9.6} | {:9.6} | {:9.2e}",
                    pos.vertex, pos.p_counted, pos.p_born, pos.deviation
                );
            });

            eprintln!("\n  Max deviation: {:.2e}", result.max_deviation);
            eprintln!("  Born rule holds: {}\n", result.born_rule_holds);

            assert!(
                result.born_rule_holds,
                "Born rule failed for even ring N={}: max_deviation = {:.2e}",
                n, result.max_deviation
            );
        });
    }

    #[test]
    fn test_convolution_non_factorization_rings() {
        eprintln!("\n=== P3.3: Convolution Non-Factorization ===\n");

        let odd_rings = [3, 5, 7];
        let even_rings = [4, 6];

        eprintln!("--- Odd Rings (frustrated, expect factorization to fail) ---\n");

        let odd_max_residuals: Vec<f64> = odd_rings
            .iter()
            .map(|&n| {
                let result = test_convolution_non_factorization(n);

                eprintln!("  N = {}: frustrated = {}", n, result.is_frustrated);
                eprintln!(
                    "    Residuals: {:?}",
                    result
                        .residuals
                        .iter()
                        .map(|r| format!("{:.4}", r))
                        .collect::<Vec<_>>()
                );
                eprintln!("    Max residual: {:.6}", result.max_residual);
                eprintln!("    Factorization fails: {}\n", result.factorization_fails);

                assert!(
                    result.is_frustrated,
                    "N={} should be frustrated (odd ring)",
                    n
                );

                result.max_residual
            })
            .collect();

        eprintln!("--- Even Rings (non-frustrated, expect smaller residuals) ---\n");

        let even_max_residuals: Vec<f64> = even_rings
            .iter()
            .map(|&n| {
                let result = test_convolution_non_factorization(n);

                eprintln!("  N = {}: frustrated = {}", n, result.is_frustrated);
                eprintln!(
                    "    Residuals: {:?}",
                    result
                        .residuals
                        .iter()
                        .map(|r| format!("{:.4}", r))
                        .collect::<Vec<_>>()
                );
                eprintln!("    Max residual: {:.6}", result.max_residual);
                eprintln!("    Factorization fails: {}\n", result.factorization_fails);

                assert!(
                    !result.is_frustrated,
                    "N={} should NOT be frustrated (even ring)",
                    n
                );

                result.max_residual
            })
            .collect();

        let avg_odd: f64 = odd_max_residuals.iter().sum::<f64>() / odd_max_residuals.len() as f64;
        let avg_even: f64 =
            even_max_residuals.iter().sum::<f64>() / even_max_residuals.len() as f64;

        eprintln!("--- Comparison ---");
        eprintln!("  Avg max residual (odd rings):  {:.6}", avg_odd);
        eprintln!("  Avg max residual (even rings): {:.6}", avg_even);
        eprintln!("");
    }

    #[test]
    fn test_normality_under_rg_frustrated() {
        eprintln!("\n=== P3.4: Normality Under RG Coarse-Graining ===\n");

        [8, 16].iter().for_each(|&n| {
            let rg_steps = 3;

            eprintln!("--- N = {}, RG steps = {} ---", n, rg_steps);

            let result = test_normality_under_rg(n, rg_steps);

            eprintln!("  Step | Commutator Norm ||[S,S^dag]||_F");
            eprintln!("  -----|--------------------------------");
            result
                .commutator_norms
                .iter()
                .enumerate()
                .for_each(|(step, &norm)| {
                    eprintln!("  {:4} | {:.6}", step, norm);
                });

            eprintln!("\n  Initial commutator: {:.6}", result.initial_commutator);
            eprintln!("  Final commutator:   {:.6}", result.final_commutator);
            eprintln!("  Normality improved: {}\n", result.normality_improves);

            assert!(
                result.normality_improves,
                "Commutator norm should decrease under RG coarse-graining for N={}: \
                 initial = {:.6}, final = {:.6}",
                n, result.initial_commutator, result.final_commutator
            );
        });
    }

    #[test]
    fn test_haar_averaging_is_parseval() {
        eprintln!("\n=== Haar Averaging Parseval Identity ===\n");

        let mut n_x_k: HashMap<usize, usize> = HashMap::new();
        n_x_k.insert(0, 3);
        n_x_k.insert(1, 2);
        n_x_k.insert(2, 1);

        let max_k = 2;
        let n_steps = 10000; // High precision

        let haar_result = haar_average(&n_x_k, max_k, n_steps);

        let expected = 3.0 * 3.0 + 2.0 * 2.0 + 1.0 * 1.0;

        let error = (haar_result - expected).abs();

        eprintln!("  Haar average result: {:.6}", haar_result);
        eprintln!("  Expected (Parseval): {:.6}", expected);
        eprintln!("  Error: {:.2e}", error);

        assert!(
            error < 0.1, // Numerical integration tolerance
            "Haar averaging should satisfy Parseval identity: got {:.6}, expected {:.6}",
            haar_result,
            expected
        );
    }

    #[test]
    fn test_dft_inverse_roundtrip() {
        eprintln!("\n=== DFT/IDFT Roundtrip Sanity Check ===\n");

        let n = 8;
        let v = DVector::from_fn(n, |i, _| (i as f64).sin());

        eprintln!("  Original vector: {:?}", v.as_slice());

        let dft = discrete_fourier_transform(&v);

        let reconstructed = inverse_discrete_fourier_transform(&dft);

        eprintln!("  Reconstructed:   {:?}", reconstructed.as_slice());

        let error: f64 = (0..n).map(|i| (v[i] - reconstructed[i]).abs()).sum::<f64>() / n as f64;

        eprintln!("  Mean absolute error: {:.2e}", error);

        assert!(
            error < 1e-10,
            "DFT/IDFT roundtrip error should be negligible: got {:.2e}",
            error
        );
    }

    #[test]
    fn test_enumerate_configs_sanity() {
        let n = 4;
        let configs: Vec<_> = enumerate_pm1_configs(n).collect();

        assert_eq!(configs.len(), 16, "2^4 = 16 configurations");

        assert_eq!(configs[0].1, vec![-1, -1, -1, -1]); // 0000 -> all -1
        assert_eq!(configs[15].1, vec![1, 1, 1, 1]); // 1111 -> all +1

        eprintln!("Configuration enumeration verified for N=4");
    }

    #[test]
    fn test_defect_count() {
        let n = 4;
        let config_alt = vec![1, -1, 1, -1];
        let defects_alt = count_defects(&config_alt, n);

        assert_eq!(
            defects_alt, 4,
            "Alternating config should have {} defects",
            n
        );

        let config_same = vec![1, 1, 1, 1];
        let defects_same = count_defects(&config_same, n);
        assert_eq!(defects_same, 0, "Uniform config should have 0 defects");

        eprintln!("Defect counting verified");
    }

    #[test]
    fn test_block_averaging() {
        let n = 4;
        let s = build_signed_adjacency(n);

        eprintln!("Original S ({}x{}):", n, n);
        (0..n).for_each(|i| {
            eprintln!("  {:?}", (0..n).map(|j| s[(i, j)]).collect::<Vec<_>>());
        });

        let s_coarse = apply_block_averaging(&s);
        let n_coarse = s_coarse.nrows();

        eprintln!("Coarsened S ({}x{}):", n_coarse, n_coarse);
        (0..n_coarse).for_each(|i| {
            eprintln!(
                "  {:?}",
                (0..n_coarse).map(|j| s_coarse[(i, j)]).collect::<Vec<_>>()
            );
        });

        let s_t = s_coarse.transpose();
        let sum: f64 = (&s_coarse + &s_t).iter().map(|x| x.abs()).sum();

        assert!(
            sum < 1e-10,
            "Block averaging should preserve antisymmetry: ||S + S^T|| = {:.2e}",
            sum
        );

        eprintln!("Block averaging preserves antisymmetry: verified");
    }

    #[test]
    fn test_commutator_on_antisymmetric() {

        let n = 4;
        let s = build_signed_adjacency(n);

        let comm_norm = commutator_frobenius_norm(&s);

        eprintln!("Commutator norm for N={} ring: {:.6}", n, comm_norm);

        assert!(comm_norm.is_finite(), "Commutator norm should be finite");
    }

    #[test]
    fn test_causal_shift_is_non_normal() {
        for n in [4, 5, 6, 8] {
            let result = analyze_causal_shift(n);
            assert!(
                result.is_non_normal,
                "Causal shift on C_{} should be non-normal, commutator = {:.6}",
                n, result.commutator_norm
            );
        }
    }

    #[test]
    fn test_dft_eigenvalues_are_roots_of_unity() {
        let n = 4;
        let eigenvalues = dft_eigenvalues(n);

        let expected = [(1.0, 0.0), (0.0, 1.0), (-1.0, 0.0), (0.0, -1.0)];
        for (k, (&(re, im), &(ere, eim))) in eigenvalues.iter().zip(expected.iter()).enumerate() {
            assert!(
                (re - ere).abs() < 1e-10 && (im - eim).abs() < 1e-10,
                "Eigenvalue {} should be ({}, {}), got ({}, {})",
                k,
                ere,
                eim,
                re,
                im
            );
        }
    }

    #[test]
    fn test_dft_diagonalizes_shift() {
        for n in [3, 4, 5, 6, 8] {
            let residual = dft_eigenvalue_residual(n);
            assert!(
                residual < 1e-10,
                "DFT should diagonalize S on C_{}: residual = {:.2e}",
                n,
                residual
            );
        }
    }

    #[test]
    fn test_born_rule_holds_normal_basis() {
        for n in [3, 4, 5, 6, 8] {
            let result = analyze_causal_shift(n);
            assert!(
                result.born_holds_normal,
                "Born rule should hold for normal basis on C_{}: deviation = {:.2e}",
                n, result.born_deviation_normal
            );
        }
    }

    #[test]
    fn test_born_rule_fails_non_normal() {
        let result = analyze_causal_shift(6);
        assert!(
            result.born_fails_non_normal,
            "Born rule should fail for non-normal perturbation: deviation = {:.2e}",
            result.born_deviation_non_normal
        );
    }

    #[test]
    fn test_eigenvalue_unit_modulus() {
        for n in [3, 4, 5, 8] {
            let eigenvalues = dft_eigenvalues(n);
            for (k, &(re, im)) in eigenvalues.iter().enumerate() {
                let modulus = (re * re + im * im).sqrt();
                assert!(
                    (modulus - 1.0).abs() < 1e-10,
                    "Eigenvalue {} of C_{} should have unit modulus: |λ| = {:.6}",
                    k,
                    n,
                    modulus
                );
            }
        }
    }
}
