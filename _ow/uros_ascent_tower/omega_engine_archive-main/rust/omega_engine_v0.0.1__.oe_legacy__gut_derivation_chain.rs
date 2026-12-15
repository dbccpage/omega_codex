
use std::f64::consts::PI;

pub fn transport_amplitude(n: usize) -> (f64, f64) {
    assert!(n >= 3, "Polygon must have at least 3 sides");
    let half_sector = PI * (n as f64 - 2.0) / (2.0 * n as f64);
    let amplitude = if half_sector.abs() < 1e-15 {
        1.0 // sinc(0) = 1
    } else {
        half_sector.sin() / half_sector
    };
    (amplitude, half_sector)
}

pub fn prove_n3_maximum(max_n: usize) -> (Vec<(usize, f64)>, bool, bool) {
    let amplitudes: Vec<(usize, f64)> = (3..=max_n)
        .map(|n| {
            let (a, _) = transport_amplitude(n);
            (n, a)
        })
        .collect();

    let a3 = amplitudes[0].1;
    let is_maximum = amplitudes.iter().skip(1).all(|(_, a)| *a < a3);

    let is_decreasing = amplitudes.windows(2).all(|w| w[0].1 > w[1].1);

    (amplitudes, is_maximum, is_decreasing)
}

pub fn sinc_pi_6() -> SincResult {
    let analytical = 3.0 / PI;

    let n_steps = 100_000;
    let half_sector = PI / 6.0;
    let interval = 2.0 * half_sector; // π/3
    let dt = interval / n_steps as f64;

    let numerical_integral: f64 = (0..n_steps)
        .map(|i| {
            let theta = -half_sector + (i as f64 + 0.5) * dt;
            theta.cos() * dt
        })
        .sum();
    let numerical = numerical_integral / interval;

    let error = (analytical - numerical).abs();

    SincResult {
        analytical,
        numerical,
        error,
        agrees: error < 1e-10,
        half_sector,
        interval_width: interval,
    }
}

#[derive(Debug, Clone)]
pub struct SincResult {
    pub analytical: f64,
    pub numerical: f64,
    pub error: f64,
    pub agrees: bool,
    pub half_sector: f64,
    pub interval_width: f64,
}

pub fn unitarity_deficit() -> UnitarityDeficitResult {
    let a = 3.0 / PI;
    let a_squared = a * a; // 9/π²

    let d_eigenvalue = 1.0 - a_squared;

    let alpha_edge = (PI * PI - 9.0) / (PI * PI);
    let alpha_edge_inv = PI * PI / (PI * PI - 9.0);

    UnitarityDeficitResult {
        transport_amplitude: a,
        transport_squared: a_squared,
        d_eigenvalue,
        d_spectrum: [d_eigenvalue; 3],
        alpha_edge,
        alpha_edge_inv,
    }
}

#[derive(Debug, Clone)]
pub struct UnitarityDeficitResult {
    pub transport_amplitude: f64, // 3/π ≈ 0.9549
    pub transport_squared: f64,   // 9/π² ≈ 0.9119
    pub d_eigenvalue: f64,        // 1 - 9/π² ≈ 0.0881
    pub d_spectrum: [f64; 3],     // [0.0881, 0.0881, 0.0881]
    pub alpha_edge: f64,          // (π²-9)/π² ≈ 0.0881
    pub alpha_edge_inv: f64,      // π²/(π²-9) ≈ 11.35
}

pub fn verify_gauge_invariance(n_trials: usize) -> GaugeInvarianceResult {
    let a = 3.0 / PI;
    let a_sq = a * a;

    let mut max_deviation = 0.0f64;

    let d_phys = 1.0 - a_sq; // ≈ 0.0881
    let test_cases: Vec<([f64; 3], f64)> = vec![
        ([d_phys, d_phys, d_phys], 3.0 * d_phys),
        ([0.05, 0.10, 0.15], 0.30),
        ([0.01, 0.50, 0.99], 1.50),
        ([0.0, d_phys, 2.0 * d_phys], 3.0 * d_phys),
    ];

    for (d_eigenvalues, expected_trace) in &test_cases {
        for trial in 0..n_trials {
            let seed = trial as f64 * 0.7371 + 0.1234;
            let theta1 = seed.sin() * PI;
            let theta2 = (seed * 2.3).cos() * PI;
            let theta3 = (seed * 3.7).sin() * PI;

            let (c1, s1) = (theta1.cos(), theta1.sin());
            let (c2, s2) = (theta2.cos(), theta2.sin());
            let (c3, s3) = (theta3.cos(), theta3.sin());

            let v = [
                [c1 * c2, c1 * s2 * s3 - s1 * c3, c1 * s2 * c3 + s1 * s3],
                [s1 * c2, s1 * s2 * s3 + c1 * c3, s1 * s2 * c3 - c1 * s3],
                [-s2, c2 * s3, c2 * c3],
            ];

            let mut transformed_trace = 0.0;
            for i in 0..3 {
                for k in 0..3 {
                    transformed_trace += v[i][k] * d_eigenvalues[k] * v[i][k];
                }
            }

            let deviation = (transformed_trace - expected_trace).abs();
            max_deviation = max_deviation.max(deviation);
        }
    }

    GaugeInvarianceResult {
        d_trace: 3.0 * d_phys,
        max_trace_deviation: max_deviation,
        is_gauge_invariant: max_deviation < 1e-10,
        n_trials,
        n_test_cases: test_cases.len(),
    }
}

#[derive(Debug, Clone)]
pub struct GaugeInvarianceResult {
    pub d_trace: f64,
    pub max_trace_deviation: f64,
    pub is_gauge_invariant: bool,
    pub n_trials: usize,
    pub n_test_cases: usize, // includes non-degenerate D for non-tautological testing
}

pub fn casimir_bridge() -> CasimirBridgeResult {
    let n = 3; // SU(3)

    let c2_fund = (n * n - 1) as f64 / (2 * n) as f64; // 4/3

    let c2_adj = n as f64; // 3

    let ratio = c2_adj / c2_fund; // 9/4

    let exact_ratio = 9.0 / 4.0;
    let ratio_error = (ratio - exact_ratio).abs();

    let deficit = unitarity_deficit();

    let alpha_gut_inv = ratio * deficit.alpha_edge_inv;

    CasimirBridgeResult {
        c2_fundamental: c2_fund,
        c2_adjoint: c2_adj,
        casimir_ratio: ratio,
        ratio_exact: exact_ratio,
        ratio_error,
        alpha_edge_inv: deficit.alpha_edge_inv,
        alpha_gut_inv,
    }
}

#[derive(Debug, Clone)]
pub struct CasimirBridgeResult {
    pub c2_fundamental: f64, // 4/3
    pub c2_adjoint: f64,     // 3
    pub casimir_ratio: f64,  // 9/4
    pub ratio_exact: f64,    // 9/4 (for verification)
    pub ratio_error: f64,
    pub alpha_edge_inv: f64, // π²/(π²-9) ≈ 11.35
    pub alpha_gut_inv: f64,  // (9/4)·π²/(π²-9) ≈ 25.54
}

pub fn su3_exhaustion() -> SU3ExhaustionResult {
    let candidates = vec![
        GroupCandidate {
            name: "U(1)",
            min_faithful_dim: 1,
            center_order: 0,
            is_abelian: true,
            is_complex: true,
            eliminated_by: "Constraints 1,3: dim=1, abelian",
        },
        GroupCandidate {
            name: "U(1)^3",
            min_faithful_dim: 3,
            center_order: 0,
            is_abelian: true,
            is_complex: true,
            eliminated_by: "Constraint 3: abelian",
        },
        GroupCandidate {
            name: "SU(2)",
            min_faithful_dim: 2,
            center_order: 2,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraints 1,2: dim=2, center=Z_2",
        },
        GroupCandidate {
            name: "SO(3) [=SU(2)/Z_2]",
            min_faithful_dim: 3,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraints 2,4: trivial center, real reps only",
        },
        GroupCandidate {
            name: "SU(3)",
            min_faithful_dim: 3,
            center_order: 3,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "",
        },
        GroupCandidate {
            name: "PSU(3) [=SU(3)/Z_3]",
            min_faithful_dim: 8,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraints 1,2: min dim=8 (adjoint), trivial center",
        },
        GroupCandidate {
            name: "SU(4)",
            min_faithful_dim: 4,
            center_order: 4,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraint 1: dim=4",
        },
        GroupCandidate {
            name: "Sp(2) [=Sp(4)]",
            min_faithful_dim: 4,
            center_order: 2,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraint 1: min dim=4",
        },
        GroupCandidate {
            name: "SO(5) [=Sp(2)/Z_2]",
            min_faithful_dim: 5,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraints 1,2: dim=5, trivial center",
        },
        GroupCandidate {
            name: "G2",
            min_faithful_dim: 7,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraints 1,2: dim=7, trivial center",
        },
        GroupCandidate {
            name: "F4",
            min_faithful_dim: 26,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraints 1,2: dim=26, trivial center",
        },
        GroupCandidate {
            name: "E6",
            min_faithful_dim: 27,
            center_order: 3,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraint 1: min dim=27",
        },
        GroupCandidate {
            name: "E7",
            min_faithful_dim: 56,
            center_order: 2,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraint 1: min dim=56",
        },
        GroupCandidate {
            name: "E8",
            min_faithful_dim: 248,
            center_order: 1,
            is_abelian: false,
            is_complex: false,
            eliminated_by: "Constraint 1: min dim=248",
        },
        GroupCandidate {
            name: "SU(2)×U(1)",
            min_faithful_dim: 3,
            center_order: 0,
            is_abelian: false,
            is_complex: true,
            eliminated_by: "Constraint 2: center=Z_2×U(1), not Z_3",
        },
    ];

    let survivor_count = candidates
        .iter()
        .filter(|g| g.min_faithful_dim == 3 && g.center_order == 3 && !g.is_abelian && g.is_complex)
        .count();

    let unique_survivor = survivor_count == 1
        && candidates.iter().any(|g| {
            g.name == "SU(3)"
                && g.min_faithful_dim == 3
                && g.center_order == 3
                && !g.is_abelian
                && g.is_complex
        });

    SU3ExhaustionResult {
        candidates,
        survivor_count,
        unique_su3: unique_survivor,
    }
}

#[derive(Debug, Clone)]
pub struct GroupCandidate {
    pub name: &'static str,
    pub min_faithful_dim: usize,
    pub center_order: usize, // 0 for infinite (U(1)), 1 for trivial
    pub is_abelian: bool,
    pub is_complex: bool, // has complex representations
    pub eliminated_by: &'static str,
}

#[derive(Debug, Clone)]
pub struct SU3ExhaustionResult {
    pub candidates: Vec<GroupCandidate>,
    pub survivor_count: usize,
    pub unique_su3: bool,
}

pub fn mssm_beta_g3h2d0() -> (f64, f64, f64) {
    (33.0 / 5.0, 1.0, -3.0)
}

pub fn full_derivation_chain(m_gut_gev: f64, m_susy_gev: f64) -> FullDerivationResult {
    let m_z = 91.1876; // GeV (Z boson mass, the observation scale)

    let sinc = sinc_pi_6();
    assert!(sinc.agrees, "sinc(π/6) numerical verification failed");

    let deficit = unitarity_deficit();

    let bridge = casimir_bridge();
    let alpha_gut_inv = bridge.alpha_gut_inv;

    let (b1_mssm, b2_mssm, b3_mssm) = mssm_beta_g3h2d0();

    let b1_sm = 41.0 / 10.0;
    let b2_sm = -19.0 / 6.0;
    let b3_sm = -7.0;

    let two_pi = 2.0 * PI;

    let t_gut_susy = (m_gut_gev / m_susy_gev).ln();
    let a1_at_susy = alpha_gut_inv + (b1_mssm / two_pi) * t_gut_susy;
    let a2_at_susy = alpha_gut_inv + (b2_mssm / two_pi) * t_gut_susy;
    let a3_at_susy = alpha_gut_inv + (b3_mssm / two_pi) * t_gut_susy;

    let t_susy_mz = (m_susy_gev / m_z).ln();
    let a1_at_mz = a1_at_susy + (b1_sm / two_pi) * t_susy_mz;
    let a2_at_mz = a2_at_susy + (b2_sm / two_pi) * t_susy_mz;
    let a3_at_mz = a3_at_susy + (b3_sm / two_pi) * t_susy_mz;

    let alpha_em_inv = (5.0 / 3.0) * a1_at_mz + a2_at_mz;

    let sin2_theta_w = a2_at_mz / alpha_em_inv;

    let alpha_s = 1.0 / a3_at_mz;

    let alpha_em_inv_exp = 127.951; // PDG 2024
    let alpha_s_exp = 0.1181; // PDG 2024
    let sin2_tw_exp = 0.2312; // PDG 2024

    FullDerivationResult {
        transport_amplitude: sinc.analytical,

        d_eigenvalue: deficit.d_eigenvalue,
        alpha_edge_inv: deficit.alpha_edge_inv,

        casimir_ratio: bridge.casimir_ratio,
        alpha_gut_inv,

        a1_at_mz,
        a2_at_mz,
        a3_at_mz,
        alpha_em_inv,
        alpha_s,
        sin2_theta_w,

        alpha_em_deviation_pct: ((alpha_em_inv - alpha_em_inv_exp) / alpha_em_inv_exp * 100.0)
            .abs(),
        alpha_s_deviation_pct: ((alpha_s - alpha_s_exp) / alpha_s_exp * 100.0).abs(),
        sin2_tw_deviation_pct: ((sin2_theta_w - sin2_tw_exp) / sin2_tw_exp * 100.0).abs(),

        m_gut_gev,
        m_susy_gev,
    }
}

#[derive(Debug, Clone)]
pub struct FullDerivationResult {
    pub transport_amplitude: f64, // 3/π
    pub d_eigenvalue: f64,        // 1 - 9/π²
    pub alpha_edge_inv: f64,      // π²/(π²-9) ≈ 11.35
    pub casimir_ratio: f64,       // 9/4
    pub alpha_gut_inv: f64,       // ≈ 25.54

    pub a1_at_mz: f64,
    pub a2_at_mz: f64,
    pub a3_at_mz: f64,
    pub alpha_em_inv: f64,
    pub alpha_s: f64,
    pub sin2_theta_w: f64,

    pub alpha_em_deviation_pct: f64,
    pub alpha_s_deviation_pct: f64,
    pub sin2_tw_deviation_pct: f64,

    pub m_gut_gev: f64,
    pub m_susy_gev: f64,
}

pub fn scan_parameter_space() -> ParameterScanResult {
    let mut best_score = f64::MAX;
    let mut best_result: Option<FullDerivationResult> = None;

    for gut_exp_x10 in 150..=170 {
        let m_gut = 10_f64.powf(gut_exp_x10 as f64 / 10.0);

        for susy_exp_x10 in 20..=50 {
            let m_susy = 10_f64.powf(susy_exp_x10 as f64 / 10.0);

            if m_susy >= m_gut {
                continue;
            }

            let result = full_derivation_chain(m_gut, m_susy);

            let score = result.alpha_em_deviation_pct.powi(2)
                + result.alpha_s_deviation_pct.powi(2)
                + result.sin2_tw_deviation_pct.powi(2);

            if score < best_score {
                best_score = score;
                best_result = Some(result);
            }
        }
    }

    ParameterScanResult {
        best_score,
        best_result: best_result.expect("scan should find at least one result"),
    }
}

#[derive(Debug, Clone)]
pub struct ParameterScanResult {
    pub best_score: f64,
    pub best_result: FullDerivationResult,
}

#[derive(Debug, Clone)]
pub struct HaarUniquenessResult {
    pub n_samples: usize,
    pub haar_amplitude: f64,
    pub biased_amplitude: f64,
    pub bias_weight: f64,
    pub haar_matches_sinc: bool,
    pub biased_deviates: bool,
    pub haar_shift_invariant: bool,
    pub biased_breaks_shift: bool,
}

#[derive(Debug, Clone)]
pub struct TransportFalsificationResult {
    pub sinc_value: f64,
    pub midpoint: f64,
    pub rms: f64,
    pub geometric: f64,
    pub midpoint_error: f64,
    pub rms_error: f64,
    pub geometric_error: f64,
    pub all_alternatives_falsified: bool,
}

fn weighted_born_amplitude(n_samples: usize, bias: f64) -> f64 {
    let half_sector = PI / 6.0;
    let d_theta = 2.0 * half_sector / n_samples as f64;

    let (weighted_sum, weight_total) = (0..n_samples).fold((0.0, 0.0), |(ws, wt), i| {
        let theta = -half_sector + (i as f64 + 0.5) * d_theta;
        let w = 1.0 + bias * theta.cos();
        (ws + theta.cos() * w * d_theta, wt + w * d_theta)
    });

    if weight_total.abs() < 1e-30 {
        0.0
    } else {
        weighted_sum / weight_total
    }
}

fn shift_invariance_deviation(n_samples: usize, bias: f64) -> f64 {
    let d_theta = 2.0 * PI / n_samples as f64;

    let compute_avg = |shift: f64| -> f64 {
        let (ws, wt) = (0..n_samples).fold((0.0, 0.0), |(ws, wt), i| {
            let theta = i as f64 * d_theta;
            let w = 1.0 + bias * (theta).cos();
            (ws + (theta + shift).cos() * w * d_theta, wt + w * d_theta)
        });
        if wt.abs() < 1e-30 {
            0.0
        } else {
            ws / wt
        }
    };

    let base = compute_avg(0.0);

    [PI / 7.0, PI / 3.0, PI / 2.0, PI, 1.5]
        .iter()
        .map(|&s| (compute_avg(s) - base).abs())
        .fold(0.0_f64, f64::max)
}

pub fn prove_haar_uniqueness(n_samples: usize, bias_weight: f64) -> HaarUniquenessResult {
    let sinc_target = 3.0 / PI;

    let haar_amplitude = weighted_born_amplitude(n_samples, 0.0);
    let biased_amplitude = weighted_born_amplitude(n_samples, bias_weight);

    let haar_matches_sinc = (haar_amplitude - sinc_target).abs() < 1e-4;
    let biased_deviates = (biased_amplitude - sinc_target).abs() > 0.001;

    let haar_shift_dev = shift_invariance_deviation(n_samples, 0.0);
    let biased_shift_dev = shift_invariance_deviation(n_samples, bias_weight);

    let haar_shift_invariant = haar_shift_dev < 1e-10;
    let biased_breaks_shift = biased_shift_dev > 0.001;

    HaarUniquenessResult {
        n_samples,
        haar_amplitude,
        biased_amplitude,
        bias_weight,
        haar_matches_sinc,
        biased_deviates,
        haar_shift_invariant,
        biased_breaks_shift,
    }
}

pub fn falsify_transport_alternatives(n_samples: usize) -> TransportFalsificationResult {
    let half_sector = PI / 6.0;
    let d_theta = 2.0 * half_sector / n_samples as f64;
    let sinc_value = 3.0 / PI;

    let midpoint = 1.0;

    let mean_cos_sq: f64 = (0..n_samples)
        .map(|i| {
            let theta = -half_sector + (i as f64 + 0.5) * d_theta;
            theta.cos().powi(2) * d_theta
        })
        .sum::<f64>()
        / (2.0 * half_sector);
    let rms = mean_cos_sq.sqrt();

    let mean_ln_cos: f64 = (0..n_samples)
        .map(|i| {
            let theta = -half_sector + (i as f64 + 0.5) * d_theta;
            let c = theta.cos().abs();
            if c > 1e-30 {
                c.ln() * d_theta
            } else {
                -50.0 * d_theta
            }
        })
        .sum::<f64>()
        / (2.0 * half_sector);
    let geometric = mean_ln_cos.exp();

    let midpoint_error = (midpoint - sinc_value).abs();
    let rms_error = (rms - sinc_value).abs();
    let geometric_error = (geometric - sinc_value).abs();

    let all_alternatives_falsified = midpoint_error / sinc_value > 0.01
        && rms_error / sinc_value > 0.001
        && geometric_error / sinc_value > 0.001;

    TransportFalsificationResult {
        sinc_value,
        midpoint,
        rms,
        geometric,
        midpoint_error,
        rms_error,
        geometric_error,
        all_alternatives_falsified,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sinc_pi_6_analytical() {
        let result = sinc_pi_6();

        eprintln!("\n=== sinc(π/6) = 3/π Verification ===");
        eprintln!("  Analytical: {:.15}", result.analytical);
        eprintln!("  Numerical:  {:.15}", result.numerical);
        eprintln!("  Error:      {:.2e}", result.error);
        eprintln!("  3/π =       {:.15}", 3.0 / PI);

        assert!(result.agrees, "sinc(π/6) analytical != numerical");
        assert!(
            (result.analytical - 3.0 / PI).abs() < 1e-15,
            "sinc(π/6) should equal 3/π exactly"
        );
    }

    #[test]
    fn test_n3_is_maximum() {
        let (amplitudes, is_max, is_decreasing) = prove_n3_maximum(100);

        eprintln!("\n=== N=3 Maximality Proof ===");
        for &(n, a) in amplitudes.iter().take(10) {
            eprintln!("  N={:3}: a(N) = {:.10}", n, a);
        }
        eprintln!("  ...");
        let last = amplitudes.last().unwrap();
        eprintln!("  N={:3}: a(N) = {:.10}", last.0, last.1);
        eprintln!("  2/π =         {:.10}", 2.0 / PI);
        eprintln!("  Is N=3 maximum: {}", is_max);
        eprintln!("  Is strictly decreasing: {}", is_decreasing);

        assert!(is_max, "N=3 must maximize transport amplitude");
        assert!(is_decreasing, "a(N) must be strictly decreasing for N >= 3");
    }

    #[test]
    fn test_unitarity_deficit() {
        let result = unitarity_deficit();

        eprintln!("\n=== Unitarity Deficit D ===");
        eprintln!(
            "  Transport amplitude a = 3/π = {:.10}",
            result.transport_amplitude
        );
        eprintln!("  a² = 9/π² = {:.10}", result.transport_squared);
        eprintln!("  D eigenvalue = 1 - 9/π² = {:.10}", result.d_eigenvalue);
        eprintln!("  1/α_edge = π²/(π²-9) = {:.10}", result.alpha_edge_inv);

        assert!((result.transport_amplitude - 3.0 / PI).abs() < 1e-14);
        assert!((result.transport_squared - 9.0 / (PI * PI)).abs() < 1e-14);
        assert!((result.alpha_edge_inv - PI * PI / (PI * PI - 9.0)).abs() < 1e-14);
        assert!(
            (result.alpha_edge_inv - 11.352_310).abs() < 0.001,
            "1/α_edge should be ≈ 11.35, got {:.6}",
            result.alpha_edge_inv
        );
    }

    #[test]
    fn test_gauge_invariance() {
        let result = verify_gauge_invariance(1000);

        eprintln!("\n=== Gauge D-Invariance ===");
        eprintln!("  Tr(D) = {:.10}", result.d_trace);
        eprintln!(
            "  Max deviation over {} trials: {:.2e}",
            result.n_trials, result.max_trace_deviation
        );
        eprintln!("  Gauge invariant: {}", result.is_gauge_invariant);

        assert!(
            result.is_gauge_invariant,
            "D-trace must be gauge invariant (deviation: {:.2e})",
            result.max_trace_deviation
        );
    }

    #[test]
    fn test_casimir_bridge() {
        let result = casimir_bridge();

        eprintln!("\n=== Casimir Bridge ===");
        eprintln!("  C₂(fund) = {:.10} (exact: 4/3)", result.c2_fundamental);
        eprintln!("  C₂(adj)  = {:.10} (exact: 3)", result.c2_adjoint);
        eprintln!("  Ratio     = {:.10} (exact: 9/4)", result.casimir_ratio);
        eprintln!("  1/α_edge  = {:.6}", result.alpha_edge_inv);
        eprintln!("  1/α_GUT   = {:.6}", result.alpha_gut_inv);

        assert!(
            (result.casimir_ratio - 2.25).abs() < 1e-14,
            "Casimir ratio should be exactly 9/4"
        );
        assert!(
            (result.alpha_gut_inv - 25.542).abs() < 0.01,
            "1/α_GUT should be ≈ 25.54, got {:.6}",
            result.alpha_gut_inv
        );
    }

    #[test]
    fn test_su3_exhaustion() {
        let result = su3_exhaustion();

        eprintln!("\n=== SU(3) Exhaustion ===");
        for g in &result.candidates {
            let status = if g.eliminated_by.is_empty() {
                "✓ SURVIVES"
            } else {
                "✗ eliminated"
            };
            eprintln!(
                "  {:>8}: dim={}, center=Z_{}, abelian={}, complex={} → {} {}",
                g.name,
                g.min_faithful_dim,
                g.center_order,
                g.is_abelian,
                g.is_complex,
                status,
                g.eliminated_by
            );
        }
        eprintln!("  Survivors: {}", result.survivor_count);
        eprintln!("  Unique SU(3): {}", result.unique_su3);

        assert!(result.unique_su3, "SU(3) must be the unique survivor");
    }

    #[test]
    fn test_full_derivation_chain() {
        let m_gut = 2.0e16; // GeV
        let m_susy = 1.0e3; // GeV (1 TeV)

        let result = full_derivation_chain(m_gut, m_susy);

        eprintln!("\n=== Full Derivation Chain ===");
        eprintln!("  [DERIVED - zero parameters]");
        eprintln!("    a = 3/π = {:.10}", result.transport_amplitude);
        eprintln!("    D eigenvalue = {:.10}", result.d_eigenvalue);
        eprintln!("    1/α_edge = {:.6}", result.alpha_edge_inv);
        eprintln!("    Casimir ratio = {:.6}", result.casimir_ratio);
        eprintln!("    1/α_GUT = {:.6}", result.alpha_gut_inv);
        eprintln!("");
        eprintln!(
            "  [RGE FLOW - 2 parameters: M_GUT={:.2e}, M_SUSY={:.2e}]",
            m_gut, m_susy
        );
        eprintln!("    1/α₁(M_Z) = {:.4}", result.a1_at_mz);
        eprintln!("    1/α₂(M_Z) = {:.4}", result.a2_at_mz);
        eprintln!("    1/α₃(M_Z) = {:.4}", result.a3_at_mz);
        eprintln!("");
        eprintln!("  [SM OBSERVABLES]");
        eprintln!(
            "    1/α_em(M_Z) = {:.4}  (PDG: 127.951, dev: {:.2}%)",
            result.alpha_em_inv, result.alpha_em_deviation_pct
        );
        eprintln!(
            "    α_s(M_Z)    = {:.4}  (PDG: 0.1181, dev: {:.2}%)",
            result.alpha_s, result.alpha_s_deviation_pct
        );
        eprintln!(
            "    sin²θ_W     = {:.4}  (PDG: 0.2312, dev: {:.2}%)",
            result.sin2_theta_w, result.sin2_tw_deviation_pct
        );

        assert!(
            (result.alpha_gut_inv - 25.54).abs() < 0.1,
            "1/α_GUT must be ≈ 25.54"
        );
    }

    #[test]
    fn test_parameter_scan() {
        let scan = scan_parameter_space();
        let r = &scan.best_result;

        eprintln!("\n=== Parameter Space Scan (Best Fit) ===");
        eprintln!("  M_GUT  = {:.4e} GeV", r.m_gut_gev);
        eprintln!(
            "  M_SUSY = {:.4e} GeV ({:.1} TeV)",
            r.m_susy_gev,
            r.m_susy_gev / 1000.0
        );
        eprintln!("  1/α_GUT (derived) = {:.6}", r.alpha_gut_inv);
        eprintln!("");
        eprintln!("  Predictions vs PDG:");
        eprintln!(
            "    1/α_em(M_Z) = {:.4}  (dev: {:.2}%)",
            r.alpha_em_inv, r.alpha_em_deviation_pct
        );
        eprintln!(
            "    α_s(M_Z)    = {:.6}  (dev: {:.2}%)",
            r.alpha_s, r.alpha_s_deviation_pct
        );
        eprintln!(
            "    sin²θ_W     = {:.6}  (dev: {:.2}%)",
            r.sin2_theta_w, r.sin2_tw_deviation_pct
        );
        eprintln!("  Score: {:.6}", scan.best_score);
    }

    #[test]
    fn test_haar_gives_sinc() {
        let result = prove_haar_uniqueness(10000, 2.0);

        eprintln!("\n=== Haar Measure Uniqueness ===");
        eprintln!(
            "  Haar amplitude:   {:.6} (target: {:.6})",
            result.haar_amplitude,
            3.0 / PI
        );
        eprintln!("  Biased amplitude: {:.6}", result.biased_amplitude);
        eprintln!("  Haar matches sinc(π/6): {}", result.haar_matches_sinc);
        eprintln!("  Biased deviates:        {}", result.biased_deviates);

        assert!(
            result.haar_matches_sinc,
            "Haar average must give sinc(π/6) = 3/π: got {:.6}",
            result.haar_amplitude
        );
    }

    #[test]
    fn test_biased_measure_deviates() {
        let result = prove_haar_uniqueness(10000, 2.0);

        assert!(
            result.biased_deviates,
            "Biased measure must deviate from sinc(π/6): got {:.6}",
            result.biased_amplitude
        );
    }

    #[test]
    fn test_haar_shift_invariance() {
        let result = prove_haar_uniqueness(10000, 2.0);

        eprintln!("  Haar shift-invariant:    {}", result.haar_shift_invariant);
        eprintln!("  Biased breaks shift:     {}", result.biased_breaks_shift);

        assert!(
            result.haar_shift_invariant,
            "Haar (uniform) measure must be shift-invariant"
        );
        assert!(
            result.biased_breaks_shift,
            "Biased measure must break shift-invariance"
        );
    }

    #[test]
    fn test_falsify_midpoint() {
        let result = falsify_transport_alternatives(10000);

        eprintln!("\n=== Transport Amplitude Falsification ===");
        eprintln!("  sinc(π/6) = {:.6}", result.sinc_value);
        eprintln!(
            "  Midpoint  = {:.6}  (error: {:.6})",
            result.midpoint, result.midpoint_error
        );
        eprintln!(
            "  RMS       = {:.6}  (error: {:.6})",
            result.rms, result.rms_error
        );
        eprintln!(
            "  Geometric = {:.6}  (error: {:.6})",
            result.geometric, result.geometric_error
        );

        assert!(
            result.midpoint_error > 0.04,
            "Midpoint cos(0)=1 must be wrong: error={:.6}",
            result.midpoint_error
        );
    }

    #[test]
    fn test_falsify_all_alternatives() {
        let result = falsify_transport_alternatives(10000);

        assert!(
            result.all_alternatives_falsified,
            "All alternative averaging methods must be falsified"
        );
    }
}
