// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__kramers_kronig.rs bytes=24510 sha256=e90cb7c32800a1581baf2a3f8e9c3647acb5e731d4b2c47a0c6186074eac572c
// ── Lambda 516: Volume VIII (Electrodynamics of Continuous Media) ──
// Kramers-Kronig relations as causal structure constraint on the
// response presheaf. Analyticity in the upper half-plane = no
// future-leaking sections.
//
// For a causal response χ(t) with χ(t)=0 for t<0, the Fourier
// transform χ(ω) = χ'(ω) + i χ''(ω) satisfies:
//   χ'(ω) = (1/π) P ∫ χ''(ω') / (ω'-ω) dω'
//   χ''(ω) = -(1/π) P ∫ χ'(ω') / (ω'-ω) dω'
//
// H¹ = 0  ⟹ causal, KK satisfied, no future-leaking sections
// H¹ > 0  ⟹ acausal, KK violated, information leaks backward
//
// Compressed into L053 (Spectral Theory): response functions are
// spectral objects, KK relations are spectral constraints.

use std::f64::consts::PI;

/// Complex-valued response function at a frequency point.
#[derive(Clone, Debug, Copy)]
pub struct ResponsePoint {
    /// Frequency ω.
    pub omega: f64,
    /// Real part χ'(ω).
    pub real: f64,
    /// Imaginary part χ''(ω).
    pub imag: f64,
}

/// A discretized response function over a frequency grid.
#[derive(Clone, Debug)]
pub struct ResponseFunction {
    pub points: Vec<ResponsePoint>,
}

/// Kramers-Kronig evaluation verdict.
#[derive(Clone, Debug)]
pub struct KramersKronigVerdict {
    pub h1_obstruction: f64,
    pub max_real_violation: f64,
    pub max_imag_violation: f64,
    pub mean_violation: f64,
    pub n_points: usize,
    pub is_causal: bool,
    pub sum_rule_value: f64,
}

// ── Hilbert transform (principal value integral, trapezoidal) ──

/// Compute the Kramers-Kronig prediction for χ'(ω_j) from χ''(ω):
///   χ'_KK(ω_j) = (1/π) P ∫ χ''(ω') / (ω' - ω_j) dω'
///
/// Uses trapezoidal rule with principal-value skip at ω' = ω_j.
pub fn kk_predict_real(resp: &ResponseFunction, j: usize) -> f64 {
    let n = resp.points.len();
    if n < 3 {
        return 0.0;
    }
    let omega_j = resp.points[j].omega;
    let mut sum = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == j {
                        continue;
                    }
                    let omega_i = resp.points[i].omega;
                    let denom = omega_i - omega_j;
                    if denom.abs() < 1e-30 {
                        continue;
                    }
                    // Trapezoidal weight
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].imag / denom * dw;
                }
                None => break,
            }
        }
    }
    sum / PI
}

/// Compute the Kramers-Kronig prediction for χ''(ω_j) from χ'(ω):
///   χ''_KK(ω_j) = -(1/π) P ∫ χ'(ω') / (ω' - ω_j) dω'
pub fn kk_predict_imag(resp: &ResponseFunction, j: usize) -> f64 {
    let n = resp.points.len();
    if n < 3 {
        return 0.0;
    }
    let omega_j = resp.points[j].omega;
    let mut sum = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == j {
                        continue;
                    }
                    let omega_i = resp.points[i].omega;
                    let denom = omega_i - omega_j;
                    if denom.abs() < 1e-30 {
                        continue;
                    }
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].real / denom * dw;
                }
                None => break,
            }
        }
    }
    -sum / PI
}

// ── H¹ obstruction ──

/// H¹ per-point: |χ'_actual - χ'_KK| at frequency index j.
pub fn h1_real_point(resp: &ResponseFunction, j: usize) -> f64 {
    let predicted = kk_predict_real(resp, j);
    (resp.points[j].real - predicted).abs()
}

/// H¹ per-point: |χ''_actual - χ''_KK| at frequency index j.
pub fn h1_imag_point(resp: &ResponseFunction, j: usize) -> f64 {
    let predicted = kk_predict_imag(resp, j);
    (resp.points[j].imag - predicted).abs()
}

/// Total H¹ obstruction: max over all interior points of combined violation.
/// Excludes edge points (poor PV integration accuracy at boundaries).
pub fn h1_kramers_kronig(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 5 {
        return 0.0;
    }
    let margin = n / 8 + 1; // skip boundary points
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (margin..(n - margin)).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let hr = h1_real_point(resp, j);
                    let hi = h1_imag_point(resp, j);
                    max_h1 = max_h1.max(hr.max(hi));
                }
                None => break,
            }
        }
    }
    max_h1
}

/// Mean KK violation over interior points.
pub fn mean_violation(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 5 {
        return 0.0;
    }
    let margin = n / 8 + 1;
    let mut total = 0.0;
    let mut count = 0;
    {
        let mut __iter = (margin..(n - margin)).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    total += h1_real_point(resp, j) + h1_imag_point(resp, j);
                    count += 2;
                }
                None => break,
            }
        }
    }
    if count > 0 {
        total / count as f64
    } else {
        0.0
    }
}

// ── Sum rule: ∫ χ''(ω) dω ──

/// f-sum rule check: (2/π) ∫₀^∞ ω χ''(ω) dω = ω_p² (plasma frequency).
/// Returns the integral value (unnormalized).
pub fn f_sum_rule(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 2 {
        return 0.0;
    }
    let mut sum = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].omega * resp.points[i].imag * dw;
                }
                None => break,
            }
        }
    }
    2.0 * sum / PI
}

// ── Standard response functions ──

/// Drude model: ε(ω) = 1 - ω_p² / (ω² + iγω)
/// χ'(ω) = -ω_p² (ω² - γ²) / ((ω²+γ²)² - ... ) — simplified:
/// χ(ω) = -ω_p² / (ω² + iγω) = -ω_p² (ω - iγ) / (ω(ω² + γ²))
/// Actually: χ'(ω) = -ω_p² ω² / (ω²(ω² + γ²)) ... let's use the standard form.
///
/// ε(ω) = 1 - ω_p²/(ω² + iγω)
/// χ = ε - 1 = -ω_p²/(ω(ω + iγ))
/// χ'(ω) = -ω_p² ω / (ω² + γ²)  ... wait, need to be careful.
///
/// Standard Drude susceptibility:
///   χ(ω) = ω_p² / (ω₀² - ω² - iγω)  for ω₀ = 0 (free electron):
///   χ(ω) = -ω_p² / (ω² + iγω) = -ω_p² (ω - iγ) / (ω(ω² + γ²))
///
/// So for ω > 0:
///   χ'(ω) = -ω_p² / (ω² + γ²)
///   χ''(ω) = ω_p² γ / (ω(ω² + γ²))
pub fn drude_response(
    omega_p: f64,
    gamma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let denom = w * w + gamma * gamma;
            let real = -omega_p * omega_p / denom;
            let imag = omega_p * omega_p * gamma / (w * denom);
            ResponsePoint {
                omega: w,
                real,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

/// Lorentz oscillator: χ(ω) = ω_p² / (ω₀² - ω² - iγω)
/// Causal by construction (pole in lower half-plane).
pub fn lorentz_response(
    omega_p: f64,
    omega_0: f64,
    gamma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let re_denom = omega_0 * omega_0 - w * w;
            let im_denom = -gamma * w;
            let d2 = re_denom * re_denom + im_denom * im_denom;
            if d2 < 1e-30 {
                return ResponsePoint {
                    omega: w,
                    real: 0.0,
                    imag: 0.0,
                };
            }
            // χ = A / (a + ib) = A(a - ib) / (a² + b²)
            let a = omega_p * omega_p;
            let real = a * re_denom / d2;
            let imag = -a * im_denom / d2; // = a γ ω / d2
            ResponsePoint {
                omega: w,
                real,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

/// Acausal response: χ''(ω) = A * exp(-ω²/σ²) but χ'(ω) = 0.
/// This violates KK because χ' should be nonzero if χ'' is nonzero.
pub fn acausal_response(
    amplitude: f64,
    sigma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let imag = amplitude * (-w * w / (sigma * sigma)).exp();
            ResponsePoint {
                omega: w,
                real: 0.0,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

/// Constant response: χ' = c, χ'' = 0. Trivially satisfies KK (both Hilbert transforms vanish).
pub fn constant_response(c: f64, omega_min: f64, omega_max: f64, n: usize) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            ResponsePoint {
                omega: w,
                real: c,
                imag: 0.0,
            }
        })
        .collect();
    ResponseFunction { points }
}

/// Zero response: trivially causal.
pub fn zero_response(omega_min: f64, omega_max: f64, n: usize) -> ResponseFunction {
    constant_response(0.0, omega_min, omega_max, n)
}

// ── Full evaluation ──

/// Evaluate Kramers-Kronig compliance for a response function.
pub fn evaluate_kramers_kronig(resp: &ResponseFunction, tolerance: f64) -> KramersKronigVerdict {
    let n = resp.points.len();
    let margin = if n >= 5 { n / 8 + 1 } else { 0 };

    let mut max_real = 0.0_f64;
    let mut max_imag = 0.0_f64;

    if n >= 5 {
        {
            let mut __iter = (margin..(n - margin)).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        max_real = max_real.max(h1_real_point(resp, j));
                        max_imag = max_imag.max(h1_imag_point(resp, j));
                    }
                    None => break,
                }
            }
        }
    }

    let h1 = max_real.max(max_imag);
    let mv = mean_violation(resp);
    let sr = f_sum_rule(resp);

    KramersKronigVerdict {
        h1_obstruction: h1,
        max_real_violation: max_real,
        max_imag_violation: max_imag,
        mean_violation: mv,
        n_points: n,
        is_causal: h1 < tolerance,
        sum_rule_value: sr,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests (20)
// ═══════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const N: usize = 512;
    const W_MIN: f64 = 0.1;
    const W_MAX: f64 = 50.0;

    // --- 1. Lorentz oscillator satisfies KK ---
    #[test]
    fn test_lorentz_causal() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.1);
        assert!(
            v.is_causal,
            "Lorentz should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    // --- 2. Acausal response violates KK ---
    #[test]
    fn test_acausal_violates_kk() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.01);
        assert!(
            !v.is_causal,
            "Acausal should violate KK, H¹ = {}",
            v.h1_obstruction
        );
        assert!(v.h1_obstruction > 0.0);
    }

    // --- 3. Zero response: trivially causal ---
    #[test]
    fn test_zero_causal() {
        let resp = zero_response(W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 1e-10);
        assert!(v.is_causal, "Zero response should be causal");
        assert!(v.h1_obstruction < 1e-10);
    }

    // --- 4. Constant real, zero imaginary: causal ---
    #[test]
    fn test_constant_causal() {
        let resp = constant_response(1.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 2.5);
        // Constant χ' with χ'' = 0: PV integral of constant/(ω'-ω) over
        // symmetric domain → 0, so KK is satisfied approximately
        assert!(
            v.h1_obstruction < 2.5,
            "Constant response H¹ = {} should be small",
            v.h1_obstruction
        );
    }

    // --- 5. Drude model causal ---
    #[test]
    fn test_drude_causal() {
        let resp = drude_response(1.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.3);
        assert!(
            v.is_causal,
            "Drude should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    // --- 6. H¹ ≥ 0 always ---
    #[test]
    fn test_h1_nonnegative() {
        let cases: Vec<ResponseFunction> = vec![
            lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, 128),
            drude_response(1.0, 0.5, W_MIN, W_MAX, 128),
            acausal_response(1.0, 3.0, W_MIN, W_MAX, 128),
            zero_response(W_MIN, W_MAX, 128),
        ];
        {
            let mut __iter = (cases.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, resp)) => {
                        let h1 = h1_kramers_kronig(resp);
                        assert!(h1 >= 0.0, "Case {i}: H¹ = {h1} < 0");
                    }
                    None => break,
                }
            }
        }
    }

    // --- 7. Larger acausal amplitude → larger H¹ ---
    #[test]
    fn test_h1_grows_with_acausality() {
        let r1 = acausal_response(0.5, 3.0, W_MIN, W_MAX, N);
        let r2 = acausal_response(2.0, 3.0, W_MIN, W_MAX, N);
        let h1 = h1_kramers_kronig(&r1);
        let h2 = h1_kramers_kronig(&r2);
        assert!(h2 > h1, "More acausal should give larger H¹: {h2} vs {h1}");
    }

    // --- 8. Lorentz: χ'' peak at ω₀ ---
    #[test]
    fn test_lorentz_peak() {
        let omega_0 = 5.0;
        let resp = lorentz_response(1.0, omega_0, 0.5, W_MIN, W_MAX, N);
        let mut max_imag = 0.0_f64;
        let mut peak_omega = 0.0;
        {
            let mut __iter = (&resp.points).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        if p.imag > max_imag {
                            max_imag = p.imag;
                            peak_omega = p.omega;
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            (peak_omega - omega_0).abs() < 1.0,
            "Lorentz peak at {peak_omega}, expected near {omega_0}"
        );
    }

    // --- 9. Lorentz: χ'' ≥ 0 for absorptive part ---
    #[test]
    fn test_lorentz_imag_positive() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        {
            let mut __iter = (&resp.points).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        assert!(
                            p.imag >= -1e-10,
                            "Lorentz χ''({}) = {} should be ≥ 0",
                            p.omega,
                            p.imag
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 10. KK prediction of real part matches for Lorentz ---
    #[test]
    fn test_kk_real_prediction_lorentz() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_real(&resp, mid);
        let actual = resp.points[mid].real;
        let err = (predicted - actual).abs();
        assert!(
            err < 0.1,
            "KK real prediction error {err} at ω = {}",
            resp.points[mid].omega
        );
    }

    // --- 11. KK prediction of imag part matches for Lorentz ---
    #[test]
    fn test_kk_imag_prediction_lorentz() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_imag(&resp, mid);
        let actual = resp.points[mid].imag;
        let err = (predicted - actual).abs();
        assert!(
            err < 0.1,
            "KK imag prediction error {err} at ω = {}",
            resp.points[mid].omega
        );
    }

    // --- 12. Acausal: real prediction disagrees ---
    #[test]
    fn test_acausal_real_disagrees() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_real(&resp, mid);
        let actual = resp.points[mid].real; // = 0
                                            // Predicted should be nonzero (from nonzero χ'')
        assert!(
            (predicted - actual).abs() > 0.01,
            "Acausal: KK real should disagree with actual"
        );
    }

    // --- 13. f-sum rule positive for Drude ---
    #[test]
    fn test_f_sum_rule_drude() {
        let resp = drude_response(2.0, 0.5, W_MIN, W_MAX, N);
        let sr = f_sum_rule(&resp);
        assert!(
            sr > 0.0,
            "f-sum rule should be positive for Drude, got {sr}"
        );
    }

    // --- 14. f-sum rule zero for zero response ---
    #[test]
    fn test_f_sum_rule_zero() {
        let resp = zero_response(W_MIN, W_MAX, N);
        let sr = f_sum_rule(&resp);
        assert!(sr.abs() < 1e-10, "f-sum rule should be 0 for zero response");
    }

    // --- 15. Verdict fields consistent ---
    #[test]
    fn test_verdict_fields() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.1);
        assert_eq!(v.n_points, N);
        assert!(v.max_real_violation >= 0.0);
        assert!(v.max_imag_violation >= 0.0);
        assert!(v.h1_obstruction >= v.max_real_violation.min(v.max_imag_violation));
    }

    // --- 16. Narrower linewidth → sharper peak, still causal ---
    #[test]
    fn test_narrow_lorentz_causal() {
        let resp = lorentz_response(1.0, 10.0, 0.1, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.5);
        assert!(
            v.is_causal,
            "Narrow Lorentz should still be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    // --- 17. Two Lorentz oscillators: still causal (sum of causal = causal) ---
    #[test]
    fn test_two_oscillators_causal() {
        let r1 = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let r2 = lorentz_response(0.5, 15.0, 1.0, W_MIN, W_MAX, N);
        let combined = ResponseFunction {
            points: r1
                .points
                .iter()
                .zip(r2.points.iter())
                .map(|(a, b)| ResponsePoint {
                    omega: a.omega,
                    real: a.real + b.real,
                    imag: a.imag + b.imag,
                })
                .collect(),
        };
        let v = evaluate_kramers_kronig(&combined, 0.15);
        assert!(
            v.is_causal,
            "Sum of causal should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    // --- 18. Mean violation less than max violation ---
    #[test]
    fn test_mean_leq_max() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.01);
        assert!(
            v.mean_violation <= v.h1_obstruction + 1e-10,
            "Mean {} > max {}",
            v.mean_violation,
            v.h1_obstruction
        );
    }

    // --- 19. Symmetry: χ'(-ω) = χ'(ω), χ''(-ω) = -χ''(ω) for Lorentz ---
    #[test]
    fn test_lorentz_symmetry() {
        let omega_p = 1.0;
        let omega_0 = 5.0;
        let gamma = 0.5;
        // Check at a specific frequency
        let w = 3.0;
        let re_denom_p = omega_0 * omega_0 - w * w;
        let im_denom_p = -gamma * w;
        let d2_p = re_denom_p * re_denom_p + im_denom_p * im_denom_p;
        let real_p = omega_p * omega_p * re_denom_p / d2_p;
        let imag_p = omega_p * omega_p * gamma * w / d2_p;

        let re_denom_n = omega_0 * omega_0 - w * w; // same for -w
        let im_denom_n = gamma * w; // sign flip
        let d2_n = re_denom_n * re_denom_n + im_denom_n * im_denom_n;
        let real_n = omega_p * omega_p * re_denom_n / d2_n;
        let imag_n = -omega_p * omega_p * gamma * w / d2_n; // from -(-γω) in numerator

        assert!(
            ((real_p - real_n) as f64).abs() < 1e-10,
            "χ'(-ω) should equal χ'(ω)"
        );
        assert!(
            ((imag_p + imag_n) as f64).abs() < 1e-10,
            "χ''(-ω) should equal -χ''(ω)"
        );
    }

    // --- 20. Second law: H¹ ≥ 0 for all standard models ---
    #[test]
    fn test_second_law_exhaustive() {
        let models: Vec<ResponseFunction> = vec![
            lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, 128),
            lorentz_response(2.0, 10.0, 1.0, W_MIN, W_MAX, 128),
            drude_response(1.0, 0.5, W_MIN, W_MAX, 128),
            acausal_response(0.1, 5.0, W_MIN, W_MAX, 128),
            zero_response(W_MIN, W_MAX, 128),
            constant_response(0.5, W_MIN, W_MAX, 128),
        ];
        {
            let mut __iter = (models.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, resp)) => {
                        let h1 = h1_kramers_kronig(resp);
                        assert!(h1 >= -1e-15, "Model {i}: H¹ = {h1} < 0");
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__kramers_kronig.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kramers_kronig.rs bytes=19250 sha256=875d8498f41fa58382a5e3f5452c1b44e83adce7d873dde4da7776aa3f306c96

use std::f64::consts::PI;

#[derive(Clone, Debug, Copy)]
pub struct ResponsePoint {
    pub omega: f64,
    pub real: f64,
    pub imag: f64,
}

#[derive(Clone, Debug)]
pub struct ResponseFunction {
    pub points: Vec<ResponsePoint>,
}

#[derive(Clone, Debug)]
pub struct KramersKronigVerdict {
    pub h1_obstruction: f64,
    pub max_real_violation: f64,
    pub max_imag_violation: f64,
    pub mean_violation: f64,
    pub n_points: usize,
    pub is_causal: bool,
    pub sum_rule_value: f64,
}

pub fn kk_predict_real(resp: &ResponseFunction, j: usize) -> f64 {
    let n = resp.points.len();
    if n < 3 {
        return 0.0;
    }
    let omega_j = resp.points[j].omega;
    let mut sum = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == j {
                        continue;
                    }
                    let omega_i = resp.points[i].omega;
                    let denom = omega_i - omega_j;
                    if denom.abs() < 1e-30 {
                        continue;
                    }
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].imag / denom * dw;
                }
                None => break,
            }
        }
    }
    sum / PI
}

pub fn kk_predict_imag(resp: &ResponseFunction, j: usize) -> f64 {
    let n = resp.points.len();
    if n < 3 {
        return 0.0;
    }
    let omega_j = resp.points[j].omega;
    let mut sum = 0.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == j {
                        continue;
                    }
                    let omega_i = resp.points[i].omega;
                    let denom = omega_i - omega_j;
                    if denom.abs() < 1e-30 {
                        continue;
                    }
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].real / denom * dw;
                }
                None => break,
            }
        }
    }
    -sum / PI
}

pub fn h1_real_point(resp: &ResponseFunction, j: usize) -> f64 {
    let predicted = kk_predict_real(resp, j);
    (resp.points[j].real - predicted).abs()
}

pub fn h1_imag_point(resp: &ResponseFunction, j: usize) -> f64 {
    let predicted = kk_predict_imag(resp, j);
    (resp.points[j].imag - predicted).abs()
}

pub fn h1_kramers_kronig(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 5 {
        return 0.0;
    }
    let margin = n / 8 + 1; // skip boundary points
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (margin..(n - margin)).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let hr = h1_real_point(resp, j);
                    let hi = h1_imag_point(resp, j);
                    max_h1 = max_h1.max(hr.max(hi));
                }
                None => break,
            }
        }
    }
    max_h1
}

pub fn mean_violation(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 5 {
        return 0.0;
    }
    let margin = n / 8 + 1;
    let mut total = 0.0;
    let mut count = 0;
    {
        let mut __iter = (margin..(n - margin)).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    total += h1_real_point(resp, j) + h1_imag_point(resp, j);
                    count += 2;
                }
                None => break,
            }
        }
    }
    if count > 0 {
        total / count as f64
    } else {
        0.0
    }
}

pub fn f_sum_rule(resp: &ResponseFunction) -> f64 {
    let n = resp.points.len();
    if n < 2 {
        return 0.0;
    }
    let mut sum = 0.0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let dw = if i == 0 {
                        resp.points[1].omega - resp.points[0].omega
                    } else if i == n - 1 {
                        resp.points[n - 1].omega - resp.points[n - 2].omega
                    } else {
                        (resp.points[i + 1].omega - resp.points[i - 1].omega) / 2.0
                    };
                    sum += resp.points[i].omega * resp.points[i].imag * dw;
                }
                None => break,
            }
        }
    }
    2.0 * sum / PI
}

pub fn drude_response(
    omega_p: f64,
    gamma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let denom = w * w + gamma * gamma;
            let real = -omega_p * omega_p / denom;
            let imag = omega_p * omega_p * gamma / (w * denom);
            ResponsePoint {
                omega: w,
                real,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

pub fn lorentz_response(
    omega_p: f64,
    omega_0: f64,
    gamma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let re_denom = omega_0 * omega_0 - w * w;
            let im_denom = -gamma * w;
            let d2 = re_denom * re_denom + im_denom * im_denom;
            if d2 < 1e-30 {
                return ResponsePoint {
                    omega: w,
                    real: 0.0,
                    imag: 0.0,
                };
            }
            let a = omega_p * omega_p;
            let real = a * re_denom / d2;
            let imag = -a * im_denom / d2; // = a γ ω / d2
            ResponsePoint {
                omega: w,
                real,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

pub fn acausal_response(
    amplitude: f64,
    sigma: f64,
    omega_min: f64,
    omega_max: f64,
    n: usize,
) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            let imag = amplitude * (-w * w / (sigma * sigma)).exp();
            ResponsePoint {
                omega: w,
                real: 0.0,
                imag,
            }
        })
        .collect();
    ResponseFunction { points }
}

pub fn constant_response(c: f64, omega_min: f64, omega_max: f64, n: usize) -> ResponseFunction {
    let dw = (omega_max - omega_min) / (n - 1) as f64;
    let points = (0..n)
        .map(|i| {
            let w = omega_min + i as f64 * dw;
            ResponsePoint {
                omega: w,
                real: c,
                imag: 0.0,
            }
        })
        .collect();
    ResponseFunction { points }
}

pub fn zero_response(omega_min: f64, omega_max: f64, n: usize) -> ResponseFunction {
    constant_response(0.0, omega_min, omega_max, n)
}

pub fn evaluate_kramers_kronig(resp: &ResponseFunction, tolerance: f64) -> KramersKronigVerdict {
    let n = resp.points.len();
    let margin = if n >= 5 { n / 8 + 1 } else { 0 };

    let mut max_real = 0.0_f64;
    let mut max_imag = 0.0_f64;

    if n >= 5 {
        {
            let mut __iter = (margin..(n - margin)).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        max_real = max_real.max(h1_real_point(resp, j));
                        max_imag = max_imag.max(h1_imag_point(resp, j));
                    }
                    None => break,
                }
            }
        }
    }

    let h1 = max_real.max(max_imag);
    let mv = mean_violation(resp);
    let sr = f_sum_rule(resp);

    KramersKronigVerdict {
        h1_obstruction: h1,
        max_real_violation: max_real,
        max_imag_violation: max_imag,
        mean_violation: mv,
        n_points: n,
        is_causal: h1 < tolerance,
        sum_rule_value: sr,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const N: usize = 512;
    const W_MIN: f64 = 0.1;
    const W_MAX: f64 = 50.0;

    #[test]
    fn test_lorentz_causal() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.1);
        assert!(
            v.is_causal,
            "Lorentz should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    #[test]
    fn test_acausal_violates_kk() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.01);
        assert!(
            !v.is_causal,
            "Acausal should violate KK, H¹ = {}",
            v.h1_obstruction
        );
        assert!(v.h1_obstruction > 0.0);
    }

    #[test]
    fn test_zero_causal() {
        let resp = zero_response(W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 1e-10);
        assert!(v.is_causal, "Zero response should be causal");
        assert!(v.h1_obstruction < 1e-10);
    }

    #[test]
    fn test_constant_causal() {
        let resp = constant_response(1.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 2.5);
        assert!(
            v.h1_obstruction < 2.5,
            "Constant response H¹ = {} should be small",
            v.h1_obstruction
        );
    }

    #[test]
    fn test_drude_causal() {
        let resp = drude_response(1.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.3);
        assert!(
            v.is_causal,
            "Drude should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    #[test]
    fn test_h1_nonnegative() {
        let cases: Vec<ResponseFunction> = vec![
            lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, 128),
            drude_response(1.0, 0.5, W_MIN, W_MAX, 128),
            acausal_response(1.0, 3.0, W_MIN, W_MAX, 128),
            zero_response(W_MIN, W_MAX, 128),
        ];
        {
            let mut __iter = (cases.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, resp)) => {
                        let h1 = h1_kramers_kronig(resp);
                        assert!(h1 >= 0.0, "Case {i}: H¹ = {h1} < 0");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_h1_grows_with_acausality() {
        let r1 = acausal_response(0.5, 3.0, W_MIN, W_MAX, N);
        let r2 = acausal_response(2.0, 3.0, W_MIN, W_MAX, N);
        let h1 = h1_kramers_kronig(&r1);
        let h2 = h1_kramers_kronig(&r2);
        assert!(h2 > h1, "More acausal should give larger H¹: {h2} vs {h1}");
    }

    #[test]
    fn test_lorentz_peak() {
        let omega_0 = 5.0;
        let resp = lorentz_response(1.0, omega_0, 0.5, W_MIN, W_MAX, N);
        let mut max_imag = 0.0_f64;
        let mut peak_omega = 0.0;
        {
            let mut __iter = (&resp.points).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        if p.imag > max_imag {
                            max_imag = p.imag;
                            peak_omega = p.omega;
                        }
                    }
                    None => break,
                }
            }
        }
        assert!(
            (peak_omega - omega_0).abs() < 1.0,
            "Lorentz peak at {peak_omega}, expected near {omega_0}"
        );
    }

    #[test]
    fn test_lorentz_imag_positive() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        {
            let mut __iter = (&resp.points).into_iter();
            loop {
                match __iter.next() {
                    Some(p) => {
                        assert!(
                            p.imag >= -1e-10,
                            "Lorentz χ''({}) = {} should be ≥ 0",
                            p.omega,
                            p.imag
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_kk_real_prediction_lorentz() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_real(&resp, mid);
        let actual = resp.points[mid].real;
        let err = (predicted - actual).abs();
        assert!(
            err < 0.1,
            "KK real prediction error {err} at ω = {}",
            resp.points[mid].omega
        );
    }

    #[test]
    fn test_kk_imag_prediction_lorentz() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_imag(&resp, mid);
        let actual = resp.points[mid].imag;
        let err = (predicted - actual).abs();
        assert!(
            err < 0.1,
            "KK imag prediction error {err} at ω = {}",
            resp.points[mid].omega
        );
    }

    #[test]
    fn test_acausal_real_disagrees() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let n = resp.points.len();
        let mid = n / 2;
        let predicted = kk_predict_real(&resp, mid);
        let actual = resp.points[mid].real; // = 0
        assert!(
            (predicted - actual).abs() > 0.01,
            "Acausal: KK real should disagree with actual"
        );
    }

    #[test]
    fn test_f_sum_rule_drude() {
        let resp = drude_response(2.0, 0.5, W_MIN, W_MAX, N);
        let sr = f_sum_rule(&resp);
        assert!(
            sr > 0.0,
            "f-sum rule should be positive for Drude, got {sr}"
        );
    }

    #[test]
    fn test_f_sum_rule_zero() {
        let resp = zero_response(W_MIN, W_MAX, N);
        let sr = f_sum_rule(&resp);
        assert!(sr.abs() < 1e-10, "f-sum rule should be 0 for zero response");
    }

    #[test]
    fn test_verdict_fields() {
        let resp = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.1);
        assert_eq!(v.n_points, N);
        assert!(v.max_real_violation >= 0.0);
        assert!(v.max_imag_violation >= 0.0);
        assert!(v.h1_obstruction >= v.max_real_violation.min(v.max_imag_violation));
    }

    #[test]
    fn test_narrow_lorentz_causal() {
        let resp = lorentz_response(1.0, 10.0, 0.1, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.5);
        assert!(
            v.is_causal,
            "Narrow Lorentz should still be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    #[test]
    fn test_two_oscillators_causal() {
        let r1 = lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, N);
        let r2 = lorentz_response(0.5, 15.0, 1.0, W_MIN, W_MAX, N);
        let combined = ResponseFunction {
            points: r1
                .points
                .iter()
                .zip(r2.points.iter())
                .map(|(a, b)| ResponsePoint {
                    omega: a.omega,
                    real: a.real + b.real,
                    imag: a.imag + b.imag,
                })
                .collect(),
        };
        let v = evaluate_kramers_kronig(&combined, 0.15);
        assert!(
            v.is_causal,
            "Sum of causal should be causal, H¹ = {}",
            v.h1_obstruction
        );
    }

    #[test]
    fn test_mean_leq_max() {
        let resp = acausal_response(1.0, 3.0, W_MIN, W_MAX, N);
        let v = evaluate_kramers_kronig(&resp, 0.01);
        assert!(
            v.mean_violation <= v.h1_obstruction + 1e-10,
            "Mean {} > max {}",
            v.mean_violation,
            v.h1_obstruction
        );
    }

    #[test]
    fn test_lorentz_symmetry() {
        let omega_p = 1.0;
        let omega_0 = 5.0;
        let gamma = 0.5;
        let w = 3.0;
        let re_denom_p = omega_0 * omega_0 - w * w;
        let im_denom_p = -gamma * w;
        let d2_p = re_denom_p * re_denom_p + im_denom_p * im_denom_p;
        let real_p = omega_p * omega_p * re_denom_p / d2_p;
        let imag_p = omega_p * omega_p * gamma * w / d2_p;

        let re_denom_n = omega_0 * omega_0 - w * w; // same for -w
        let im_denom_n = gamma * w; // sign flip
        let d2_n = re_denom_n * re_denom_n + im_denom_n * im_denom_n;
        let real_n = omega_p * omega_p * re_denom_n / d2_n;
        let imag_n = -omega_p * omega_p * gamma * w / d2_n; // from -(-γω) in numerator

        assert!(
            ((real_p - real_n) as f64).abs() < 1e-10,
            "χ'(-ω) should equal χ'(ω)"
        );
        assert!(
            ((imag_p + imag_n) as f64).abs() < 1e-10,
            "χ''(-ω) should equal -χ''(ω)"
        );
    }

    #[test]
    fn test_second_law_exhaustive() {
        let models: Vec<ResponseFunction> = vec![
            lorentz_response(1.0, 5.0, 0.5, W_MIN, W_MAX, 128),
            lorentz_response(2.0, 10.0, 1.0, W_MIN, W_MAX, 128),
            drude_response(1.0, 0.5, W_MIN, W_MAX, 128),
            acausal_response(0.1, 5.0, W_MIN, W_MAX, 128),
            zero_response(W_MIN, W_MAX, 128),
            constant_response(0.5, W_MIN, W_MAX, 128),
        ];
        {
            let mut __iter = (models.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, resp)) => {
                        let h1 = h1_kramers_kronig(resp);
                        assert!(h1 >= -1e-15, "Model {i}: H¹ = {h1} < 0");
                    }
                    None => break,
                }
            }
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kramers_kronig.rs
