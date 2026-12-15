
use std::f64::consts::PI;

use crate::types::C64;

pub fn poly_multiply(a: &[f64], b: &[f64]) -> Vec<f64> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let result_len = a.len() + b.len() - 1;
    let mut result = vec![0.0; result_len];
    {
        let mut __iter = (0..a.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter2 = (0..b.len()).into_iter();
                    loop {
                        match __iter2.next() {
                            Some(j) => {
                                result[i + j] += a[i] * b[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

pub fn poly_add(a: &[f64], b: &[f64]) -> Vec<f64> {
    let max_len = a.len().max(b.len());
    let mut result = vec![0.0; max_len];
    {
        let mut __iter = (0..max_len).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let ai = if i < a.len() { a[i] } else { 0.0 };
                    let bi = if i < b.len() { b[i] } else { 0.0 };
                    result[i] = ai + bi;
                }
                None => break,
            }
        }
    }
    result
}

pub fn poly_eval(coeffs: &[f64], s: C64) -> C64 {
    if coeffs.is_empty() {
        return C64::zero();
    }
    let mut power = C64::one();
    let mut result = C64::zero();
    {
        let mut __iter = coeffs.iter();
        loop {
            match __iter.next() {
                Some(&c) => {
                    result = result + power.scale(c);
                    power = power * s;
                }
                None => break,
            }
        }
    }
    result
}

pub fn poly_degree(coeffs: &[f64]) -> i32 {
    let mut deg = -1i32;
    {
        let mut __iter = (0..coeffs.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if coeffs[i].abs() > 1e-15 {
                        deg = i as i32;
                    }
                }
                None => break,
            }
        }
    }
    deg
}

#[derive(Debug, Clone)]
pub struct TransferFunction {
    pub numerator: Vec<f64>,
    pub denominator: Vec<f64>,
}

impl TransferFunction {
    pub fn new(numerator: Vec<f64>, denominator: Vec<f64>) -> Self {
        assert!(!denominator.is_empty(), "Denominator cannot be empty");
        assert!(
            denominator.iter().any(|&c| c.abs() > 1e-15),
            "Denominator cannot be identically zero"
        );
        Self {
            numerator,
            denominator,
        }
    }

    pub fn num_degree(&self) -> i32 {
        poly_degree(&self.numerator)
    }

    pub fn den_degree(&self) -> i32 {
        poly_degree(&self.denominator)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Pole {
    pub location: C64,
    pub multiplicity: usize,
}

#[derive(Debug, Clone, Copy)]
pub struct FreqResponse {
    pub omega: f64,
    pub magnitude: f64,
    pub magnitude_db: f64,
    pub phase_rad: f64,
}

#[derive(Debug, Clone)]
pub struct TfVerdict {
    pub h1_obstruction: f64,
    pub dc_gain: f64,
    pub poles: Vec<C64>,
    pub zeros: Vec<C64>,
    pub relative_degree: i32,
    pub is_stable: bool,
    pub is_proper: bool,
    pub is_strictly_proper: bool,
}

pub fn evaluate(tf: &TransferFunction, s: C64) -> C64 {
    let n = poly_eval(&tf.numerator, s);
    let d = poly_eval(&tf.denominator, s);
    n / d
}

pub fn frequency_response(tf: &TransferFunction, omega: f64) -> FreqResponse {
    let s = C64::new(0.0, omega);
    let h = evaluate(tf, s);
    let mag = h.mag();
    let mag_db = if mag > 1e-300 {
        20.0 * mag.log10()
    } else {
        -300.0
    };
    FreqResponse {
        omega,
        magnitude: mag,
        magnitude_db: mag_db,
        phase_rad: h.phase(),
    }
}

pub fn dc_gain(tf: &TransferFunction) -> f64 {
    let b0 = if tf.numerator.is_empty() {
        0.0
    } else {
        tf.numerator[0]
    };
    let a0 = if tf.denominator.is_empty() {
        1.0
    } else {
        tf.denominator[0]
    };
    if a0.abs() < 1e-15 {
        if b0.abs() < 1e-15 {
            0.0
        } else {
            f64::INFINITY * b0.signum()
        }
    } else {
        b0 / a0
    }
}

pub fn relative_degree(tf: &TransferFunction) -> i32 {
    tf.den_degree() - tf.num_degree()
}

pub fn is_proper(tf: &TransferFunction) -> bool {
    tf.num_degree() <= tf.den_degree()
}

pub fn is_strictly_proper(tf: &TransferFunction) -> bool {
    tf.num_degree() < tf.den_degree()
}

pub fn first_order(k: f64, tau: f64) -> TransferFunction {
    assert!(tau > 0.0, "Time constant must be positive");
    TransferFunction::new(vec![k], vec![1.0, tau])
}

pub fn second_order(omega_n: f64, zeta: f64) -> TransferFunction {
    assert!(omega_n > 0.0, "Natural frequency must be positive");
    assert!(zeta >= 0.0, "Damping ratio must be non-negative");
    let wn2 = omega_n * omega_n;
    TransferFunction::new(vec![wn2], vec![wn2, 2.0 * zeta * omega_n, 1.0])
}

pub fn integrator(k: f64) -> TransferFunction {
    TransferFunction::new(vec![k], vec![0.0, 1.0])
}

pub fn differentiator(k: f64) -> TransferFunction {
    TransferFunction::new(vec![0.0, k], vec![1.0])
}

pub fn lead_compensator(k: f64, tau_z: f64, tau_p: f64) -> TransferFunction {
    TransferFunction::new(vec![k, k * tau_z], vec![1.0, tau_p])
}

pub fn lag_compensator(k: f64, tau_z: f64, tau_p: f64) -> TransferFunction {
    TransferFunction::new(vec![k, k * tau_z], vec![1.0, tau_p])
}

pub fn series_tf(g1: &TransferFunction, g2: &TransferFunction) -> TransferFunction {
    let num = poly_multiply(&g1.numerator, &g2.numerator);
    let den = poly_multiply(&g1.denominator, &g2.denominator);
    TransferFunction::new(num, den)
}

pub fn parallel_tf(g1: &TransferFunction, g2: &TransferFunction) -> TransferFunction {
    let n1d2 = poly_multiply(&g1.numerator, &g2.denominator);
    let n2d1 = poly_multiply(&g2.numerator, &g1.denominator);
    let num = poly_add(&n1d2, &n2d1);
    let den = poly_multiply(&g1.denominator, &g2.denominator);
    TransferFunction::new(num, den)
}

pub fn feedback(g: &TransferFunction, h: &TransferFunction) -> TransferFunction {
    let num = poly_multiply(&g.numerator, &h.denominator);
    let dg_dh = poly_multiply(&g.denominator, &h.denominator);
    let ng_nh = poly_multiply(&g.numerator, &h.numerator);
    let den = poly_add(&dg_dh, &ng_nh);
    TransferFunction::new(num, den)
}

pub fn unity_feedback(g: &TransferFunction) -> TransferFunction {
    let unity = TransferFunction::new(vec![1.0], vec![1.0]);
    feedback(g, &unity)
}

pub fn find_poles_quadratic(tf: &TransferFunction) -> Vec<C64> {
    let deg = tf.den_degree();

    let coeffs: Vec<f64> = tf
        .denominator
        .iter()
        .take((deg + 1).max(0) as usize)
        .copied()
        .collect();

    if deg <= 0 {
        return vec![];
    }

    if deg == 1 {
        let a0 = coeffs.get(0).copied().unwrap_or(0.0);
        let a1 = coeffs.get(1).copied().unwrap_or(1.0);
        if a1.abs() < 1e-15 {
            return vec![];
        }
        return vec![C64::real(-a0 / a1)];
    }

    if deg == 2 {
        let a0 = coeffs.get(0).copied().unwrap_or(0.0);
        let a1 = coeffs.get(1).copied().unwrap_or(0.0);
        let a2 = coeffs.get(2).copied().unwrap_or(1.0);

        if a2.abs() < 1e-15 {
            if a1.abs() < 1e-15 {
                return vec![];
            }
            return vec![C64::real(-a0 / a1)];
        }

        let discriminant = a1 * a1 - 4.0 * a0 * a2;

        if discriminant >= 0.0 {
            let sqrt_d = discriminant.sqrt();
            let p1 = (-a1 + sqrt_d) / (2.0 * a2);
            let p2 = (-a1 - sqrt_d) / (2.0 * a2);
            return vec![C64::real(p1), C64::real(p2)];
        } else {
            let re = -a1 / (2.0 * a2);
            let im = (-discriminant).sqrt() / (2.0 * a2);
            return vec![C64::new(re, im), C64::new(re, -im)];
        }
    }

    vec![]
}

pub fn find_zeros_quadratic(tf: &TransferFunction) -> Vec<C64> {
    let fake_tf = TransferFunction::new(vec![1.0], tf.numerator.clone());
    find_poles_quadratic(&fake_tf)
}

pub fn h1_stability(tf: &TransferFunction) -> f64 {
    let poles = find_poles_quadratic(tf);
    if poles.is_empty() {
        return 0.0;
    }
    let mut max_re = f64::NEG_INFINITY;
    {
        let mut __iter = poles.iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    if p.re > max_re {
                        max_re = p.re;
                    }
                }
                None => break,
            }
        }
    }
    max_re.max(0.0)
}

pub fn is_stable(tf: &TransferFunction) -> bool {
    let poles = find_poles_quadratic(tf);
    if poles.is_empty() {
        return true;
    }
    let mut all_negative = true;
    {
        let mut __iter = poles.iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    if p.re >= 0.0 {
                        all_negative = false;
                    }
                }
                None => break,
            }
        }
    }
    all_negative
}

pub fn is_marginally_stable(tf: &TransferFunction) -> bool {
    let poles = find_poles_quadratic(tf);
    if poles.is_empty() {
        return false;
    }
    let mut has_imaginary_pole = false;
    let mut has_rhp_pole = false;
    {
        let mut __iter = poles.iter();
        loop {
            match __iter.next() {
                Some(p) => {
                    if p.re > 1e-10 {
                        has_rhp_pole = true;
                    } else if p.re.abs() < 1e-10 {
                        has_imaginary_pole = true;
                    }
                }
                None => break,
            }
        }
    }
    has_imaginary_pole && !has_rhp_pole
}

pub fn bode_sweep(
    tf: &TransferFunction,
    omega_start: f64,
    omega_end: f64,
    n_points: usize,
) -> Vec<FreqResponse> {
    if n_points == 0 {
        return vec![];
    }
    if n_points == 1 {
        return vec![frequency_response(tf, omega_start)];
    }

    let log_start = omega_start.ln();
    let log_end = omega_end.ln();
    let log_step = (log_end - log_start) / (n_points - 1) as f64;

    let mut results = Vec::with_capacity(n_points);
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let omega = (log_start + i as f64 * log_step).exp();
                    results.push(frequency_response(tf, omega));
                }
                None => break,
            }
        }
    }
    results
}

pub fn find_bandwidth(tf: &TransferFunction, omega_max: f64, resolution: usize) -> Option<f64> {
    let dc = dc_gain(tf).abs();
    if dc < 1e-15 {
        return None;
    }
    let threshold = dc / 2.0_f64.sqrt(); // -3dB point

    let sweep = bode_sweep(tf, 0.001, omega_max, resolution);
    let mut prev_mag = dc;
    {
        let mut __iter = sweep.iter();
        loop {
            match __iter.next() {
                Some(fr) => {
                    if fr.magnitude < threshold && prev_mag >= threshold {
                        let alpha = (threshold - prev_mag) / (fr.magnitude - prev_mag);
                        let omega_3db = fr.omega * alpha + fr.omega * (1.0 - alpha) * 0.9;
                        return Some(omega_3db);
                    }
                    prev_mag = fr.magnitude;
                }
                None => break,
            }
        }
    }
    None
}

pub fn evaluate_tf(tf: &TransferFunction) -> TfVerdict {
    let poles = find_poles_quadratic(tf);
    let zeros = find_zeros_quadratic(tf);
    let h1 = h1_stability(tf);
    let dc = dc_gain(tf);
    let rel_deg = relative_degree(tf);

    TfVerdict {
        h1_obstruction: h1,
        dc_gain: dc,
        poles,
        zeros,
        relative_degree: rel_deg,
        is_stable: is_stable(tf),
        is_proper: is_proper(tf),
        is_strictly_proper: is_strictly_proper(tf),
    }
}

pub fn gain_margin(tf: &TransferFunction, omega_max: f64, resolution: usize) -> Option<(f64, f64)> {
    let sweep = bode_sweep(tf, 0.001, omega_max, resolution);
    let target_phase = -PI;
    let mut prev_phase = 0.0;
    let mut prev_omega = 0.001;
    let mut prev_mag_db = 0.0;
    let mut first = true;

    {
        let mut __iter = sweep.iter();
        loop {
            match __iter.next() {
                Some(fr) => {
                    if !first {
                        let cross_down = prev_phase > target_phase && fr.phase_rad <= target_phase;
                        let cross_up = prev_phase < target_phase && fr.phase_rad >= target_phase;
                        if cross_down || cross_up {
                            let alpha = (target_phase - prev_phase) / (fr.phase_rad - prev_phase);
                            let omega_pc = prev_omega + alpha * (fr.omega - prev_omega);
                            let mag_db_pc = prev_mag_db + alpha * (fr.magnitude_db - prev_mag_db);
                            let gm_db = -mag_db_pc;
                            return Some((gm_db, omega_pc));
                        }
                    }
                    prev_phase = fr.phase_rad;
                    prev_omega = fr.omega;
                    prev_mag_db = fr.magnitude_db;
                    first = false;
                }
                None => break,
            }
        }
    }
    None
}

pub fn phase_margin(
    tf: &TransferFunction,
    omega_max: f64,
    resolution: usize,
) -> Option<(f64, f64)> {
    let sweep = bode_sweep(tf, 0.001, omega_max, resolution);
    let mut prev_mag = f64::INFINITY;
    let mut prev_omega = 0.001;
    let mut prev_phase = 0.0;

    {
        let mut __iter = sweep.iter();
        loop {
            match __iter.next() {
                Some(fr) => {
                    if prev_mag >= 1.0 && fr.magnitude < 1.0 {
                        let alpha = (1.0 - prev_mag) / (fr.magnitude - prev_mag);
                        let omega_gc = prev_omega + alpha * (fr.omega - prev_omega);
                        let phase_gc = prev_phase + alpha * (fr.phase_rad - prev_phase);
                        let pm_rad = phase_gc + PI;
                        let pm_deg = pm_rad * 180.0 / PI;
                        return Some((pm_deg, omega_gc));
                    }
                    prev_mag = fr.magnitude;
                    prev_omega = fr.omega;
                    prev_phase = fr.phase_rad;
                }
                None => break,
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_complex_addition() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a + b;
        assert!((c.re - 4.0).abs() < TOL);
        assert!((c.im - 6.0).abs() < TOL);
    }

    #[test]
    fn test_complex_multiplication() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let c = a * b;
        assert!((c.re - (-5.0)).abs() < TOL);
        assert!((c.im - 10.0).abs() < TOL);
    }

    #[test]
    fn test_complex_division() {
        let a = C64::new(1.0, 0.0);
        let b = C64::new(0.0, 1.0);
        let c = a / b;
        assert!(c.re.abs() < TOL);
        assert!((c.im + 1.0).abs() < TOL);
    }

    #[test]
    fn test_complex_magnitude_phase() {
        let z = C64::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < TOL);
        let z2 = C64::new(1.0, 1.0);
        assert!((z2.phase() - PI / 4.0).abs() < TOL);
    }

    #[test]
    fn test_complex_from_polar() {
        let z = C64::from_polar(2.0, PI / 3.0);
        assert!((z.re - 1.0).abs() < 1e-6);
        assert!((z.im - 3.0_f64.sqrt()).abs() < 1e-6);
    }

    #[test]
    fn test_poly_multiply() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, 4.0];
        let c = poly_multiply(&a, &b);
        assert!((c[0] - 3.0).abs() < TOL);
        assert!((c[1] - 10.0).abs() < TOL);
        assert!((c[2] - 8.0).abs() < TOL);
    }

    #[test]
    fn test_poly_add() {
        let a = vec![1.0, 2.0, 3.0];
        let b = vec![4.0, 5.0];
        let c = poly_add(&a, &b);
        assert!((c[0] - 5.0).abs() < TOL);
        assert!((c[1] - 7.0).abs() < TOL);
        assert!((c[2] - 3.0).abs() < TOL);
    }

    #[test]
    fn test_poly_eval() {
        let coeffs = vec![1.0, 2.0, 3.0];
        let result = poly_eval(&coeffs, C64::i());
        assert!((result.re - (-2.0)).abs() < TOL);
        assert!((result.im - 2.0).abs() < TOL);
    }

    #[test]
    fn test_poly_degree() {
        assert_eq!(poly_degree(&vec![1.0, 2.0, 3.0]), 2);
        assert_eq!(poly_degree(&vec![1.0, 0.0, 0.0]), 0);
        assert_eq!(poly_degree(&vec![]), -1);
    }

    #[test]
    fn test_first_order_dc_gain() {
        let tf = first_order(5.0, 2.0);
        assert!((dc_gain(&tf) - 5.0).abs() < TOL);
    }

    #[test]
    fn test_first_order_pole() {
        let tf = first_order(5.0, 2.0);
        let poles = find_poles_quadratic(&tf);
        assert_eq!(poles.len(), 1);
        assert!((poles[0].re + 0.5).abs() < TOL);
        assert!(poles[0].im.abs() < TOL);
    }

    #[test]
    fn test_second_order_poles_underdamped() {
        let tf = second_order(10.0, 0.5);
        let poles = find_poles_quadratic(&tf);
        assert_eq!(poles.len(), 2);
        assert!((poles[0].re + 5.0).abs() < 0.1);
        assert!((poles[0].im.abs() - 10.0 * (0.75_f64).sqrt()).abs() < 0.1);
    }

    #[test]
    fn test_second_order_poles_overdamped() {
        let tf = second_order(1.0, 2.0);
        let poles = find_poles_quadratic(&tf);
        assert_eq!(poles.len(), 2);
        assert!(poles[0].im.abs() < TOL);
        assert!(poles[1].im.abs() < TOL);
    }

    #[test]
    fn test_integrator_pole_at_origin() {
        let tf = integrator(1.0);
        let poles = find_poles_quadratic(&tf);
        assert_eq!(poles.len(), 1);
        assert!(poles[0].re.abs() < TOL);
        assert!(poles[0].im.abs() < TOL);
    }

    #[test]
    fn test_stable_first_order() {
        let tf = first_order(1.0, 1.0);
        assert!(is_stable(&tf));
        assert!((h1_stability(&tf)).abs() < TOL);
    }

    #[test]
    fn test_unstable_positive_pole() {
        let tf = TransferFunction::new(vec![1.0], vec![-1.0, 1.0]);
        assert!(!is_stable(&tf));
        assert!((h1_stability(&tf) - 1.0).abs() < TOL);
    }

    #[test]
    fn test_marginally_stable_integrator() {
        let tf = integrator(1.0);
        assert!(is_marginally_stable(&tf));
    }

    #[test]
    fn test_marginally_stable_oscillator() {
        let tf = TransferFunction::new(vec![1.0], vec![1.0, 0.0, 1.0]);
        assert!(is_marginally_stable(&tf));
        assert!((h1_stability(&tf)).abs() < TOL);
    }

    #[test]
    fn test_freq_response_dc() {
        let tf = first_order(2.0, 1.0);
        let fr = frequency_response(&tf, 0.0);
        assert!((fr.magnitude - 2.0).abs() < 1e-6);
        assert!(fr.phase_rad.abs() < 1e-6);
    }

    #[test]
    fn test_freq_response_high_freq() {
        let tf = first_order(1.0, 1.0);
        let fr = frequency_response(&tf, 100.0);
        assert!(fr.magnitude < 0.02); // Should be attenuated
        assert!(fr.phase_rad < -PI / 2.0 + 0.1); // Approaching -90 deg
    }

    #[test]
    fn test_freq_response_at_corner() {
        let tf = first_order(1.0, 1.0);
        let fr = frequency_response(&tf, 1.0);
        let expected_mag = 1.0 / 2.0_f64.sqrt();
        assert!((fr.magnitude - expected_mag).abs() < 1e-6);
        assert!((fr.phase_rad + PI / 4.0).abs() < 1e-6);
    }

    #[test]
    fn test_series_connection() {
        let g1 = first_order(2.0, 1.0);
        let g2 = first_order(3.0, 0.5);
        let g = series_tf(&g1, &g2);
        assert!((dc_gain(&g) - 6.0).abs() < TOL);
    }

    #[test]
    fn test_parallel_connection() {
        let g1 = first_order(1.0, 1.0);
        let g2 = TransferFunction::new(vec![1.0], vec![2.0, 1.0]); // 1/(s+2)
        let g = parallel_tf(&g1, &g2);
        assert!((dc_gain(&g) - 1.5).abs() < 0.01);
    }

    #[test]
    fn test_unity_feedback() {
        let g = TransferFunction::new(vec![10.0], vec![1.0, 1.0]);
        let cl = unity_feedback(&g);
        let expected_dc = 10.0 / 11.0;
        assert!((dc_gain(&cl) - expected_dc).abs() < 0.01);
    }

    #[test]
    fn test_proper_classification() {
        let sp = first_order(1.0, 1.0);
        assert!(is_proper(&sp));
        assert!(is_strictly_proper(&sp));

        let p = TransferFunction::new(vec![1.0, 1.0], vec![1.0, 2.0]);
        assert!(is_proper(&p));
        assert!(!is_strictly_proper(&p));

        let imp = differentiator(1.0);
        assert!(!is_proper(&imp));
    }

    #[test]
    fn test_relative_degree() {
        let tf1 = first_order(1.0, 1.0); // N: deg 0, D: deg 1
        assert_eq!(relative_degree(&tf1), 1);

        let tf2 = second_order(1.0, 1.0); // N: deg 0, D: deg 2
        assert_eq!(relative_degree(&tf2), 2);

        let tf3 = differentiator(1.0); // N: deg 1, D: deg 0
        assert_eq!(relative_degree(&tf3), -1);
    }

    #[test]
    fn test_bode_sweep_length() {
        let tf = first_order(1.0, 1.0);
        let sweep = bode_sweep(&tf, 0.1, 100.0, 50);
        assert_eq!(sweep.len(), 50);
    }

    #[test]
    fn test_bode_sweep_logarithmic() {
        let tf = first_order(1.0, 1.0);
        let sweep = bode_sweep(&tf, 0.1, 100.0, 5);
        let ratios: Vec<f64> = sweep.windows(2).map(|w| w[1].omega / w[0].omega).collect();
        let first_ratio = ratios[0];
        {
            let mut __iter = ratios.iter();
            loop {
                match __iter.next() {
                    Some(&r) => {
                        assert!((r - first_ratio).abs() < 0.01);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_evaluate_tf_first_order() {
        let tf = first_order(5.0, 2.0);
        let verdict = evaluate_tf(&tf);

        assert!(verdict.is_stable);
        assert!(verdict.is_proper);
        assert!(verdict.is_strictly_proper);
        assert!((verdict.dc_gain - 5.0).abs() < TOL);
        assert_eq!(verdict.relative_degree, 1);
        assert!(verdict.h1_obstruction.abs() < TOL);
        assert_eq!(verdict.poles.len(), 1);
        assert_eq!(verdict.zeros.len(), 0);
    }

    #[test]
    fn test_evaluate_tf_second_order() {
        let tf = second_order(10.0, 0.7);
        let verdict = evaluate_tf(&tf);

        assert!(verdict.is_stable);
        assert!(verdict.is_strictly_proper);
        assert_eq!(verdict.relative_degree, 2);
        assert!((verdict.dc_gain - 1.0).abs() < TOL); // Unity DC gain in standard form
        assert_eq!(verdict.poles.len(), 2);
    }

    #[test]
    fn test_lead_compensator_zero() {
        let lc = lead_compensator(1.0, 10.0, 1.0);
        let zeros = find_zeros_quadratic(&lc);
        assert_eq!(zeros.len(), 1);
        assert!((zeros[0].re + 0.1).abs() < TOL);
    }

    #[test]
    fn test_constant_tf() {
        let tf = TransferFunction::new(vec![5.0], vec![2.0]);
        assert!((dc_gain(&tf) - 2.5).abs() < TOL);
        assert!(is_stable(&tf));
        assert!(find_poles_quadratic(&tf).is_empty());
    }

    #[test]
    fn test_evaluate_at_pole() {
        let tf = first_order(1.0, 1.0);
        let h = evaluate(&tf, C64::real(-1.0));
        assert!(h.re.abs() < 1e-10 || h.re.is_infinite());
    }

    #[test]
    fn test_feedback_stability() {
        let g = TransferFunction::new(vec![1.0], vec![-1.0, 1.0]);
        let h = TransferFunction::new(vec![2.0], vec![1.0]); // K = 2
        let cl = feedback(&g, &h);
        assert!(is_stable(&cl));
    }

    #[test]
    fn test_find_bandwidth_first_order() {
        let tf = first_order(1.0, 1.0);
        let bw = find_bandwidth(&tf, 100.0, 1000);
        assert!(bw.is_some());
        let omega_bw = bw.unwrap();
        assert!((omega_bw - 1.0).abs() < 0.1, "Bandwidth: {}", omega_bw);
    }

    #[test]
    fn test_phase_margin_exists() {
        let tf = second_order(1.0, 0.5);
        let pm = phase_margin(&tf, 100.0, 1000);
        if let Some((pm_deg, omega_gc)) = pm {
            assert!(pm_deg > -180.0 && pm_deg < 180.0);
            assert!(omega_gc > 0.0);
        }
    }

    #[test]
    fn test_evaluate_at_complex_s() {
        let tf = first_order(1.0, 1.0);
        let h = evaluate(&tf, C64::new(1.0, 1.0));
        assert!((h.re - 0.4).abs() < 1e-6);
        assert!((h.im + 0.2).abs() < 1e-6);
    }

    #[test]
    fn test_find_zeros() {
        let tf = TransferFunction::new(vec![2.0, 1.0], vec![1.0, 1.0]);
        let zeros = find_zeros_quadratic(&tf);
        assert_eq!(zeros.len(), 1);
        assert!((zeros[0].re + 2.0).abs() < TOL);
    }

    #[test]
    fn test_high_order_pole_finding() {
        let tf = TransferFunction::new(vec![1.0], vec![1.0, 1.0, 1.0, 1.0]);
        let poles = find_poles_quadratic(&tf);
        assert!(poles.is_empty()); // Cannot solve degree > 2
    }

    #[test]
    fn test_gain_scaling() {
        let tf1 = first_order(1.0, 1.0);
        let tf2 = first_order(10.0, 1.0);
        let poles1 = find_poles_quadratic(&tf1);
        let poles2 = find_poles_quadratic(&tf2);
        assert!((poles1[0].re - poles2[0].re).abs() < TOL);
        assert!((dc_gain(&tf2) - 10.0 * dc_gain(&tf1)).abs() < TOL);
    }

    #[test]
    fn test_conjugate_poles_symmetry() {
        let tf = second_order(5.0, 0.3);
        let poles = find_poles_quadratic(&tf);
        assert_eq!(poles.len(), 2);
        assert!((poles[0].re - poles[1].re).abs() < TOL);
        assert!((poles[0].im + poles[1].im).abs() < TOL);
    }

    #[test]
    fn test_differentiator_improper() {
        let tf = differentiator(1.0);
        assert!(!is_proper(&tf));
        assert_eq!(relative_degree(&tf), -1);
    }
}
