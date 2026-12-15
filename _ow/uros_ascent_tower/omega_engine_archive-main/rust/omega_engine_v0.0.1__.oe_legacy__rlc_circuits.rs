
use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn real(x: f64) -> Self {
        Self { re: x, im: 0.0 }
    }

    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    pub fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }

    pub fn i() -> Self {
        Self { re: 0.0, im: 1.0 }
    }

    pub fn mag(&self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }

    pub fn mag_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn phase(&self) -> f64 {
        self.im.atan2(self.re)
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    pub fn div(&self, other: &Self) -> Self {
        let d = other.mag_sq();
        if d < 1e-300 {
            return Self::zero();
        }
        Self {
            re: (self.re * other.re + self.im * other.im) / d,
            im: (self.im * other.re - self.re * other.im) / d,
        }
    }

    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    pub fn inv(&self) -> Self {
        Self::one().div(self)
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RlcParams {
    pub r: f64,
    pub l: f64,
    pub c: f64,
}

impl RlcParams {
    pub fn new(r: f64, l: f64, c: f64) -> Self {
        debug_assert!(r >= 0.0, "Resistance must be non-negative");
        debug_assert!(l > 0.0, "Inductance must be positive");
        debug_assert!(c > 0.0, "Capacitance must be positive");
        Self { r, l, c }
    }

    pub fn is_lossless(&self) -> bool {
        self.r.abs() < 1e-15
    }

    pub fn characteristic_impedance(&self) -> f64 {
        (self.l / self.c).sqrt()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DampingClass {
    Overdamped,
    CriticallyDamped,
    Underdamped,
}

#[derive(Debug, Clone)]
pub struct RlcVerdict {
    pub h1_obstruction: f64,
    pub resonant_freq: f64,
    pub quality_factor: f64,
    pub bandwidth: f64,
    pub damping_ratio: f64,
    pub damping_class: DampingClass,
    pub peak_impedance_mag: f64,
    pub is_lossless: bool,
}

pub fn resonant_frequency(rlc: &RlcParams) -> f64 {
    1.0 / (rlc.l * rlc.c).sqrt()
}

pub fn quality_factor_series(rlc: &RlcParams) -> f64 {
    if rlc.r.abs() < 1e-15 {
        return f64::INFINITY;
    }
    let w0 = resonant_frequency(rlc);
    w0 * rlc.l / rlc.r
}

pub fn quality_factor_parallel(rlc: &RlcParams) -> f64 {
    let w0 = resonant_frequency(rlc);
    if w0 * rlc.l < 1e-15 {
        return f64::INFINITY;
    }
    rlc.r / (w0 * rlc.l)
}

pub fn damping_ratio(rlc: &RlcParams) -> f64 {
    let z0 = rlc.characteristic_impedance(); // sqrt(L/C)
    rlc.r / (2.0 * z0)
}

pub fn classify_damping(rlc: &RlcParams) -> DampingClass {
    let zeta = damping_ratio(rlc);
    const TOLERANCE: f64 = 1e-10;
    if (zeta - 1.0).abs() < TOLERANCE {
        DampingClass::CriticallyDamped
    } else if zeta > 1.0 {
        DampingClass::Overdamped
    } else {
        DampingClass::Underdamped
    }
}

pub fn bandwidth(rlc: &RlcParams) -> f64 {
    rlc.r / rlc.l
}

pub fn series_impedance(rlc: &RlcParams, omega: f64) -> Complex {
    let x_l = omega * rlc.l; // Inductive reactance
    let x_c = 1.0 / (omega * rlc.c); // Capacitive reactance (magnitude)
    Complex::new(rlc.r, x_l - x_c)
}

pub fn parallel_admittance(rlc: &RlcParams, omega: f64) -> Complex {
    let g = if rlc.r.abs() < 1e-15 {
        0.0 // R = 0 means open circuit (Y -> 0 from R branch)
    } else {
        1.0 / rlc.r // Conductance
    };
    let b_c = omega * rlc.c; // Capacitive susceptance
    let b_l = 1.0 / (omega * rlc.l); // Inductive susceptance (magnitude)
    Complex::new(g, b_c - b_l)
}

pub fn energy_per_cycle(rlc: &RlcParams, i_peak: f64) -> f64 {
    let w0 = resonant_frequency(rlc);
    if w0.abs() < 1e-15 {
        return 0.0;
    }
    PI * rlc.r * i_peak * i_peak / w0
}

pub fn lowpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    Complex::one().div(&denom)
}

pub fn highpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let numer = Complex::new(-lc_w2, 0.0); // -LCw^2 (real, negative)
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    numer.div(&denom)
}

pub fn bandpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let numer = Complex::new(0.0, rc_w); // jRCw
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    numer.div(&denom)
}

pub fn impedance_sweep(rlc: &RlcParams, omegas: &[f64]) -> Vec<(f64, Complex)> {
    let mut result = Vec::with_capacity(omegas.len());
    {
        let mut __iter = omegas.iter();
        loop {
            match __iter.next() {
                Some(&omega) => {
                    let z = series_impedance(rlc, omega);
                    result.push((omega, z));
                }
                None => break,
            }
        }
    }
    result
}

pub fn h1_rlc(rlc: &RlcParams) -> f64 {
    damping_ratio(rlc)
}

pub fn evaluate_rlc(rlc: &RlcParams) -> RlcVerdict {
    let w0 = resonant_frequency(rlc);
    let q = quality_factor_series(rlc);
    let bw = bandwidth(rlc);
    let zeta = damping_ratio(rlc);
    let damping = classify_damping(rlc);

    let z_at_resonance = series_impedance(rlc, w0);
    let peak_z_mag = z_at_resonance.mag();

    RlcVerdict {
        h1_obstruction: zeta,
        resonant_freq: w0,
        quality_factor: q,
        bandwidth: bw,
        damping_ratio: zeta,
        damping_class: damping,
        peak_impedance_mag: peak_z_mag,
        is_lossless: rlc.is_lossless(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPSILON: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() < tol
    }

    #[test]
    fn test_resonant_frequency_formula() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let w0 = resonant_frequency(&rlc);
        assert!(approx_eq(w0, 1.0, EPSILON), "w0 = {} != 1.0", w0);
    }

    #[test]
    fn test_resonant_frequency_scaling() {
        let rlc = RlcParams::new(10.0, 0.001, 0.000001);
        let w0 = resonant_frequency(&rlc);
        assert!(approx_eq(w0, 1000.0, 0.01), "w0 = {} != 1000.0", w0);
    }

    #[test]
    fn test_quality_factor_series_formula() {
        let rlc = RlcParams::new(1.0, 1.0, 1.0);
        let q = quality_factor_series(&rlc);
        assert!(approx_eq(q, 1.0, EPSILON), "Q = {} != 1.0", q);
    }

    #[test]
    fn test_quality_factor_lossless_infinite() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let q = quality_factor_series(&rlc);
        assert!(q.is_infinite() && q > 0.0, "Q should be +inf for R=0");
    }

    #[test]
    fn test_quality_factor_parallel_formula() {
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let q = quality_factor_parallel(&rlc);
        assert!(approx_eq(q, 10.0, EPSILON), "Q_parallel = {} != 10.0", q);
    }

    #[test]
    fn test_damping_underdamped() {
        let rlc = RlcParams::new(0.5, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::Underdamped);
    }

    #[test]
    fn test_damping_critically_damped() {
        let rlc = RlcParams::new(2.0, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::CriticallyDamped);
    }

    #[test]
    fn test_damping_overdamped() {
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::Overdamped);
    }

    #[test]
    fn test_impedance_at_resonance_equals_r() {
        let rlc = RlcParams::new(47.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let z = series_impedance(&rlc, w0);

        assert!(approx_eq(z.re, 47.0, 1e-6), "Z.re = {} != 47.0", z.re);
        assert!(approx_eq(z.im, 0.0, 1e-6), "Z.im = {} != 0.0", z.im);
    }

    #[test]
    fn test_impedance_magnitude_at_resonance() {
        let rlc = RlcParams::new(100.0, 0.1, 0.00001);
        let w0 = resonant_frequency(&rlc);
        let z = series_impedance(&rlc, w0);
        assert!(
            approx_eq(z.mag(), 100.0, 1e-4),
            "|Z| = {} != 100.0",
            z.mag()
        );
    }

    #[test]
    fn test_series_parallel_duality_at_resonance() {
        let rlc = RlcParams::new(100.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);

        let z_series = series_impedance(&rlc, w0);
        let y_parallel = parallel_admittance(&rlc, w0);

        assert!(approx_eq(z_series.mag(), 100.0, 1e-4));

        assert!(approx_eq(y_parallel.mag(), 0.01, 1e-6));
    }

    #[test]
    fn test_parallel_admittance_imaginary_zero_at_resonance() {
        let rlc = RlcParams::new(50.0, 0.001, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let y = parallel_admittance(&rlc, w0);
        assert!(
            approx_eq(y.im, 0.0, 1e-6),
            "Y.im = {} != 0 at resonance",
            y.im
        );
    }

    #[test]
    fn test_bandwidth_formula() {
        let rlc = RlcParams::new(100.0, 0.1, 0.0001);
        let bw = bandwidth(&rlc);
        assert!(approx_eq(bw, 1000.0, EPSILON), "BW = {} != 1000.0", bw);
    }

    #[test]
    fn test_bandwidth_q_relation() {
        let rlc = RlcParams::new(10.0, 0.1, 0.001);
        let w0 = resonant_frequency(&rlc);
        let q = quality_factor_series(&rlc);
        let bw = bandwidth(&rlc);
        assert!(
            approx_eq(bw, w0 / q, 1e-6),
            "BW = {} != w0/Q = {}",
            bw,
            w0 / q
        );
    }

    #[test]
    fn test_lowpass_dc_unity() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = lowpass_transfer(&rlc, 1e-10);
        assert!(
            approx_eq(h.mag(), 1.0, 1e-6),
            "|H_lp(0)| = {} != 1.0",
            h.mag()
        );
    }

    #[test]
    fn test_highpass_dc_zero() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = highpass_transfer(&rlc, 1e-10);
        assert!(
            approx_eq(h.mag(), 0.0, 1e-6),
            "|H_hp(0)| = {} != 0.0",
            h.mag()
        );
    }

    #[test]
    fn test_bandpass_dc_zero() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = bandpass_transfer(&rlc, 1e-10);
        assert!(
            approx_eq(h.mag(), 0.0, 1e-6),
            "|H_bp(0)| = {} != 0.0",
            h.mag()
        );
    }

    #[test]
    fn test_bandpass_resonance_unity() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let h = bandpass_transfer(&rlc, w0);
        assert!(
            approx_eq(h.mag(), 1.0, 1e-4),
            "|H_bp(w0)| = {} != 1.0",
            h.mag()
        );
    }

    #[test]
    fn test_highpass_high_freq_unity() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = highpass_transfer(&rlc, 1e6);
        assert!(
            approx_eq(h.mag(), 1.0, 0.01),
            "|H_hp(inf)| = {} != 1.0",
            h.mag()
        );
    }

    #[test]
    fn test_lowpass_high_freq_zero() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = lowpass_transfer(&rlc, 1e6);
        assert!(h.mag() < 1e-6, "|H_lp(inf)| = {} should be ~0", h.mag());
    }

    #[test]
    fn test_lossless_detection() {
        let lossless = RlcParams::new(0.0, 1.0, 1.0);
        let lossy = RlcParams::new(1.0, 1.0, 1.0);
        assert!(lossless.is_lossless());
        assert!(!lossy.is_lossless());
    }

    #[test]
    fn test_lossless_impedance_magnitude_at_resonance() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let w0 = resonant_frequency(&rlc);
        let z = series_impedance(&rlc, w0);
        assert!(
            approx_eq(z.mag(), 0.0, EPSILON),
            "|Z(w0)| = {} != 0 for lossless",
            z.mag()
        );
    }

    #[test]
    fn test_h1_zero_for_lossless() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let h1 = h1_rlc(&rlc);
        assert!(approx_eq(h1, 0.0, EPSILON), "H1 = {} != 0 for lossless", h1);
    }

    #[test]
    fn test_h1_positive_for_lossy() {
        let rlc = RlcParams::new(1.0, 1.0, 1.0);
        let h1 = h1_rlc(&rlc);
        assert!(h1 > 0.0, "H1 = {} should be > 0 for lossy circuit", h1);
    }

    #[test]
    fn test_energy_dissipation_formula() {
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let i_peak = 1.0;
        let e = energy_per_cycle(&rlc, i_peak);
        assert!(approx_eq(e, 10.0 * PI, 1e-6), "E = {} != 10*pi", e);
    }

    #[test]
    fn test_energy_zero_for_lossless() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let e = energy_per_cycle(&rlc, 1.0);
        assert!(approx_eq(e, 0.0, EPSILON), "E = {} != 0 for lossless", e);
    }

    #[test]
    fn test_verdict_fields_consistent() {
        let rlc = RlcParams::new(50.0, 0.01, 0.0001);
        let v = evaluate_rlc(&rlc);

        assert!(approx_eq(v.h1_obstruction, v.damping_ratio, EPSILON));
        assert!(approx_eq(
            v.bandwidth,
            v.resonant_freq / v.quality_factor,
            1e-4
        ));
        assert_eq!(v.is_lossless, rlc.is_lossless());
    }

    #[test]
    fn test_verdict_damping_class_matches() {
        let rlc = RlcParams::new(2.0, 1.0, 1.0); // Critical
        let v = evaluate_rlc(&rlc);
        assert_eq!(v.damping_class, DampingClass::CriticallyDamped);
    }

    #[test]
    fn test_impedance_sweep_length() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let omegas: Vec<f64> = (1..=100).map(|i| i as f64 * 10.0).collect();
        let sweep = impedance_sweep(&rlc, &omegas);
        assert_eq!(sweep.len(), 100);
    }

    #[test]
    fn test_impedance_sweep_contains_resonance() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let omegas: Vec<f64> = (1..=200).map(|i| i as f64 * 10.0).collect();
        let sweep = impedance_sweep(&rlc, &omegas);

        let min_z = sweep
            .iter()
            .map(|(_, z)| z.mag())
            .fold(f64::INFINITY, f64::min);
        assert!(min_z < 15.0, "Min |Z| = {} should be near R = 10", min_z);

        let near_res = sweep.iter().any(|(w, _)| (w - w0).abs() < 50.0);
        assert!(near_res, "Sweep should contain frequency near w0 = {}", w0);
    }

    #[test]
    fn test_complex_division() {
        let a = Complex::new(1.0, 0.0);
        let b = Complex::new(0.0, 1.0);
        let c = a.div(&b); // 1/i = -i
        assert!(approx_eq(c.re, 0.0, EPSILON));
        assert!(approx_eq(c.im, -1.0, EPSILON));
    }

    #[test]
    fn test_complex_phase() {
        let z = Complex::new(1.0, 1.0);
        let phase = z.phase();
        assert!(approx_eq(phase, PI / 4.0, EPSILON));
    }

    #[test]
    fn test_characteristic_impedance() {
        let rlc = RlcParams::new(0.0, 0.01, 0.0001);
        let z0 = rlc.characteristic_impedance();
        assert!(approx_eq(z0, 10.0, EPSILON), "Z_0 = {} != 10.0", z0);
    }

    #[test]
    fn test_damping_ratio_formula() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let zeta = damping_ratio(&rlc);
        assert!(approx_eq(zeta, 0.5, EPSILON), "zeta = {} != 0.5", zeta);
    }

    #[test]
    fn test_impedance_capacitive_below_resonance() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let w_low = w0 / 2.0;
        let z = series_impedance(&rlc, w_low);
        assert!(z.im < 0.0, "Im(Z) = {} should be < 0 below resonance", z.im);
    }

    #[test]
    fn test_impedance_inductive_above_resonance() {
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let w_high = w0 * 2.0;
        let z = series_impedance(&rlc, w_high);
        assert!(z.im > 0.0, "Im(Z) = {} should be > 0 above resonance", z.im);
    }

    #[test]
    fn test_q_inverse_r_relation() {
        let rlc1 = RlcParams::new(100.0, 0.01, 0.0001);
        let rlc2 = RlcParams::new(10.0, 0.01, 0.0001);
        let q1 = quality_factor_series(&rlc1);
        let q2 = quality_factor_series(&rlc2);
        assert!(
            q2 > q1,
            "Lower R should give higher Q: Q1={}, Q2={}",
            q1,
            q2
        );
    }

    #[test]
    fn test_critical_damping_verdict() {
        let rlc = RlcParams::new(20.0, 0.01, 0.0001);
        let v = evaluate_rlc(&rlc);

        assert!(
            approx_eq(v.damping_ratio, 1.0, 1e-6),
            "zeta = {} != 1.0",
            v.damping_ratio
        );
        assert_eq!(v.damping_class, DampingClass::CriticallyDamped);
        assert!(
            approx_eq(v.h1_obstruction, 1.0, 1e-6),
            "H1 = {} != 1.0 at critical damping",
            v.h1_obstruction
        );
    }
}
