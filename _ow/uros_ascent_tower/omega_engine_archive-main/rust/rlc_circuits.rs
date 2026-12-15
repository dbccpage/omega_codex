// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__rlc_circuits.rs bytes=31903 sha256=2ee308e5ce304dca2e7ec5f7fbd651d37dc9a40501b3e96d4ccbb7e1572ee04a
//! # L055_3 -- Impedance Network Functor (RLC Circuits)
//!
//! ```yaml
//! title: RLC Circuit Impedance Functor
//! lambda: 55_3
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: classical_electrodynamics
//! substrate: Rust
//! ```
//!
//! Models RLC circuits as damped oscillator sheaves in the frequency domain.
//! The impedance network functor maps circuit topology to frequency-dependent
//! complex impedance sections over the base space of angular frequencies.
//!
//! ## Physical Content
//!
//! ### Series RLC Resonance
//!
//! Impedance: Z(w) = R + j(wL - 1/(wC))
//!
//! - Resonance at w_0 = 1/sqrt(LC), where Im(Z) = 0
//! - At resonance: Z(w_0) = R (purely resistive)
//! - Quality factor: Q = w_0 L / R = 1 / (R sqrt(C/L))
//! - Bandwidth: BW = w_0 / Q = R / L
//!
//! ### Parallel RLC Resonance
//!
//! Admittance: Y(w) = 1/R + j(wC - 1/(wL))
//!
//! - Resonance at w_0 = 1/sqrt(LC) (same frequency)
//! - At resonance: Y(w_0) = 1/R (minimum admittance = maximum impedance)
//! - Parallel Q: Q_parallel = R sqrt(C/L) = R / (w_0 L)
//!
//! ### Damping Classification (Series RLC)
//!
//! The characteristic equation s^2 + (R/L)s + 1/(LC) = 0 yields:
//!
//! - Damping ratio: zeta = R / (2 sqrt(L/C)) = R / (2 w_0 L)
//! - Overdamped: R > 2 sqrt(L/C) => zeta > 1, two real poles
//! - Critically damped: R = 2 sqrt(L/C) => zeta = 1, repeated real pole
//! - Underdamped: R < 2 sqrt(L/C) => zeta < 1, complex conjugate poles
//!
//! ### Transfer Functions (Voltage Divider Configurations)
//!
//! With V_in across series RLC and V_out across capacitor C:
//!
//! - Low-pass:  H_lp(s) = 1 / (LCs^2 + RCs + 1)
//! - High-pass: H_hp(s) = LCs^2 / (LCs^2 + RCs + 1)  (V_out across L)
//! - Band-pass: H_bp(s) = RCs / (LCs^2 + RCs + 1)    (V_out across R)
//!
//! ## H^1 Obstruction
//!
//! The H^1 obstruction measures departure from the lossless (R = 0) ideal:
//!
//! - H^1 = 0: Lossless LC oscillator, energy perfectly conserved, Q = infinity
//! - H^1 > 0: Dissipative (R > 0), energy loss per cycle = 2 pi E / Q
//!
//! The obstruction is precisely the damping ratio zeta. At zeta = 0, the
//! system is a pure harmonic oscillator; increasing zeta introduces
//! irreversible energy dissipation into the ambient thermal bath.
//!
//! ## Tower Bridges
//!
//! - down -> L008 (Fourier Transform): frequency-domain decomposition
//! - peer -> impedance_network.rs: general network topology
//! - peer -> L053 (Kramers-Kronig): causality of frequency response
//! - up -> L010_1 (Transfer Function): system-level abstraction

use std::f64::consts::PI;

// ============================================================================
// 1. Complex Arithmetic (Minimal -- no external crate dependency)
// ============================================================================

/// Complex number z = re + i * im.
/// Minimal implementation for frequency-domain impedance calculations.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    /// Create a new complex number.
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    /// Create a purely real complex number.
    pub fn real(x: f64) -> Self {
        Self { re: x, im: 0.0 }
    }

    /// Complex zero.
    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    /// Complex one.
    pub fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }

    /// Imaginary unit i.
    pub fn i() -> Self {
        Self { re: 0.0, im: 1.0 }
    }

    /// Magnitude |z| = sqrt(re^2 + im^2).
    pub fn mag(&self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }

    /// Squared magnitude |z|^2 = re^2 + im^2.
    pub fn mag_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Phase angle in radians: arg(z) = atan2(im, re).
    pub fn phase(&self) -> f64 {
        self.im.atan2(self.re)
    }

    /// Complex conjugate: conj(a + bi) = a - bi.
    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    /// Complex addition.
    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    /// Complex subtraction.
    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    /// Complex multiplication.
    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    /// Complex division.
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

    /// Scalar multiplication.
    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Multiplicative inverse: 1/z.
    pub fn inv(&self) -> Self {
        Self::one().div(self)
    }
}

// ============================================================================
// 2. RLC Circuit Parameters
// ============================================================================

/// Parameters defining an RLC circuit.
///
/// - R: Resistance in ohms (Omega)
/// - L: Inductance in henries (H)
/// - C: Capacitance in farads (F)
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RlcParams {
    /// Resistance R (Ohms). Must be >= 0.
    pub r: f64,
    /// Inductance L (Henries). Must be > 0.
    pub l: f64,
    /// Capacitance C (Farads). Must be > 0.
    pub c: f64,
}

impl RlcParams {
    /// Create new RLC parameters with validation.
    pub fn new(r: f64, l: f64, c: f64) -> Self {
        debug_assert!(r >= 0.0, "Resistance must be non-negative");
        debug_assert!(l > 0.0, "Inductance must be positive");
        debug_assert!(c > 0.0, "Capacitance must be positive");
        Self { r, l, c }
    }

    /// Check if the circuit is lossless (R = 0).
    pub fn is_lossless(&self) -> bool {
        self.r.abs() < 1e-15
    }

    /// Characteristic impedance Z_0 = sqrt(L/C).
    pub fn characteristic_impedance(&self) -> f64 {
        (self.l / self.c).sqrt()
    }
}

// ============================================================================
// 3. Damping Classification
// ============================================================================

/// Classification of RLC circuit damping behavior.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DampingClass {
    /// zeta > 1: Two distinct real poles, no oscillation.
    Overdamped,
    /// zeta = 1: Repeated real pole, fastest non-oscillatory decay.
    CriticallyDamped,
    /// zeta < 1: Complex conjugate poles, damped oscillation.
    Underdamped,
}

// ============================================================================
// 4. RLC Verdict Structure
// ============================================================================

/// Complete analysis verdict for an RLC circuit.
#[derive(Debug, Clone)]
pub struct RlcVerdict {
    /// H^1 obstruction: damping ratio zeta (0 = lossless, 1 = critically damped).
    pub h1_obstruction: f64,
    /// Resonant angular frequency w_0 = 1/sqrt(LC) (rad/s).
    pub resonant_freq: f64,
    /// Quality factor Q = w_0 L / R (series) or R / (w_0 L) (parallel).
    pub quality_factor: f64,
    /// 3dB bandwidth BW = w_0 / Q = R / L (rad/s).
    pub bandwidth: f64,
    /// Damping ratio zeta = R / (2 sqrt(L/C)).
    pub damping_ratio: f64,
    /// Damping classification.
    pub damping_class: DampingClass,
    /// Peak impedance magnitude at resonance (= R for series RLC).
    pub peak_impedance_mag: f64,
    /// True if R = 0 (lossless oscillator).
    pub is_lossless: bool,
}

// ============================================================================
// 5. Core RLC Functions
// ============================================================================

/// Resonant angular frequency: w_0 = 1 / sqrt(L * C).
///
/// This is the natural oscillation frequency of the undamped LC circuit.
/// At this frequency, the inductive reactance equals the capacitive reactance:
/// wL = 1/(wC) => w^2 = 1/(LC).
pub fn resonant_frequency(rlc: &RlcParams) -> f64 {
    1.0 / (rlc.l * rlc.c).sqrt()
}

/// Quality factor for series RLC: Q = w_0 L / R.
///
/// Q measures the sharpness of resonance and the ratio of energy stored
/// to energy dissipated per radian. Higher Q = sharper resonance peak.
///
/// For R = 0 (lossless), returns f64::INFINITY.
pub fn quality_factor_series(rlc: &RlcParams) -> f64 {
    if rlc.r.abs() < 1e-15 {
        return f64::INFINITY;
    }
    let w0 = resonant_frequency(rlc);
    w0 * rlc.l / rlc.r
}

/// Quality factor for parallel RLC: Q = R / (w_0 L) = R * sqrt(C/L).
///
/// For parallel RLC, higher R means higher Q (opposite to series).
pub fn quality_factor_parallel(rlc: &RlcParams) -> f64 {
    let w0 = resonant_frequency(rlc);
    if w0 * rlc.l < 1e-15 {
        return f64::INFINITY;
    }
    rlc.r / (w0 * rlc.l)
}

/// Damping ratio: zeta = R / (2 * sqrt(L/C)) = R / (2 * w_0 * L).
///
/// - zeta = 0: Undamped (lossless)
/// - 0 < zeta < 1: Underdamped (oscillatory decay)
/// - zeta = 1: Critically damped (fastest non-oscillatory decay)
/// - zeta > 1: Overdamped (exponential decay without oscillation)
pub fn damping_ratio(rlc: &RlcParams) -> f64 {
    let z0 = rlc.characteristic_impedance(); // sqrt(L/C)
    rlc.r / (2.0 * z0)
}

/// Classify the damping behavior based on the damping ratio.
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

/// 3dB bandwidth: BW = w_0 / Q = R / L (rad/s).
///
/// The bandwidth is the frequency range over which the power response
/// is at least half of the peak response (3dB down).
pub fn bandwidth(rlc: &RlcParams) -> f64 {
    rlc.r / rlc.l
}

// ============================================================================
// 6. Series Impedance
// ============================================================================

/// Series RLC impedance: Z(w) = R + j(wL - 1/(wC)).
///
/// Returns the complex impedance at angular frequency w (rad/s).
///
/// At resonance w = w_0: Im(Z) = 0, Z = R.
/// Below resonance: Im(Z) < 0 (capacitive).
/// Above resonance: Im(Z) > 0 (inductive).
pub fn series_impedance(rlc: &RlcParams, omega: f64) -> Complex {
    let x_l = omega * rlc.l; // Inductive reactance
    let x_c = 1.0 / (omega * rlc.c); // Capacitive reactance (magnitude)
    Complex::new(rlc.r, x_l - x_c)
}

// ============================================================================
// 7. Parallel Admittance
// ============================================================================

/// Parallel RLC admittance: Y(w) = 1/R + j(wC - 1/(wL)).
///
/// Returns the complex admittance at angular frequency w (rad/s).
///
/// At resonance w = w_0: Im(Y) = 0, Y = 1/R (minimum admittance).
/// The parallel circuit has maximum impedance at resonance.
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

// ============================================================================
// 8. Energy Dissipation
// ============================================================================

/// Energy dissipated per cycle in a series RLC circuit.
///
/// For a sinusoidal current i(t) = I_peak * sin(w_0 * t) at resonance:
///
/// P_avg = (1/2) * I_peak^2 * R
/// E_dissipated = P_avg * T = P_avg * (2*pi/w_0) = pi * R * I_peak^2 / w_0
///
/// This equals 2*pi*E_stored / Q, confirming Q = 2*pi * (energy stored / energy lost per cycle).
pub fn energy_per_cycle(rlc: &RlcParams, i_peak: f64) -> f64 {
    let w0 = resonant_frequency(rlc);
    if w0.abs() < 1e-15 {
        return 0.0;
    }
    PI * rlc.r * i_peak * i_peak / w0
}

// ============================================================================
// 9. Transfer Functions (s = jw)
// ============================================================================

/// Low-pass transfer function magnitude: |H_lp(jw)| for series RLC with output across C.
///
/// H_lp(s) = 1 / (LCs^2 + RCs + 1)
/// H_lp(jw) = 1 / (1 - LCw^2 + jRCw)
///
/// At DC (w=0): |H| = 1
/// At resonance (w=w_0): |H| = Q (for high Q)
/// At high frequency: |H| -> 0 (1/w^2 rolloff)
pub fn lowpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    Complex::one().div(&denom)
}

/// High-pass transfer function magnitude: |H_hp(jw)| for series RLC with output across L.
///
/// H_hp(s) = LCs^2 / (LCs^2 + RCs + 1)
/// H_hp(jw) = -LCw^2 / (1 - LCw^2 + jRCw)
///
/// At DC (w=0): |H| = 0
/// At resonance (w=w_0): |H| = Q (for high Q)
/// At high frequency: |H| -> 1
pub fn highpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let numer = Complex::new(-lc_w2, 0.0); // -LCw^2 (real, negative)
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    numer.div(&denom)
}

/// Band-pass transfer function magnitude: |H_bp(jw)| for series RLC with output across R.
///
/// H_bp(s) = RCs / (LCs^2 + RCs + 1)
/// H_bp(jw) = jRCw / (1 - LCw^2 + jRCw)
///
/// At DC (w=0): |H| = 0
/// At resonance (w=w_0): |H| = 1 (peak)
/// At high frequency: |H| -> 0 (1/w rolloff)
pub fn bandpass_transfer(rlc: &RlcParams, omega: f64) -> Complex {
    let lc_w2 = rlc.l * rlc.c * omega * omega;
    let rc_w = rlc.r * rlc.c * omega;
    let numer = Complex::new(0.0, rc_w); // jRCw
    let denom = Complex::new(1.0 - lc_w2, rc_w);
    numer.div(&denom)
}

// ============================================================================
// 10. Impedance Sweep
// ============================================================================

/// Compute series impedance Z(w) over a range of frequencies.
///
/// Returns a vector of (omega, Z(omega)) pairs for analysis and plotting.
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

// ============================================================================
// 11. H^1 Obstruction
// ============================================================================

/// H^1 obstruction for RLC circuit: the damping ratio zeta.
///
/// - H^1 = 0: Lossless LC oscillator (R = 0), perfect energy conservation
/// - H^1 > 0: Energy dissipation, departure from ideal harmonic oscillator
///
/// The damping ratio is the natural measure of "how far from lossless"
/// the circuit is. It appears in the second-order ODE as the coefficient
/// of the first derivative (friction term).
pub fn h1_rlc(rlc: &RlcParams) -> f64 {
    damping_ratio(rlc)
}

// ============================================================================
// 12. Full Evaluation
// ============================================================================

/// Complete analysis of an RLC circuit.
///
/// Returns a verdict containing all key parameters: resonant frequency,
/// Q-factor, bandwidth, damping classification, and H^1 obstruction.
pub fn evaluate_rlc(rlc: &RlcParams) -> RlcVerdict {
    let w0 = resonant_frequency(rlc);
    let q = quality_factor_series(rlc);
    let bw = bandwidth(rlc);
    let zeta = damping_ratio(rlc);
    let damping = classify_damping(rlc);

    // Peak impedance at resonance = R (series RLC)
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const EPSILON: f64 = 1e-10;

    // Helper to check floating point equality
    fn approx_eq(a: f64, b: f64, tol: f64) -> bool {
        (a - b).abs() < tol
    }

    // ── 1. Resonant frequency calculation ──

    #[test]
    fn test_resonant_frequency_formula() {
        // w_0 = 1/sqrt(LC)
        // L = 1 H, C = 1 F => w_0 = 1 rad/s
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let w0 = resonant_frequency(&rlc);
        assert!(approx_eq(w0, 1.0, EPSILON), "w0 = {} != 1.0", w0);
    }

    #[test]
    fn test_resonant_frequency_scaling() {
        // w_0 = 1/sqrt(LC)
        // L = 0.001 H (1 mH), C = 0.000001 F (1 uF) => w_0 = 1000 rad/s
        let rlc = RlcParams::new(10.0, 0.001, 0.000001);
        let w0 = resonant_frequency(&rlc);
        assert!(approx_eq(w0, 1000.0, 0.01), "w0 = {} != 1000.0", w0);
    }

    // ── 2. Q-factor calculations ──

    #[test]
    fn test_quality_factor_series_formula() {
        // Q = w_0 L / R
        // L = 1 H, C = 1 F, R = 1 Ohm => w_0 = 1, Q = 1
        let rlc = RlcParams::new(1.0, 1.0, 1.0);
        let q = quality_factor_series(&rlc);
        assert!(approx_eq(q, 1.0, EPSILON), "Q = {} != 1.0", q);
    }

    #[test]
    fn test_quality_factor_lossless_infinite() {
        // R = 0 => Q = infinity
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let q = quality_factor_series(&rlc);
        assert!(q.is_infinite() && q > 0.0, "Q should be +inf for R=0");
    }

    #[test]
    fn test_quality_factor_parallel_formula() {
        // Q_parallel = R / (w_0 L)
        // L = 1 H, C = 1 F, R = 10 Ohm => w_0 = 1, Q = 10
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let q = quality_factor_parallel(&rlc);
        assert!(approx_eq(q, 10.0, EPSILON), "Q_parallel = {} != 10.0", q);
    }

    // ── 3. Damping classification ──

    #[test]
    fn test_damping_underdamped() {
        // zeta < 1 => underdamped
        // zeta = R / (2 sqrt(L/C)) = 0.5 / (2 * 1) = 0.25
        let rlc = RlcParams::new(0.5, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::Underdamped);
    }

    #[test]
    fn test_damping_critically_damped() {
        // zeta = 1 => R = 2 sqrt(L/C)
        // L = 1 H, C = 1 F => R = 2 Ohm for critical damping
        let rlc = RlcParams::new(2.0, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::CriticallyDamped);
    }

    #[test]
    fn test_damping_overdamped() {
        // zeta > 1 => overdamped
        // R = 10 Ohm, L = 1 H, C = 1 F => zeta = 5
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let class = classify_damping(&rlc);
        assert_eq!(class, DampingClass::Overdamped);
    }

    // ── 4. Impedance at resonance equals R ──

    #[test]
    fn test_impedance_at_resonance_equals_r() {
        let rlc = RlcParams::new(47.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let z = series_impedance(&rlc, w0);

        // At resonance: Z = R (purely real)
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

    // ── 5. Series/Parallel Duality ──

    #[test]
    fn test_series_parallel_duality_at_resonance() {
        // At resonance, series Z is minimum (= R), parallel Z is maximum
        let rlc = RlcParams::new(100.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);

        let z_series = series_impedance(&rlc, w0);
        let y_parallel = parallel_admittance(&rlc, w0);

        // Series: Z = R
        assert!(approx_eq(z_series.mag(), 100.0, 1e-4));

        // Parallel: Y = 1/R => |Y| = 0.01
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

    // ── 6. Bandwidth ──

    #[test]
    fn test_bandwidth_formula() {
        // BW = R / L
        let rlc = RlcParams::new(100.0, 0.1, 0.0001);
        let bw = bandwidth(&rlc);
        assert!(approx_eq(bw, 1000.0, EPSILON), "BW = {} != 1000.0", bw);
    }

    #[test]
    fn test_bandwidth_q_relation() {
        // BW = w_0 / Q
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

    // ── 7. Transfer function at DC ──

    #[test]
    fn test_lowpass_dc_unity() {
        // At DC (w=0): H_lp = 1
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
        // At DC (w=0): H_hp = 0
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
        // At DC (w=0): H_bp = 0
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = bandpass_transfer(&rlc, 1e-10);
        assert!(
            approx_eq(h.mag(), 0.0, 1e-6),
            "|H_bp(0)| = {} != 0.0",
            h.mag()
        );
    }

    // ── 8. Transfer function at resonance ──

    #[test]
    fn test_bandpass_resonance_unity() {
        // At resonance: H_bp = 1
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let w0 = resonant_frequency(&rlc);
        let h = bandpass_transfer(&rlc, w0);
        assert!(
            approx_eq(h.mag(), 1.0, 1e-4),
            "|H_bp(w0)| = {} != 1.0",
            h.mag()
        );
    }

    // ── 9. Transfer function at high frequency ──

    #[test]
    fn test_highpass_high_freq_unity() {
        // At high w: H_hp -> 1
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
        // At high w: H_lp -> 0
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let h = lowpass_transfer(&rlc, 1e6);
        assert!(h.mag() < 1e-6, "|H_lp(inf)| = {} should be ~0", h.mag());
    }

    // ── 10. Lossless limit (R -> 0) ──

    #[test]
    fn test_lossless_detection() {
        let lossless = RlcParams::new(0.0, 1.0, 1.0);
        let lossy = RlcParams::new(1.0, 1.0, 1.0);
        assert!(lossless.is_lossless());
        assert!(!lossy.is_lossless());
    }

    #[test]
    fn test_lossless_impedance_magnitude_at_resonance() {
        // R = 0 => |Z(w0)| = 0
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let w0 = resonant_frequency(&rlc);
        let z = series_impedance(&rlc, w0);
        assert!(
            approx_eq(z.mag(), 0.0, EPSILON),
            "|Z(w0)| = {} != 0 for lossless",
            z.mag()
        );
    }

    // ── 11. H^1 = 0 for lossless ──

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

    // ── 12. Energy dissipation ──

    #[test]
    fn test_energy_dissipation_formula() {
        // E = pi * R * I^2 / w_0
        let rlc = RlcParams::new(10.0, 1.0, 1.0);
        let i_peak = 1.0;
        let e = energy_per_cycle(&rlc, i_peak);
        // w_0 = 1, R = 10, I = 1 => E = 10*pi
        assert!(approx_eq(e, 10.0 * PI, 1e-6), "E = {} != 10*pi", e);
    }

    #[test]
    fn test_energy_zero_for_lossless() {
        let rlc = RlcParams::new(0.0, 1.0, 1.0);
        let e = energy_per_cycle(&rlc, 1.0);
        assert!(approx_eq(e, 0.0, EPSILON), "E = {} != 0 for lossless", e);
    }

    // ── 13. Verdict consistency ──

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

    // ── 14. Impedance sweep ──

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

        // Find minimum |Z| in sweep (should be near R at resonance)
        let min_z = sweep
            .iter()
            .map(|(_, z)| z.mag())
            .fold(f64::INFINITY, f64::min);
        assert!(min_z < 15.0, "Min |Z| = {} should be near R = 10", min_z);

        // Check that sweep contains frequency near resonance
        let near_res = sweep.iter().any(|(w, _)| (w - w0).abs() < 50.0);
        assert!(near_res, "Sweep should contain frequency near w0 = {}", w0);
    }

    // ── 15. Complex arithmetic ──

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

    // ── 16. Characteristic impedance ──

    #[test]
    fn test_characteristic_impedance() {
        // Z_0 = sqrt(L/C)
        let rlc = RlcParams::new(0.0, 0.01, 0.0001);
        let z0 = rlc.characteristic_impedance();
        assert!(approx_eq(z0, 10.0, EPSILON), "Z_0 = {} != 10.0", z0);
    }

    // ── 17. Damping ratio formula ──

    #[test]
    fn test_damping_ratio_formula() {
        // zeta = R / (2 * sqrt(L/C))
        // R = 10, L = 0.01, C = 0.0001 => sqrt(L/C) = 10, zeta = 10/20 = 0.5
        let rlc = RlcParams::new(10.0, 0.01, 0.0001);
        let zeta = damping_ratio(&rlc);
        assert!(approx_eq(zeta, 0.5, EPSILON), "zeta = {} != 0.5", zeta);
    }

    // ── 18. Reactance signs ──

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

    // ── 19. Q increases as R decreases ──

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

    // ── 20. Verdict for critical damping ──

    #[test]
    fn test_critical_damping_verdict() {
        // For critical damping: zeta = 1 => R = 2*sqrt(L/C)
        // L = 0.01, C = 0.0001 => sqrt(L/C) = 10 => R = 20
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__rlc_circuits.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__rlc_circuits.rs bytes=18412 sha256=a966263b826b96f13a49c16cad75deff49e2e4f4a6add089a30eb48f11fc190c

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__rlc_circuits.rs
