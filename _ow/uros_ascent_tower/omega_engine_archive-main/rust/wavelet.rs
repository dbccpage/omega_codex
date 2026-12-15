// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__wavelet.rs bytes=8072 sha256=06e3e915a5e7f86766121dc049ac9872a52785822a43aa1e03dd660d5277349f
//! --- yaml
//! title: wavelet
//! file_name: wavelet.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l008/wavelet.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Fourier Analysis
//! substrate: Rust
//! version: 1
//! ---
//! # L008 Wavelet — Discrete Wavelet Transform (DWT) and Parseval Identity
//!
//! Test 09: DWT energy conservation (Parseval's identity) on a decaying signal
//! representing a sampled Russian spoken vowel (e.g., "a").
//!
//! Mathematical foundation:
//!   Parseval's Identity: ||f||^2 = ||W(f)||^2
//!   For DWT: sum(x^2) = sum(approx^2) + sum(detail^2)
//!
//! Tower bridges:
//!   down -> l001 (coefficients), l003 (norms)
//!   lateral -> l008/fourier (spectral duality)
//!   up -> l097/sbe (spectral analysis of density matrices)

use std::f64::consts::PI;

// ============================================================================
// Haar Wavelet Transform (simplest orthonormal wavelet)
// ============================================================================

/// Haar DWT single-level decomposition.
/// Returns (approximation_coefficients, detail_coefficients).
/// Input length must be even.
pub fn haar_dwt_level(signal: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let n = signal.len();
    assert!(n >= 2 && n % 2 == 0, "Signal length must be even and >= 2");

    let sqrt2 = 2.0_f64.sqrt();
    let half_n = n / 2;

    let approx: Vec<f64> = (0..half_n)
        .map(|i| (signal[2 * i] + signal[2 * i + 1]) / sqrt2)
        .collect();

    let detail: Vec<f64> = (0..half_n)
        .map(|i| (signal[2 * i] - signal[2 * i + 1]) / sqrt2)
        .collect();

    (approx, detail)
}

/// Haar Inverse DWT single-level reconstruction.
pub fn haar_idwt_level(approx: &[f64], detail: &[f64]) -> Vec<f64> {
    assert_eq!(
        approx.len(),
        detail.len(),
        "Coefficient vectors must have equal length"
    );

    let sqrt2 = 2.0_f64.sqrt();
    let n = approx.len();
    let mut result = vec![0.0; 2 * n];

    for i in 0..n {
        result[2 * i] = (approx[i] + detail[i]) / sqrt2;
        result[2 * i + 1] = (approx[i] - detail[i]) / sqrt2;
    }

    result
}

/// Full Haar DWT (multi-level).
/// Returns all detail coefficients at each level, plus final approximation.
pub fn haar_dwt_full(signal: &[f64]) -> DwtResult {
    let mut approx = signal.to_vec();
    let mut details: Vec<Vec<f64>> = Vec::new();

    // Apply DWT until approximation has length 1 or cannot be halved
    while approx.len() >= 2 && approx.len() % 2 == 0 {
        let (new_approx, detail) = haar_dwt_level(&approx);
        details.push(detail);
        approx = new_approx;
    }

    DwtResult { approx, details }
}

/// DWT result containing approximation and multi-level details
#[derive(Debug, Clone)]
pub struct DwtResult {
    pub approx: Vec<f64>,
    pub details: Vec<Vec<f64>>,
}

impl DwtResult {
    /// Total energy in wavelet domain (Parseval check)
    pub fn wavelet_energy(&self) -> f64 {
        let approx_energy: f64 = self.approx.iter().map(|x| x * x).sum();
        let detail_energy: f64 = self
            .details
            .iter()
            .flat_map(|d| d.iter())
            .map(|x| x * x)
            .sum();
        approx_energy + detail_energy
    }
}

/// Compute total energy in time domain: sum(x^2)
pub fn signal_energy(signal: &[f64]) -> f64 {
    signal.iter().map(|x| x * x).sum()
}

/// Parseval check: |E_time - E_wavelet| < tolerance
pub fn parseval_check_dwt(signal: &[f64]) -> (f64, f64, bool) {
    let time_energy = signal_energy(signal);
    let dwt = haar_dwt_full(signal);
    let wavelet_energy = dwt.wavelet_energy();
    let conserved = (time_energy - wavelet_energy).abs() < 1e-10 * time_energy.max(1.0);
    (time_energy, wavelet_energy, conserved)
}

// ============================================================================
// Test 09: Russian Vowel "a" Simulation
// ============================================================================

/// Generate a decaying signal representing sampled Russian vowel "a".
/// Model: exponentially decaying sinusoid with formant frequencies.
/// Russian "a" (/a/) has formants around F1=800Hz, F2=1200Hz.
/// We sample at 8kHz for 32 samples (4ms window).
pub fn generate_russian_vowel_a(n_samples: usize) -> Vec<f64> {
    let sample_rate = 8000.0; // Hz
    let f1 = 800.0; // First formant (Hz)
    let f2 = 1200.0; // Second formant (Hz)
    let decay_rate = 0.1; // Exponential decay factor

    (0..n_samples)
        .map(|i| {
            let t = i as f64 / sample_rate;
            let envelope = (-decay_rate * i as f64).exp();
            let signal = 0.7 * (2.0 * PI * f1 * t).sin() + 0.3 * (2.0 * PI * f2 * t).sin();
            envelope * signal
        })
        .collect()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_haar_dwt_roundtrip() {
        let signal = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
        let (approx, detail) = haar_dwt_level(&signal);
        let recovered = haar_idwt_level(&approx, &detail);

        for (a, b) in signal.iter().zip(recovered.iter()) {
            assert!(
                (a - b).abs() < 1e-10,
                "DWT roundtrip failed: {} != {}",
                a,
                b
            );
        }
    }

    #[test]
    fn test_parseval_simple() {
        // Simple signal: DC plus sinusoid
        let signal: Vec<f64> = (0..8).map(|i| 1.0 + (i as f64 * PI / 4.0).sin()).collect();
        let (time_e, wavelet_e, conserved) = parseval_check_dwt(&signal);

        assert!(
            conserved,
            "Parseval failed: time={}, wavelet={}",
            time_e, wavelet_e
        );
    }

    /// Test 09: DWT energy conservation on Russian vowel "a"
    #[test]
    fn test_09_parseval_russian_vowel_a() {
        // Generate decaying signal representing sampled Russian vowel "a"
        // 32 samples at 8kHz = 4ms window
        let signal = generate_russian_vowel_a(32);

        // Verify signal is non-trivial
        assert!(
            signal.iter().any(|&x| x.abs() > 0.1),
            "Signal should be non-trivial"
        );

        // Check Parseval's identity
        let time_energy = signal_energy(&signal);
        let dwt_result = haar_dwt_full(&signal);
        let wavelet_energy = dwt_result.wavelet_energy();

        // Energy must be conserved (Parseval identity)
        let relative_error = (time_energy - wavelet_energy).abs() / time_energy.max(1e-15);
        assert!(
            relative_error < 1e-10,
            "Test 09 FAILED: Parseval identity violated. Time energy: {}, Wavelet energy: {}, Relative error: {}",
            time_energy, wavelet_energy, relative_error
        );

        // Verify signal has expected decay properties
        let max_early = signal[..5].iter().map(|x| x.abs()).fold(0.0_f64, f64::max);
        assert!(
            max_early > signal[31].abs() * 5.0,
            "Signal should decay: max_early={} should >> |x[31]|={}",
            max_early,
            signal[31].abs()
        );
    }

    #[test]
    fn test_dwt_detail_energy_distribution() {
        let signal = generate_russian_vowel_a(64);
        let dwt = haar_dwt_full(&signal);

        // Check that energy is distributed across levels
        let total_detail_energy: f64 = dwt
            .details
            .iter()
            .map(|d| d.iter().map(|x| x * x).sum::<f64>())
            .sum();

        // Detail coefficients should capture high-frequency content
        assert!(
            total_detail_energy > 0.0,
            "Details should capture some energy"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__wavelet.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__wavelet.rs bytes=5219 sha256=8134b9f179bbb0bf4bdee5722ea0a45cb20042d97f62e633bdefb1301078908b

use std::f64::consts::PI;

pub fn haar_dwt_level(signal: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let n = signal.len();
    assert!(n >= 2 && n % 2 == 0, "Signal length must be even and >= 2");

    let sqrt2 = 2.0_f64.sqrt();
    let half_n = n / 2;

    let approx: Vec<f64> = (0..half_n)
        .map(|i| (signal[2 * i] + signal[2 * i + 1]) / sqrt2)
        .collect();

    let detail: Vec<f64> = (0..half_n)
        .map(|i| (signal[2 * i] - signal[2 * i + 1]) / sqrt2)
        .collect();

    (approx, detail)
}

pub fn haar_idwt_level(approx: &[f64], detail: &[f64]) -> Vec<f64> {
    assert_eq!(
        approx.len(),
        detail.len(),
        "Coefficient vectors must have equal length"
    );

    let sqrt2 = 2.0_f64.sqrt();
    let n = approx.len();
    let mut result = vec![0.0; 2 * n];

    for i in 0..n {
        result[2 * i] = (approx[i] + detail[i]) / sqrt2;
        result[2 * i + 1] = (approx[i] - detail[i]) / sqrt2;
    }

    result
}

pub fn haar_dwt_full(signal: &[f64]) -> DwtResult {
    let mut approx = signal.to_vec();
    let mut details: Vec<Vec<f64>> = Vec::new();

    while approx.len() >= 2 && approx.len() % 2 == 0 {
        let (new_approx, detail) = haar_dwt_level(&approx);
        details.push(detail);
        approx = new_approx;
    }

    DwtResult { approx, details }
}

#[derive(Debug, Clone)]
pub struct DwtResult {
    pub approx: Vec<f64>,
    pub details: Vec<Vec<f64>>,
}

impl DwtResult {
    pub fn wavelet_energy(&self) -> f64 {
        let approx_energy: f64 = self.approx.iter().map(|x| x * x).sum();
        let detail_energy: f64 = self
            .details
            .iter()
            .flat_map(|d| d.iter())
            .map(|x| x * x)
            .sum();
        approx_energy + detail_energy
    }
}

pub fn signal_energy(signal: &[f64]) -> f64 {
    signal.iter().map(|x| x * x).sum()
}

pub fn parseval_check_dwt(signal: &[f64]) -> (f64, f64, bool) {
    let time_energy = signal_energy(signal);
    let dwt = haar_dwt_full(signal);
    let wavelet_energy = dwt.wavelet_energy();
    let conserved = (time_energy - wavelet_energy).abs() < 1e-10 * time_energy.max(1.0);
    (time_energy, wavelet_energy, conserved)
}

pub fn generate_russian_vowel_a(n_samples: usize) -> Vec<f64> {
    let sample_rate = 8000.0; // Hz
    let f1 = 800.0; // First formant (Hz)
    let f2 = 1200.0; // Second formant (Hz)
    let decay_rate = 0.1; // Exponential decay factor

    (0..n_samples)
        .map(|i| {
            let t = i as f64 / sample_rate;
            let envelope = (-decay_rate * i as f64).exp();
            let signal = 0.7 * (2.0 * PI * f1 * t).sin() + 0.3 * (2.0 * PI * f2 * t).sin();
            envelope * signal
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_haar_dwt_roundtrip() {
        let signal = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
        let (approx, detail) = haar_dwt_level(&signal);
        let recovered = haar_idwt_level(&approx, &detail);

        for (a, b) in signal.iter().zip(recovered.iter()) {
            assert!(
                (a - b).abs() < 1e-10,
                "DWT roundtrip failed: {} != {}",
                a,
                b
            );
        }
    }

    #[test]
    fn test_parseval_simple() {
        let signal: Vec<f64> = (0..8).map(|i| 1.0 + (i as f64 * PI / 4.0).sin()).collect();
        let (time_e, wavelet_e, conserved) = parseval_check_dwt(&signal);

        assert!(
            conserved,
            "Parseval failed: time={}, wavelet={}",
            time_e, wavelet_e
        );
    }

    #[test]
    fn test_09_parseval_russian_vowel_a() {
        let signal = generate_russian_vowel_a(32);

        assert!(
            signal.iter().any(|&x| x.abs() > 0.1),
            "Signal should be non-trivial"
        );

        let time_energy = signal_energy(&signal);
        let dwt_result = haar_dwt_full(&signal);
        let wavelet_energy = dwt_result.wavelet_energy();

        let relative_error = (time_energy - wavelet_energy).abs() / time_energy.max(1e-15);
        assert!(
            relative_error < 1e-10,
            "Test 09 FAILED: Parseval identity violated. Time energy: {}, Wavelet energy: {}, Relative error: {}",
            time_energy, wavelet_energy, relative_error
        );

        let max_early = signal[..5].iter().map(|x| x.abs()).fold(0.0_f64, f64::max);
        assert!(
            max_early > signal[31].abs() * 5.0,
            "Signal should decay: max_early={} should >> |x[31]|={}",
            max_early,
            signal[31].abs()
        );
    }

    #[test]
    fn test_dwt_detail_energy_distribution() {
        let signal = generate_russian_vowel_a(64);
        let dwt = haar_dwt_full(&signal);

        let total_detail_energy: f64 = dwt
            .details
            .iter()
            .map(|d| d.iter().map(|x| x * x).sum::<f64>())
            .sum();

        assert!(
            total_detail_energy > 0.0,
            "Details should capture some energy"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__wavelet.rs
