// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__fourier.rs bytes=4203 sha256=4232b622efb542e6d759a3cfc1a9902e8e87294b5975af002162b3b6fd224b9c
//! --- yaml
//! title: fourier
//! file_name: fourier.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l008/fourier.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Fourier Analysis
//! substrate: Rust
//! version: 3
//! ---
//! # L008 — Fourier Analysis
//!
//! Decomposition into frequency components. Fourier duality:
//! local / global, position / momentum, detail / structure.
//! The Fourier transform is the canonical isomorphism L²(ℝ) ≅ L²(ℝ̂).
//! In the Tower: used for spectral analysis of density matrices (l097/sbe/spectral.rs).
//!
//! Tower bridges:
//!   down → l002 (integration for inner products), l009 (complex exponentials)
//!   up   → l097/sbe/spectral.rs (Laplacian spectrum), l013 (FFT for large matrices)

use std::f64::consts::PI;

/// Discrete Fourier Transform (DFT): X[k] = Σ_{n=0}^{N-1} x[n] · e^{-2πi·k·n/N}.
/// Returns (real, imag) pairs. O(N²) — use FFT for large N.
pub fn dft(signal: &[f64]) -> Vec<(f64, f64)> {
    let n = signal.len();
    (0..n)
        .map(|k| {
            signal
                .iter()
                .enumerate()
                .fold((0.0, 0.0), |(re, im), (j, &x)| {
                    let angle = -2.0 * PI * k as f64 * j as f64 / n as f64;
                    (re + x * angle.cos(), im + x * angle.sin())
                })
        })
        .collect()
}

/// Magnitude spectrum: |X[k]| = sqrt(Re² + Im²).
pub fn magnitude_spectrum(dft_out: &[(f64, f64)]) -> Vec<f64> {
    dft_out
        .iter()
        .map(|(re, im)| (re * re + im * im).sqrt())
        .collect()
}

/// Power spectrum: |X[k]|² / N (normalized).
pub fn power_spectrum(dft_out: &[(f64, f64)]) -> Vec<f64> {
    let n = dft_out.len() as f64;
    dft_out
        .iter()
        .map(|(re, im)| (re * re + im * im) / n)
        .collect()
}

/// Inverse DFT: x[n] = (1/N) Σ_{k=0}^{N-1} X[k] · e^{2πi·k·n/N}.
pub fn idft(spectrum: &[(f64, f64)]) -> Vec<f64> {
    let n = spectrum.len();
    (0..n)
        .map(|j| {
            let sum: f64 = spectrum
                .iter()
                .enumerate()
                .map(|(k, &(re, im))| {
                    let angle = 2.0 * PI * k as f64 * j as f64 / n as f64;
                    re * angle.cos() - im * angle.sin()
                })
                .sum();
            sum / n as f64
        })
        .collect()
}

/// Dominant frequency index (peak magnitude, excluding DC component at k=0).
pub fn dominant_frequency(signal: &[f64]) -> usize {
    let spec = dft(signal);
    let mags = magnitude_spectrum(&spec);
    // Skip k=0 (DC)
    mags[1..]
        .iter()
        .enumerate()
        .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
        .map(|(i, _)| i + 1)
        .unwrap_or(0)
}

/// Parseval's theorem check: total power in time domain = total power in frequency domain.
/// Returns (time_power, freq_power) — should be equal.
pub fn parseval_check(signal: &[f64]) -> (f64, f64) {
    let time_power: f64 = signal.iter().map(|x| x * x).sum::<f64>() / signal.len() as f64;
    let spec = dft(signal);
    let freq_power: f64 = spec.iter().map(|(re, im)| re * re + im * im).sum::<f64>()
        / (signal.len() * signal.len()) as f64;
    (time_power, freq_power)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dft_dc() {
        // DC signal [1,1,1,1]: X[0] = N, X[k≠0] = 0
        let signal = vec![1.0; 4];
        let spec = dft(&signal);
        assert!((spec[0].0 - 4.0).abs() < 1e-10);
        assert!(spec[1].0.abs() < 1e-10);
    }

    #[test]
    fn test_dft_idft_roundtrip() {
        let signal = vec![1.0, 2.0, 3.0, 4.0];
        let spec = dft(&signal);
        let recovered = idft(&spec);
        for (a, b) in signal.iter().zip(recovered.iter()) {
            assert!((a - b).abs() < 1e-10);
        }
    }

    #[test]
    fn test_parseval() {
        let signal = vec![1.0, 0.0, -1.0, 0.0];
        let (tp, fp) = parseval_check(&signal);
        assert!((tp - fp).abs() < 1e-10, "Parseval: {} ≠ {}", tp, fp);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l008__fourier.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fourier.rs bytes=2753 sha256=bf8c43b9eea39fc37bacbd1d84f371bf68d52de1624c2292239de6e8c2c70365

use std::f64::consts::PI;

pub fn dft(signal: &[f64]) -> Vec<(f64, f64)> {
    let n = signal.len();
    (0..n)
        .map(|k| {
            signal
                .iter()
                .enumerate()
                .fold((0.0, 0.0), |(re, im), (j, &x)| {
                    let angle = -2.0 * PI * k as f64 * j as f64 / n as f64;
                    (re + x * angle.cos(), im + x * angle.sin())
                })
        })
        .collect()
}

pub fn magnitude_spectrum(dft_out: &[(f64, f64)]) -> Vec<f64> {
    dft_out
        .iter()
        .map(|(re, im)| (re * re + im * im).sqrt())
        .collect()
}

pub fn power_spectrum(dft_out: &[(f64, f64)]) -> Vec<f64> {
    let n = dft_out.len() as f64;
    dft_out
        .iter()
        .map(|(re, im)| (re * re + im * im) / n)
        .collect()
}

pub fn idft(spectrum: &[(f64, f64)]) -> Vec<f64> {
    let n = spectrum.len();
    (0..n)
        .map(|j| {
            let sum: f64 = spectrum
                .iter()
                .enumerate()
                .map(|(k, &(re, im))| {
                    let angle = 2.0 * PI * k as f64 * j as f64 / n as f64;
                    re * angle.cos() - im * angle.sin()
                })
                .sum();
            sum / n as f64
        })
        .collect()
}

pub fn dominant_frequency(signal: &[f64]) -> usize {
    let spec = dft(signal);
    let mags = magnitude_spectrum(&spec);
    mags[1..]
        .iter()
        .enumerate()
        .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
        .map(|(i, _)| i + 1)
        .unwrap_or(0)
}

pub fn parseval_check(signal: &[f64]) -> (f64, f64) {
    let time_power: f64 = signal.iter().map(|x| x * x).sum::<f64>() / signal.len() as f64;
    let spec = dft(signal);
    let freq_power: f64 = spec.iter().map(|(re, im)| re * re + im * im).sum::<f64>()
        / (signal.len() * signal.len()) as f64;
    (time_power, freq_power)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dft_dc() {
        let signal = vec![1.0; 4];
        let spec = dft(&signal);
        assert!((spec[0].0 - 4.0).abs() < 1e-10);
        assert!(spec[1].0.abs() < 1e-10);
    }

    #[test]
    fn test_dft_idft_roundtrip() {
        let signal = vec![1.0, 2.0, 3.0, 4.0];
        let spec = dft(&signal);
        let recovered = idft(&spec);
        for (a, b) in signal.iter().zip(recovered.iter()) {
            assert!((a - b).abs() < 1e-10);
        }
    }

    #[test]
    fn test_parseval() {
        let signal = vec![1.0, 0.0, -1.0, 0.0];
        let (tp, fp) = parseval_check(&signal);
        assert!((tp - fp).abs() < 1e-10, "Parseval: {} ≠ {}", tp, fp);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fourier.rs
