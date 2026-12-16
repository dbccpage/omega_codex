// ═══════════════════════════════════════════════════════════════════
// Lambda L008 — Fourier Analysis
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: spectral_decomposition
// Semantic roles: [decomposes_signals, identifies_frequencies]
// Example operators: [fourier_transform, dft, wavelet_transform]
// Domain span: [harmonic_analysis, signal_processing, pde]
//
// Implements the Discrete Fourier Transform (DFT) and spectral
// analysis tools. Decomposes signals into frequency components
// and identifies dominant frequencies.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;
use std::f64::consts::PI;

/// DFT result for a real-valued signal.
#[derive(Debug, Clone)]
pub struct SpectralResult {
    /// Complex DFT coefficients (magnitude, phase) for each frequency bin.
    pub magnitudes: Vec<f64>,
    pub phases: Vec<f64>,
    /// Index of the dominant frequency (largest magnitude, excluding DC).
    pub dominant_frequency_bin: usize,
    /// Spectral energy concentration: fraction of total energy in top-k bins.
    pub energy_concentration: f64,
}

pub struct FourierAnalysisLambda;

impl super::LambdaOp for FourierAnalysisLambda {
    fn name(&self) -> &'static str {
        "lambda_fourier_analysis"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let signal = parse_signal(text)?;
        if signal.len() < 2 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let result = dft_analyze(&signal);
        Ok(NemotronValue::Text(format!(
            "dominant_bin={}, energy_concentration={:.6}, n_bins={}",
            result.dominant_frequency_bin,
            result.energy_concentration,
            result.magnitudes.len()
        )))
    }
}

fn parse_signal(text: &str) -> Result<Vec<f64>, LambdaFailure> {
    let vals: Vec<f64> = text
        .split(|c: char| c == ',' || c == ' ' || c == '\n')
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.trim().parse::<f64>().ok())
        .collect();
    if vals.is_empty() {
        Err(LambdaFailure::UndefinedTransformation)
    } else {
        Ok(vals)
    }
}

/// Compute the DFT of a real-valued signal and extract spectral features.
///
/// Uses the naive O(N²) DFT — sufficient for diagnostic/analysis
/// purposes on short traces (N < 10000). Not intended for production
/// signal processing.
pub fn dft_analyze(signal: &[f64]) -> SpectralResult {
    let n = signal.len();
    let mut magnitudes = Vec::with_capacity(n);
    let mut phases = Vec::with_capacity(n);

    for k in 0..n {
        let (mut re, mut im) = (0.0, 0.0);
        for (j, &x) in signal.iter().enumerate() {
            let angle = -2.0 * PI * (k as f64) * (j as f64) / (n as f64);
            re += x * angle.cos();
            im += x * angle.sin();
        }
        magnitudes.push((re * re + im * im).sqrt());
        phases.push(im.atan2(re));
    }

    // Dominant frequency: largest magnitude excluding DC (k=0)
    let dominant_frequency_bin = if n > 1 {
        magnitudes[1..n / 2 + 1]
            .iter()
            .enumerate()
            .max_by(|a, b| a.1.partial_cmp(b.1).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(i, _)| i + 1)
            .unwrap_or(0)
    } else {
        0
    };

    // Energy concentration: fraction in top 3 bins (excluding DC)
    let total_energy: f64 = magnitudes.iter().map(|m| m * m).sum();
    let mut sorted_mags: Vec<f64> = magnitudes[1..].iter().map(|m| m * m).collect();
    sorted_mags.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    let top_k = sorted_mags.iter().take(3).sum::<f64>();
    let energy_concentration = if total_energy > 1e-300 {
        top_k / total_energy
    } else {
        0.0
    };

    SpectralResult {
        magnitudes,
        phases,
        dominant_frequency_bin,
        energy_concentration,
    }
}

/// Inverse DFT: reconstruct signal from DFT coefficients.
pub fn idft(magnitudes: &[f64], phases: &[f64]) -> Vec<f64> {
    let n = magnitudes.len();
    let mut signal = vec![0.0; n];

    for j in 0..n {
        for k in 0..n {
            let angle = 2.0 * PI * (k as f64) * (j as f64) / (n as f64);
            let re = magnitudes[k] * phases[k].cos();
            let im = magnitudes[k] * phases[k].sin();
            signal[j] += re * angle.cos() - im * angle.sin();
        }
        signal[j] /= n as f64;
    }

    signal
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn pure_sine_dominant_frequency() {
        // sin(2π · 3 · t/N) should have dominant bin at k=3
        let n = 64;
        let signal: Vec<f64> = (0..n)
            .map(|i| (2.0 * PI * 3.0 * i as f64 / n as f64).sin())
            .collect();
        let result = dft_analyze(&signal);
        assert_eq!(result.dominant_frequency_bin, 3);
    }

    #[test]
    fn constant_signal_dc_only() {
        let signal = vec![5.0; 16];
        let result = dft_analyze(&signal);
        // DC component should dominate
        assert!(result.magnitudes[0] > result.magnitudes[1] * 10.0);
    }

    #[test]
    fn dft_idft_roundtrip() {
        let signal = vec![1.0, 2.0, 3.0, 4.0, 3.0, 2.0, 1.0, 0.0];
        let result = dft_analyze(&signal);
        let reconstructed = idft(&result.magnitudes, &result.phases);
        for (i, (&orig, &recon)) in signal.iter().zip(reconstructed.iter()).enumerate() {
            assert!(
                (orig - recon).abs() < 1e-8,
                "Mismatch at {i}: {orig} vs {recon}"
            );
        }
    }

    #[test]
    fn apply_via_trait() {
        let op = FourierAnalysisLambda;
        let input = NemotronValue::Text("1,0,-1,0,1,0,-1,0".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("dominant_bin="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for FourierAnalysisLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for FourierAnalysisLambda {
    fn name(&self) -> &'static str {
        "lambda_fourier_analysis"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for FourierAnalysisLambda {}
