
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
