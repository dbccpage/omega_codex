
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
