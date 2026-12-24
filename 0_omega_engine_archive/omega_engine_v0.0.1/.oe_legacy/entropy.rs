
pub fn shannon(probs: &[f64]) -> f64 {
    let total: f64 = probs.iter().sum();
    if total < 1e-15 {
        return 0.0;
    }
    -probs
        .iter()
        .map(|&p| {
            let q = p / total;
            if q > 1e-15 {
                q * q.ln()
            } else {
                0.0
            }
        })
        .sum::<f64>()
}

pub fn renyi(probs: &[f64], alpha: f64) -> f64 {
    assert!(
        alpha > 0.0 && (alpha - 1.0).abs() > 1e-10,
        "use shannon() for α=1"
    );
    let total: f64 = probs.iter().sum();
    let sum: f64 = probs.iter().map(|&p| (p / total).powf(alpha)).sum();
    sum.ln() / (1.0 - alpha)
}

pub fn kl_divergence(p: &[f64], q: &[f64]) -> f64 {
    assert_eq!(p.len(), q.len());
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

pub fn js_divergence(p: &[f64], q: &[f64]) -> f64 {
    let m: Vec<f64> = p.iter().zip(q).map(|(a, b)| (a + b) / 2.0).collect();
    (kl_divergence(p, &m) + kl_divergence(q, &m)) / 2.0
}

pub fn entropy_rate(history: &[f64]) -> Option<f64> {
    if history.len() < 2 {
        return None;
    }
    let n = history.len();
    Some(history[n - 1] - history[n - 2])
}

pub fn is_converging(history: &[f64], window: usize) -> bool {
    if history.len() < window {
        return false;
    }
    let recent = &history[history.len() - window..];
    recent.windows(2).all(|w| w[1] <= w[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shannon_uniform() {
        let h = shannon(&[0.25, 0.25, 0.25, 0.25]);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_shannon_zero_for_certain() {
        let h = shannon(&[1.0, 0.0, 0.0]);
        assert!(h.abs() < 1e-10);
    }

    #[test]
    fn test_kl_zero_for_identical() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_divergence(&p, &p) < 1e-10);
    }

    #[test]
    fn test_js_symmetric() {
        let p = vec![0.5, 0.5];
        let q = vec![0.3, 0.7];
        let d1 = js_divergence(&p, &q);
        let d2 = js_divergence(&q, &p);
        assert!((d1 - d2).abs() < 1e-10);
    }
}
