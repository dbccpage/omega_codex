pub fn shannon(probabilities: &[f64]) -> f64 {
    let total: f64 = probabilities.iter().sum();
    if total <= f64::EPSILON {
        return 0.0;
    }

    probabilities
        .iter()
        .filter_map(|&p| {
            if !p.is_finite() || p < 0.0 {
                return None;
            }
            let q = p / total;
            if q > 0.0 {
                Some(-q * q.ln())
            } else {
                Some(0.0)
            }
        })
        .sum()
}

pub fn magnitude_entropy(weights: &[f64]) -> f64 {
    let total: f64 = weights.iter().map(|w| w.abs()).sum();
    if total <= f64::EPSILON {
        return 0.0;
    }

    weights
        .iter()
        .filter(|w| w.is_finite())
        .map(|weight| {
            let p = weight.abs() / total;
            if p > 0.0 {
                -p * p.ln()
            } else {
                0.0
            }
        })
        .sum()
}

pub fn entropy_change_rate(history: &[f64]) -> f64 {
    if history.len() < 2 {
        0.0
    } else {
        history[history.len() - 1] - history[history.len() - 2]
    }
}

pub fn is_converging(history: &[f64], tolerance: f64, window: usize) -> bool {
    if history.len() < 2 {
        return true;
    }

    let w = window.min(history.len() - 1);
    history[history.len() - w - 1..]
        .windows(2)
        .all(|pair| (pair[1] - pair[0]).abs() <= tolerance)
}
