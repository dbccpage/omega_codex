
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TensionState {
    pub tensions: Vec<f64>,
    pub l1_norm: f64,
    pub balanced: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TensionRegulator {
    pub threshold: f64,
    pub step_size: f64,
    pub max_iterations: usize,
}

impl TensionRegulator {
    pub fn new(threshold: f64, step_size: f64, max_iterations: usize) -> Self {
        Self {
            threshold,
            step_size,
            max_iterations,
        }
    }

    pub fn compute_tension(&self, tensions: &[f64]) -> f64 {
        if tensions.is_empty() {
            return 0.0;
        }
        let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;
        tensions.iter().map(|w| (w - mean).abs()).sum()
    }

    pub fn evaluate(&self, tensions: &[f64]) -> TensionState {
        let l1_norm = self.compute_tension(tensions);
        TensionState {
            tensions: tensions.to_vec(),
            l1_norm,
            balanced: l1_norm <= self.threshold,
        }
    }

    pub fn regulate(&self, tensions: &mut Vec<f64>) -> TensionState {
        for _ in 0..self.max_iterations {
            let norm = self.compute_tension(tensions);
            if norm <= self.threshold {
                break;
            }

            let mean: f64 = tensions.iter().sum::<f64>() / tensions.len() as f64;

            for w in tensions.iter_mut() {
                let diff = *w - mean;
                let shrunk = soft_threshold(diff, self.step_size);
                *w = mean + shrunk;
            }
        }

        self.evaluate(tensions)
    }
}

fn soft_threshold(x: f64, lambda: f64) -> f64 {
    let magnitude = (x.abs() - lambda).max(0.0);
    x.signum() * magnitude
}

impl Default for TensionRegulator {
    fn default() -> Self {
        Self::new(0.1, 0.05, 100)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_balanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.5, 0.5, 0.5]);
        assert!(state.balanced);
        assert_eq!(state.l1_norm, 0.0);
    }

    #[test]
    fn test_unbalanced_tension() {
        let reg = TensionRegulator::default();
        let state = reg.evaluate(&[0.1, 0.9, 0.5]);
        assert!(!state.balanced);
        assert!(state.l1_norm > 0.0);
    }

    #[test]
    fn test_regulation_converges() {
        let reg = TensionRegulator::new(0.01, 0.05, 200);
        let mut tensions = vec![0.1, 0.9, 0.5, 0.3, 0.8];
        let state = reg.regulate(&mut tensions);
        assert!(
            state.balanced,
            "ℓ¹ norm {} should be below 0.01",
            state.l1_norm
        );
    }

    #[test]
    fn test_soft_threshold() {
        assert_eq!(soft_threshold(0.5, 0.1), 0.4);
        assert_eq!(soft_threshold(-0.5, 0.1), -0.4);
        assert_eq!(soft_threshold(0.05, 0.1), 0.0); // Below threshold
    }

    #[test]
    fn test_empty_tensions() {
        let reg = TensionRegulator::default();
        assert_eq!(reg.compute_tension(&[]), 0.0);
    }
}
