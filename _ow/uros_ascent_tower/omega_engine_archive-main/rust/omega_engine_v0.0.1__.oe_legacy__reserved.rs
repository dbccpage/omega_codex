
#[derive(Debug, Clone)]
pub struct Distribution(pub Vec<f64>);

impl Distribution {
    pub fn new(weights: Vec<f64>) -> Option<Self> {
        let total: f64 = weights.iter().sum();
        if total <= 0.0 || weights.iter().any(|&w| w < 0.0) {
            return None;
        }
        Some(Self(weights.iter().map(|w| w / total).collect()))
    }

    pub fn uniform(n: usize) -> Self {
        Self(vec![1.0 / n as f64; n])
    }

    pub fn expectation<F: Fn(usize) -> f64>(&self, f: F) -> f64 {
        self.0.iter().enumerate().map(|(i, &p)| p * f(i)).sum()
    }

    pub fn variance<F: Fn(usize) -> f64 + Copy>(&self, f: F) -> f64 {
        let mean = self.expectation(f);
        self.expectation(move |i| (f(i) - mean).powi(2))
    }

    pub fn entropy(&self) -> f64 {
        -self
            .0
            .iter()
            .filter(|&&p| p > 0.0)
            .map(|&p| p * p.ln())
            .sum::<f64>()
    }
}

pub use crate::ascent::algebra::lambdas::l018_1::normal::{normal_cdf, normal_pdf};

pub use crate::ascent::algebra::lambdas::l018_2::bayes::{bayes, total_probability};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_distribution_normalizes() {
        let d = Distribution::new(vec![1.0, 2.0, 3.0]).unwrap();
        let total: f64 = d.0.iter().sum();
        assert!((total - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_uniform_entropy() {
        let d = Distribution::uniform(4);
        assert!((d.entropy() - (4.0_f64).ln()).abs() < 1e-10);
    }

    #[test]
    fn test_bayes() {
        let posterior = bayes(0.01, 0.99, total_probability(&[0.99, 0.05], &[0.01, 0.99]));
        assert!((posterior - 0.1667).abs() < 0.001);
    }
}
