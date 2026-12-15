

#[derive(Debug, Clone)]
pub struct DiscreteMeasure {
    pub weights: Vec<f64>,
}

impl DiscreteMeasure {
    pub fn new(weights: Vec<f64>) -> Option<Self> {
        if weights.iter().any(|&w| w < 0.0) {
            return None;
        }
        Some(Self { weights })
    }

    pub fn total_mass(&self) -> f64 {
        self.weights.iter().sum()
    }

    pub fn normalize(&self) -> Self {
        let total = self.total_mass();
        if total < 1e-15 {
            return self.clone();
        }
        Self {
            weights: self.weights.iter().map(|w| w / total).collect(),
        }
    }

    pub fn is_absolutely_continuous(&self, lambda: &DiscreteMeasure) -> bool {
        self.weights
            .iter()
            .zip(&lambda.weights)
            .all(|(&mu_i, &lambda_i)| mu_i < 1e-15 || lambda_i > 1e-15)
    }
}

pub fn radon_nikodym(mu: &DiscreteMeasure, lambda: &DiscreteMeasure) -> Option<Vec<f64>> {
    if mu.weights.len() != lambda.weights.len() {
        return None;
    }

    if !mu.is_absolutely_continuous(lambda) {
        return None;
    }

    let derivative: Vec<f64> = mu
        .weights
        .iter()
        .zip(&lambda.weights)
        .map(|(&mu_i, &lambda_i)| {
            if lambda_i < 1e-15 {
                0.0 // mu_i must also be 0 by absolute continuity
            } else {
                mu_i / lambda_i
            }
        })
        .collect();

    Some(derivative)
}

pub fn verify_radon_nikodym(mu: &DiscreteMeasure, lambda: &DiscreteMeasure, f: &[f64]) -> bool {
    mu.weights
        .iter()
        .zip(&lambda.weights)
        .zip(f)
        .all(|((&mu_i, &lambda_i), &f_i)| (mu_i - f_i * lambda_i).abs() < 1e-10)
}

#[derive(Debug, Clone)]
pub struct RussianWordGraph {
    pub words: Vec<String>,
    pub frequencies: Vec<f64>,
}

impl RussianWordGraph {
    pub fn example_graph() -> Self {
        Self {
            words: vec![
                "i".to_string(),    // and (very common)
                "v".to_string(),    // in
                "ne".to_string(),   // not
                "on".to_string(),   // he
                "na".to_string(),   // on
                "ya".to_string(),   // I
                "chto".to_string(), // that
                "s".to_string(),    // with
                "eto".to_string(),  // this
                "kak".to_string(),  // how
            ],
            frequencies: vec![0.15, 0.12, 0.08, 0.07, 0.06, 0.05, 0.04, 0.04, 0.03, 0.02],
        }
    }

    pub fn to_measure(&self) -> DiscreteMeasure {
        DiscreteMeasure::new(self.frequencies.clone()).unwrap()
    }

    pub fn uniform_measure(&self) -> DiscreteMeasure {
        let n = self.words.len();
        DiscreteMeasure::new(vec![1.0 / n as f64; n]).unwrap()
    }
}

pub fn kl_via_radon_nikodym(mu: &DiscreteMeasure, lambda: &DiscreteMeasure) -> Option<f64> {
    let f = radon_nikodym(mu, lambda)?;

    let kl: f64 = mu
        .weights
        .iter()
        .zip(&f)
        .map(|(&mu_i, &f_i)| {
            if mu_i < 1e-15 {
                0.0
            } else if f_i < 1e-15 {
                f64::INFINITY
            } else {
                mu_i * f_i.ln()
            }
        })
        .sum();

    Some(kl)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_discrete_measure() {
        let m = DiscreteMeasure::new(vec![1.0, 2.0, 3.0]).unwrap();
        assert!((m.total_mass() - 6.0).abs() < 1e-10);

        let normalized = m.normalize();
        assert!((normalized.total_mass() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_absolute_continuity() {
        let mu = DiscreteMeasure::new(vec![0.0, 1.0, 2.0]).unwrap();
        let lambda = DiscreteMeasure::new(vec![1.0, 1.0, 1.0]).unwrap();

        assert!(mu.is_absolutely_continuous(&lambda));

        let mu2 = DiscreteMeasure::new(vec![1.0, 1.0, 1.0]).unwrap();
        let lambda2 = DiscreteMeasure::new(vec![0.0, 1.0, 1.0]).unwrap();

        assert!(!mu2.is_absolutely_continuous(&lambda2));
    }

    #[test]
    fn test_16_radon_nikodym_russian_words() {
        let graph = RussianWordGraph::example_graph();

        let mu = graph.to_measure().normalize();

        let lambda = graph.uniform_measure();

        let f = radon_nikodym(&mu, &lambda)
            .expect("Test 16 FAILED: mu should be absolutely continuous w.r.t. uniform");

        assert!(
            verify_radon_nikodym(&mu, &lambda, &f),
            "Test 16 FAILED: Radon-Nikodym property violated"
        );

        let max_idx = f
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .unwrap()
            .0;

        assert_eq!(
            graph.words[max_idx], "i",
            "Most common word should have highest Radon-Nikodym derivative"
        );

        let n = graph.words.len() as f64;
        for (i, (&f_i, &mu_i)) in f.iter().zip(&mu.weights).enumerate() {
            let expected = mu_i * n;
            assert!(
                (f_i - expected).abs() < 1e-10,
                "Test 16: f[{}] = {}, expected {}",
                i,
                f_i,
                expected
            );
        }

        let kl = kl_via_radon_nikodym(&mu, &lambda).expect("KL divergence should be computable");

        assert!(kl > 0.0, "KL divergence should be positive, got {}", kl);

        let kl_self = kl_via_radon_nikodym(&mu, &mu).unwrap();
        assert!(
            kl_self.abs() < 1e-10,
            "KL(mu || mu) should be 0, got {}",
            kl_self
        );
    }

    #[test]
    fn test_radon_nikodym_singular() {
        let mu = DiscreteMeasure::new(vec![1.0, 1.0]).unwrap();
        let lambda = DiscreteMeasure::new(vec![0.0, 1.0]).unwrap();

        let result = radon_nikodym(&mu, &lambda);
        assert!(result.is_none(), "Should fail for non-AC measures");
    }

    #[test]
    fn test_radon_nikodym_proportional() {
        let lambda = DiscreteMeasure::new(vec![0.1, 0.2, 0.3, 0.4]).unwrap();
        let mu = DiscreteMeasure::new(vec![0.2, 0.4, 0.6, 0.8]).unwrap();

        let f = radon_nikodym(&mu, &lambda).unwrap();

        for &f_i in &f {
            assert!(
                (f_i - 2.0).abs() < 1e-10,
                "Derivative should be 2, got {}",
                f_i
            );
        }
    }

    #[test]
    fn test_radon_nikodym_identity() {
        let lambda = DiscreteMeasure::new(vec![0.25, 0.25, 0.25, 0.25]).unwrap();

        let f = radon_nikodym(&lambda, &lambda).unwrap();

        for &f_i in &f {
            assert!(
                (f_i - 1.0).abs() < 1e-10,
                "Derivative should be 1, got {}",
                f_i
            );
        }
    }
}
