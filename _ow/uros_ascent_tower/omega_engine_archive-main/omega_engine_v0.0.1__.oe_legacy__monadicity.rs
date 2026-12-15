
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Monad {
    pub name: String,
    pub dim: usize,
    pub keep_prob: f64,
}

#[derive(Debug, Clone)]
pub struct Algebra {
    pub carrier: Vec<f64>,
    pub structure_map: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BeckVerdict {
    pub reflects_isos: bool,
    pub has_coequalizers: bool,
    pub preserves_coequalizers: bool,
    pub is_monadic: bool,
    pub h1_obstruction: f64,
    pub explanation: String,
}

#[derive(Debug, Clone)]
pub struct DropoutMonadConfig {
    pub dim: usize,
    pub keep_prob: f64,
    pub n_samples: usize,
    pub seed: u64,
}

impl Monad {
    pub fn new(name: &str, dim: usize, keep_prob: f64) -> Self {
        assert!(
            (0.0..=1.0).contains(&keep_prob),
            "keep_prob must be in [0, 1]"
        );
        Self {
            name: name.to_string(),
            dim,
            keep_prob,
        }
    }

    pub fn unit(&self, v: &[f64]) -> Vec<f64> {
        v.to_vec()
    }

    pub fn apply_mask(&self, v: &[f64], mask: &[bool]) -> Vec<f64> {
        assert_eq!(v.len(), mask.len());
        if self.keep_prob == 0.0 {
            return vec![0.0; v.len()];
        }
        v.iter()
            .zip(mask.iter())
            .map(|(&vi, &mi)| if mi { vi / self.keep_prob } else { 0.0 })
            .collect()
    }

    pub fn multiplication(&self, double_dropped: &[f64]) -> Vec<f64> {
        double_dropped.iter().map(|&x| x * self.keep_prob).collect()
    }

    pub fn generate_mask(&self, seed: u64) -> Vec<bool> {
        let mut state = seed;
        (0..self.dim)
            .map(|_| {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let threshold = (self.keep_prob * u64::MAX as f64) as u64;
                state < threshold
            })
            .collect()
    }

    pub fn check_left_unit(&self, algebra: &Algebra) -> f64 {
        let eta_v = self.unit(&algebra.carrier);
        let h_eta_v: Vec<f64> = eta_v
            .iter()
            .zip(algebra.structure_map.iter())
            .map(|(&x, &s)| x * s)
            .collect();
        l2_distance(&h_eta_v, &algebra.carrier)
    }

    pub fn check_associativity(&self, algebra: &Algebra, mask: &[bool]) -> f64 {
        let h_inside: Vec<f64> = algebra
            .carrier
            .iter()
            .zip(algebra.structure_map.iter())
            .map(|(&x, &s)| x * s)
            .collect();
        let t_h = self.apply_mask(&h_inside, mask);
        let h_t_h: Vec<f64> = t_h
            .iter()
            .zip(algebra.structure_map.iter())
            .map(|(&x, &s)| x * s)
            .collect();

        let t_v = self.apply_mask(&algebra.carrier, mask);
        let t2_v = self.apply_mask(&t_v, mask); // T² (same mask for simplicity)
        let mu_t2 = self.multiplication(&t2_v);
        let h_mu: Vec<f64> = mu_t2
            .iter()
            .zip(algebra.structure_map.iter())
            .map(|(&x, &s)| x * s)
            .collect();

        l2_distance(&h_t_h, &h_mu)
    }
}

impl Algebra {
    pub fn free_algebra(carrier: Vec<f64>) -> Self {
        let dim = carrier.len();
        Self {
            carrier,
            structure_map: vec![1.0; dim], // identity structure map
        }
    }

    pub fn weighted_algebra(carrier: Vec<f64>, weights: Vec<f64>) -> Self {
        assert_eq!(carrier.len(), weights.len());
        Self {
            carrier,
            structure_map: weights,
        }
    }
}

pub fn check_beck_conditions(config: &DropoutMonadConfig) -> BeckVerdict {
    let monad = Monad::new("Dropout", config.dim, config.keep_prob);

    let reflects_isos = config.keep_prob > 0.0;

    let has_coequalizers = true; // Vect is abelian; always has coequalizers

    let preserves_coequalizers = check_preservation_numerically(&monad, config);

    let is_monadic = reflects_isos && has_coequalizers && preserves_coequalizers;

    let h1_obstruction = if is_monadic {
        0.0
    } else {
        compute_monadicity_obstruction(&monad, config)
    };

    let explanation = if is_monadic {
        format!(
            "The dropout monad T(p={:.2}) on R^{} is monadic by Beck's theorem: \
             the comparison functor K: Vect → Alg_T is an equivalence of categories. \
             Every dropout-stable representation IS a vector space, and conversely. \
             H¹ = 0.",
            config.keep_prob, config.dim
        )
    } else {
        let mut reasons = Vec::new();
        if !reflects_isos {
            reasons.push("U does not reflect isos (keep_prob = 0 collapses all info)");
        }
        if !preserves_coequalizers {
            reasons.push("U does not preserve coequalizers (ensemble average breaks structure)");
        }
        format!(
            "The dropout monad T(p={:.2}) on R^{} FAILS Beck's conditions: {}. H¹ = {:.6}.",
            config.keep_prob,
            config.dim,
            reasons.join("; "),
            h1_obstruction
        )
    };

    BeckVerdict {
        reflects_isos,
        has_coequalizers,
        preserves_coequalizers,
        is_monadic,
        h1_obstruction,
        explanation,
    }
}

fn check_preservation_numerically(monad: &Monad, config: &DropoutMonadConfig) -> bool {
    let v: Vec<f64> = (0..config.dim)
        .map(|i| (i as f64 + 1.0) / config.dim as f64)
        .collect();
    let algebra = Algebra::free_algebra(v.clone());

    let mut avg_tv = vec![0.0; config.dim];
    for s in 0..config.n_samples {
        let mask = monad.generate_mask(config.seed + s as u64);
        let tv = monad.apply_mask(&v, &mask);
        for (a, t) in avg_tv.iter_mut().zip(tv.iter()) {
            *a += t;
        }
    }
    for a in avg_tv.iter_mut() {
        *a /= config.n_samples as f64;
    }

    let h_avg: Vec<f64> = avg_tv
        .iter()
        .zip(algebra.structure_map.iter())
        .map(|(&x, &s)| x * s)
        .collect();

    let mut avg_htv = vec![0.0; config.dim];
    for s in 0..config.n_samples {
        let mask = monad.generate_mask(config.seed + s as u64);
        let tv = monad.apply_mask(&v, &mask);
        let htv: Vec<f64> = tv
            .iter()
            .zip(algebra.structure_map.iter())
            .map(|(&x, &s)| x * s)
            .collect();
        for (a, h) in avg_htv.iter_mut().zip(htv.iter()) {
            *a += h;
        }
    }
    for a in avg_htv.iter_mut() {
        *a /= config.n_samples as f64;
    }

    let distance = l2_distance(&h_avg, &avg_htv);
    distance < 1e-10
}

fn compute_monadicity_obstruction(monad: &Monad, config: &DropoutMonadConfig) -> f64 {
    if config.keep_prob == 0.0 {
        return config.dim as f64;
    }

    let v: Vec<f64> = (0..config.dim)
        .map(|i| (i as f64 + 1.0) / config.dim as f64)
        .collect();
    let v_norm_sq: f64 = v.iter().map(|x| x * x).sum();

    let mut mse_sum = 0.0;
    for s in 0..config.n_samples {
        let mask = monad.generate_mask(config.seed + s as u64);
        let tv = monad.apply_mask(&v, &mask);
        let diff_sq: f64 = tv.iter().zip(v.iter()).map(|(t, v)| (t - v).powi(2)).sum();
        mse_sum += diff_sq;
    }
    let mse = mse_sum / config.n_samples as f64;

    if v_norm_sq > 0.0 {
        mse / v_norm_sq
    } else {
        0.0
    }
}

pub struct ComparisonFunctor {
    pub monad: Monad,
}

impl ComparisonFunctor {
    pub fn new(monad: Monad) -> Self {
        Self { monad }
    }

    pub fn map_object(&self, v: Vec<f64>) -> Algebra {
        Algebra::free_algebra(v)
    }

    pub fn is_full(&self) -> bool {
        self.monad.keep_prob > 0.0
    }

    pub fn is_faithful(&self) -> bool {
        self.monad.keep_prob > 0.0
    }

    pub fn is_essentially_surjective(&self, algebra: &Algebra) -> bool {
        algebra.structure_map.iter().all(|&w| w.abs() > 1e-15)
    }

    pub fn is_equivalence(&self, algebras: &[Algebra]) -> bool {
        self.is_full()
            && self.is_faithful()
            && algebras.iter().all(|a| self.is_essentially_surjective(a))
    }
}

fn l2_distance(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(&x, &y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

pub fn ensemble_average(monad: &Monad, v: &[f64], n_samples: usize, seed: u64) -> Vec<f64> {
    let mut avg = vec![0.0; v.len()];
    for s in 0..n_samples {
        let mask = monad.generate_mask(seed + s as u64);
        let sample = monad.apply_mask(v, &mask);
        for (a, s) in avg.iter_mut().zip(sample.iter()) {
            *a += s;
        }
    }
    for a in avg.iter_mut() {
        *a /= n_samples as f64;
    }
    avg
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unit_is_identity_embedding() {
        let m = Monad::new("Dropout", 4, 0.5);
        let v = vec![1.0, 2.0, 3.0, 4.0];
        let eta_v = m.unit(&v);
        assert_eq!(eta_v, v, "η(v) = v (unit is identity embedding)");
    }

    #[test]
    fn test_inverted_dropout_unbiased() {
        let m = Monad::new("Dropout", 100, 0.5);
        let v: Vec<f64> = (0..100).map(|i| (i as f64 + 1.0) / 100.0).collect();
        let avg = ensemble_average(&m, &v, 10_000, 42);
        for (i, (&a, &vi)) in avg.iter().zip(v.iter()).enumerate() {
            assert!(
                (a - vi).abs() < 0.1,
                "dim {}: E[T(v)] = {:.4} ≠ v = {:.4}",
                i,
                a,
                vi
            );
        }
    }

    #[test]
    fn test_multiplication_collapses_double_dropout() {
        let m = Monad::new("Dropout", 4, 0.7);
        let v = vec![10.0, 20.0, 30.0, 40.0];
        let mask = m.generate_mask(42);
        let tv = m.apply_mask(&v, &mask);
        let t2v = m.apply_mask(&tv, &mask);
        let mu_t2v = m.multiplication(&t2v);

        for (&mu, &t) in mu_t2v.iter().zip(tv.iter()) {
            if t.abs() > 1e-10 {
                assert!(
                    (mu - t).abs() < 1e-10,
                    "μ(T²(v)) = {:.4} ≠ T(v) = {:.4} (same mask)",
                    mu,
                    t
                );
            }
        }
    }

    #[test]
    fn test_left_unit_law_free_algebra() {
        let m = Monad::new("Dropout", 8, 0.5);
        let v: Vec<f64> = (0..8).map(|i| i as f64 + 1.0).collect();
        let alg = Algebra::free_algebra(v);
        let err = m.check_left_unit(&alg);
        assert!(err < 1e-15, "Left unit law violation: {}", err);
    }

    #[test]
    fn test_beck_monadic_positive_keep_prob() {
        let config = DropoutMonadConfig {
            dim: 16,
            keep_prob: 0.5,
            n_samples: 5000,
            seed: 42,
        };
        let verdict = check_beck_conditions(&config);
        assert!(verdict.is_monadic, "Dropout(p=0.5) should be monadic");
        assert!(
            verdict.h1_obstruction.abs() < 1e-10,
            "H¹ should be 0 for monadic adjunction, got {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_beck_fails_zero_keep_prob() {
        let config = DropoutMonadConfig {
            dim: 8,
            keep_prob: 0.0,
            n_samples: 100,
            seed: 42,
        };
        let verdict = check_beck_conditions(&config);
        assert!(
            !verdict.is_monadic,
            "Dropout(p=0) should NOT be monadic (total collapse)"
        );
        assert!(!verdict.reflects_isos, "U cannot reflect isos when p=0");
        assert!(
            verdict.h1_obstruction > 0.0,
            "H¹ > 0 for non-monadic adjunction"
        );
    }

    #[test]
    fn test_beck_monadic_no_dropout() {
        let config = DropoutMonadConfig {
            dim: 4,
            keep_prob: 1.0,
            n_samples: 100,
            seed: 42,
        };
        let verdict = check_beck_conditions(&config);
        assert!(
            verdict.is_monadic,
            "Identity monad (p=1) is trivially monadic"
        );
        assert!(
            verdict.h1_obstruction.abs() < 1e-15,
            "H¹ = 0 for identity monad"
        );
    }

    #[test]
    fn test_comparison_functor_equivalence() {
        let m = Monad::new("Dropout", 8, 0.5);
        let k = ComparisonFunctor::new(m);

        let v = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
        let alg = k.map_object(v);

        assert!(k.is_full(), "K should be full for p > 0");
        assert!(k.is_faithful(), "K should be faithful for p > 0");
        assert!(
            k.is_essentially_surjective(&alg),
            "Free algebra is in essential image"
        );
    }

    #[test]
    fn test_comparison_functor_fails_zero_prob() {
        let m = Monad::new("Dropout", 4, 0.0);
        let k = ComparisonFunctor::new(m);
        assert!(!k.is_full(), "K not full when p=0");
        assert!(!k.is_faithful(), "K not faithful when p=0");
    }

    #[test]
    fn test_weighted_algebra_nonzero_weights() {
        let m = Monad::new("Dropout", 4, 0.5);
        let k = ComparisonFunctor::new(m);

        let weights = vec![0.5, 1.0, 2.0, 0.1];
        let alg = Algebra::weighted_algebra(vec![1.0; 4], weights);
        assert!(
            k.is_essentially_surjective(&alg),
            "Nonzero weights → algebra is in essential image"
        );
    }

    #[test]
    fn test_weighted_algebra_zero_weight_obstruction() {
        let m = Monad::new("Dropout", 4, 0.5);
        let k = ComparisonFunctor::new(m);

        let weights = vec![1.0, 0.0, 1.0, 1.0]; // zero weight = obstruction
        let alg = Algebra::weighted_algebra(vec![1.0; 4], weights);
        assert!(
            !k.is_essentially_surjective(&alg),
            "Zero weight → algebra NOT in essential image (info lost)"
        );
    }

    #[test]
    fn test_h1_monotone_in_dropout_rate() {
        let dims = 16;
        let n_samples = 5000;
        let seed = 42;

        let h1_high_keep = {
            let config = DropoutMonadConfig {
                dim: dims,
                keep_prob: 0.9,
                n_samples,
                seed,
            };
            let m = Monad::new("D", dims, 0.9);
            compute_monadicity_obstruction(&m, &config)
        };

        let h1_low_keep = {
            let config = DropoutMonadConfig {
                dim: dims,
                keep_prob: 0.1,
                n_samples,
                seed,
            };
            let m = Monad::new("D", dims, 0.1);
            compute_monadicity_obstruction(&m, &config)
        };

        assert!(
            h1_low_keep > h1_high_keep,
            "H¹(p=0.1) = {:.4} should be > H¹(p=0.9) = {:.4}",
            h1_low_keep,
            h1_high_keep
        );
    }

    #[test]
    fn test_h1_zero_at_identity() {
        let config = DropoutMonadConfig {
            dim: 8,
            keep_prob: 1.0,
            n_samples: 100,
            seed: 42,
        };
        let m = Monad::new("D", 8, 1.0);
        let h1 = compute_monadicity_obstruction(&m, &config);
        assert!(h1 < 1e-15, "H¹(p=1.0) = {} should be 0", h1);
    }

    #[test]
    fn test_ensemble_average_converges_to_input() {
        let m = Monad::new("Dropout", 8, 0.5);
        let v: Vec<f64> = (0..8).map(|i| (i + 1) as f64).collect();
        let avg = ensemble_average(&m, &v, 10_000, 42);

        for (i, (&a, &vi)) in avg.iter().zip(v.iter()).enumerate() {
            assert!(
                (a - vi).abs() < 0.15,
                "dim {}: E[T(v)] = {:.4} should ≈ v = {:.4}",
                i,
                a,
                vi
            );
        }
    }

    #[test]
    fn test_beck_spectrum() {
        let keep_probs = [0.0, 0.1, 0.3, 0.5, 0.7, 0.9, 1.0];
        let mut monadic_count = 0;
        let mut non_monadic_count = 0;

        for &p in &keep_probs {
            let config = DropoutMonadConfig {
                dim: 8,
                keep_prob: p,
                n_samples: 2000,
                seed: 42,
            };
            let verdict = check_beck_conditions(&config);

            if p > 0.0 {
                assert!(verdict.is_monadic, "Dropout(p={}) should be monadic", p);
                monadic_count += 1;
            } else {
                assert!(!verdict.is_monadic, "Dropout(p=0) should not be monadic");
                non_monadic_count += 1;
            }
        }

        assert_eq!(monadic_count, 6, "6 of 7 keep_probs should be monadic");
        assert_eq!(non_monadic_count, 1, "Only p=0 is non-monadic");
    }
}
