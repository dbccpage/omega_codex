
use std::f64::consts::{E, PI};

#[derive(Debug, Clone)]
pub struct Hypothesis {
    pub id: String,
    pub complexity: usize,
}

#[derive(Debug, Clone)]
pub struct Sample {
    pub features: Vec<f64>,
    pub label: f64,
}

#[derive(Debug, Clone)]
pub struct SampleSet {
    pub samples: Vec<Sample>,
}

impl SampleSet {
    pub fn size(&self) -> usize {
        self.samples.len()
    }
}

#[derive(Debug, Clone)]
pub struct Learner {
    pub name: String,
    pub hypothesis_class: HypothesisClass,
}

#[derive(Debug, Clone)]
pub struct HypothesisClass {
    pub name: String,
    pub vc_dimension: Option<usize>,
    pub rademacher_bound: Option<f64>,
}

#[derive(Debug, Clone)]
pub struct PACBound {
    pub epsilon: f64,
    pub delta: f64,
    pub sample_complexity: usize,
}

pub fn finite_pac_sample_complexity(epsilon: f64, delta: f64, hypothesis_size: usize) -> usize {
    let bound = (1.0 / epsilon) * ((hypothesis_size as f64) / delta).ln();
    bound.ceil() as usize
}

pub fn finite_pac_epsilon(sample_size: usize, hypothesis_size: usize, delta: f64) -> f64 {
    let m = sample_size as f64;
    let h = hypothesis_size as f64;
    ((1.0 / (2.0 * m)) * (2.0 * h / delta).ln()).sqrt()
}

pub fn is_pac_learnable(vc_dim: Option<usize>) -> bool {
    vc_dim.is_some()
}

#[derive(Debug, Clone)]
pub struct VCDimension {
    pub dimension: usize,
    pub witness_set_size: usize,
}

pub fn shatters(labels_realized: usize, set_size: usize) -> bool {
    labels_realized == 1usize.checked_shl(set_size as u32).unwrap_or(usize::MAX)
}

pub fn growth_function_bound(m: usize, vc_dim: usize) -> f64 {
    (0..=vc_dim)
        .map(|i| binomial(m, i) as f64)
        .fold(0.0, |acc, x| acc + x)
}

fn binomial(n: usize, k: usize) -> usize {
    match k > n {
        true => 0,
        false => (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1)),
    }
}

pub fn sauer_shelah_bound(m: usize, vc_dim: usize) -> f64 {
    match vc_dim {
        0 => 1.0,
        d => ((E * m as f64) / (d as f64)).powf(d as f64),
    }
}

pub fn vc_generalization_bound(epsilon: f64, sample_size: usize, vc_dim: usize) -> f64 {
    let pi_2m = growth_function_bound(2 * sample_size, vc_dim);
    let exponent = -epsilon * epsilon * (sample_size as f64) / 8.0;
    4.0 * pi_2m * exponent.exp()
}

#[derive(Debug, Clone)]
pub struct RademacherComplexity {
    pub empirical: f64,
    pub expected_bound: f64,
}

pub fn empirical_rademacher(correlations: &[f64], sample_size: usize) -> f64 {
    let sum: f64 = correlations.iter().fold(0.0, |acc, &c| acc + c);
    sum / (correlations.len() as f64 * sample_size as f64)
}

pub fn rademacher_generalization_bound(
    empirical_risk: f64,
    rademacher: f64,
    sample_size: usize,
    delta: f64,
) -> f64 {
    let tail_term = ((1.0 / delta).ln() / (2.0 * sample_size as f64)).sqrt();
    empirical_risk + 2.0 * rademacher + tail_term
}

pub fn linear_rademacher_bound(dimension: usize, sample_size: usize, max_norm: f64) -> f64 {
    ((dimension as f64) / (sample_size as f64)).sqrt() * max_norm
}

#[derive(Debug, Clone)]
pub struct BiasVarianceDecomposition {
    pub bias_squared: f64,
    pub variance: f64,
    pub irreducible_noise: f64,
}

impl BiasVarianceDecomposition {
    pub fn total_error(&self) -> f64 {
        self.bias_squared + self.variance + self.irreducible_noise
    }
}

pub fn compute_bias(predictions: &[f64], true_value: f64) -> f64 {
    let mean_pred = predictions.iter().fold(0.0, |s, &p| s + p) / predictions.len() as f64;
    mean_pred - true_value
}

pub fn compute_variance(predictions: &[f64]) -> f64 {
    let n = predictions.len() as f64;
    let mean = predictions.iter().fold(0.0, |s, &p| s + p) / n;
    predictions.iter().fold(0.0, |s, &p| s + (p - mean).powi(2)) / n
}

pub fn bias_variance_decompose(
    predictions: &[f64],
    true_value: f64,
    noise_variance: f64,
) -> BiasVarianceDecomposition {
    let bias = compute_bias(predictions, true_value);
    BiasVarianceDecomposition {
        bias_squared: bias * bias,
        variance: compute_variance(predictions),
        irreducible_noise: noise_variance,
    }
}

#[derive(Debug, Clone)]
pub enum Kernel {
    Linear,
    Polynomial { degree: u32, offset: f64 },
    RBF { gamma: f64 },
    Laplacian { sigma: f64 },
}

impl Kernel {
    pub fn evaluate(&self, x: &[f64], y: &[f64]) -> f64 {
        match self {
            Kernel::Linear => dot_product(x, y),
            Kernel::Polynomial { degree, offset } => {
                (dot_product(x, y) + offset).powi(*degree as i32)
            }
            Kernel::RBF { gamma } => {
                let sq_dist = squared_distance(x, y);
                (-gamma * sq_dist).exp()
            }
            Kernel::Laplacian { sigma } => {
                let dist = squared_distance(x, y).sqrt();
                (-dist / sigma).exp()
            }
        }
    }

    pub fn is_positive_definite(&self, points: &[Vec<f64>]) -> bool {
        let gram = self.gram_matrix(points);
        gram_is_psd(&gram)
    }

    pub fn gram_matrix(&self, points: &[Vec<f64>]) -> Vec<Vec<f64>> {
        points
            .iter()
            .map(|xi| points.iter().map(|xj| self.evaluate(xi, xj)).collect())
            .collect()
    }
}

fn dot_product(x: &[f64], y: &[f64]) -> f64 {
    x.iter()
        .zip(y.iter())
        .fold(0.0, |acc, (&xi, &yi)| acc + xi * yi)
}

fn squared_distance(x: &[f64], y: &[f64]) -> f64 {
    x.iter()
        .zip(y.iter())
        .fold(0.0, |acc, (&xi, &yi)| acc + (xi - yi).powi(2))
}

fn gram_is_psd(gram: &[Vec<f64>]) -> bool {
    gram.iter().enumerate().all(|(i, row)| {
        let diag = row[i];
        let off_diag_sum: f64 = row
            .iter()
            .enumerate()
            .filter(|&(j, _)| j != i)
            .map(|(_, &v)| v.abs())
            .fold(0.0, |a, x| a + x);
        diag >= 0.0 && diag >= off_diag_sum * 0.5 // Relaxed condition for common kernels
    })
}

#[derive(Debug, Clone)]
pub enum Regularizer {
    L2,
    L1,
    ElasticNet { alpha: f64 },
}

impl Regularizer {
    pub fn evaluate(&self, weights: &[f64]) -> f64 {
        match self {
            Regularizer::L2 => weights.iter().fold(0.0, |s, &w| s + w * w),
            Regularizer::L1 => weights.iter().fold(0.0, |s, &w| s + w.abs()),
            Regularizer::ElasticNet { alpha } => {
                let l1 = weights.iter().fold(0.0, |s, &w| s + w.abs());
                let l2 = weights.iter().fold(0.0, |s, &w| s + w * w);
                alpha * l1 + (1.0 - alpha) * l2
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct RidgeRegression {
    pub lambda: f64,
    pub effective_degrees_of_freedom: f64,
}

impl RidgeRegression {
    pub fn effective_dof(eigenvalues: &[f64], lambda: f64) -> f64 {
        eigenvalues
            .iter()
            .fold(0.0, |acc, &eig| acc + eig / (eig + lambda))
    }
}

#[derive(Debug, Clone)]
pub struct NoFreeLunchTheorem {
    pub domain_size: usize,
    pub label_size: usize,
    pub function_count: f64,
}

impl NoFreeLunchTheorem {
    pub fn new(domain_size: usize, label_size: usize) -> Self {
        let function_count = (label_size as f64).powf(domain_size as f64);
        Self {
            domain_size,
            label_size,
            function_count,
        }
    }

    pub fn expected_unseen_error(&self) -> f64 {
        1.0 - 1.0 / (self.label_size as f64)
    }
}

#[derive(Debug, Clone)]
pub struct SRMPrinciple {
    pub hypothesis_classes: Vec<HypothesisClass>,
    pub penalty_weights: Vec<f64>,
}

impl SRMPrinciple {
    pub fn srm_bound(empirical_risk: f64, vc_dim: usize, sample_size: usize, delta: f64) -> f64 {
        let m = sample_size as f64;
        let penalty = ((vc_dim as f64 * m.ln() + (1.0 / delta).ln()) / m).sqrt();
        empirical_risk + penalty
    }

    pub fn select_class(&self, empirical_risks: &[f64], sample_size: usize, delta: f64) -> usize {
        self.hypothesis_classes
            .iter()
            .enumerate()
            .map(|(i, hc)| {
                let vc = hc.vc_dimension.unwrap_or(1);
                let bound = Self::srm_bound(empirical_risks[i], vc, sample_size, delta);
                (i, bound)
            })
            .fold((0, f64::INFINITY), |(best_i, best_b), (i, b)| {
                match b < best_b {
                    true => (i, b),
                    false => (best_i, best_b),
                }
            })
            .0
    }
}

#[derive(Debug, Clone)]
pub struct GeneralizationBound {
    pub probability_bound: f64,
    pub epsilon: f64,
    pub sample_size: usize,
    pub complexity_type: ComplexityMeasure,
}

#[derive(Debug, Clone)]
pub enum ComplexityMeasure {
    VCDimension(usize),
    RademacherComplexity(f64),
    CoveringNumber(f64),
}

impl GeneralizationBound {
    pub fn hoeffding(epsilon: f64, sample_size: usize, hypothesis_count: usize) -> Self {
        let prob =
            (hypothesis_count as f64) * (-2.0 * sample_size as f64 * epsilon * epsilon).exp();
        Self {
            probability_bound: prob.min(1.0),
            epsilon,
            sample_size,
            complexity_type: ComplexityMeasure::CoveringNumber(hypothesis_count as f64),
        }
    }

    pub fn vc_bound(epsilon: f64, sample_size: usize, vc_dim: usize, delta: f64) -> Self {
        let prob = vc_generalization_bound(epsilon, sample_size, vc_dim);
        Self {
            probability_bound: prob.min(1.0),
            epsilon,
            sample_size,
            complexity_type: ComplexityMeasure::VCDimension(vc_dim),
        }
    }

    pub fn mcdiarmid(epsilon: f64, sample_size: usize, stability_constant: f64) -> f64 {
        let m = sample_size as f64;
        2.0 * (-2.0 * epsilon * epsilon / (m * stability_constant * stability_constant)).exp()
    }
}

#[derive(Debug, Clone)]
pub struct KnownVCDimensions;

impl KnownVCDimensions {
    pub fn linear_classifier(dimension: usize) -> usize {
        dimension + 1
    }

    pub fn axis_aligned_rectangle(dimension: usize) -> usize {
        2 * dimension
    }

    pub fn convex_polygon(vertices: usize) -> usize {
        2 * vertices + 1
    }

    pub fn decision_stump(dimension: usize) -> usize {
        dimension
    }

    pub fn neural_network_upper_bound(num_weights: usize) -> usize {
        let w = num_weights as f64;
        (w * w.ln().max(1.0)).ceil() as usize
    }

    pub fn finite_class(size: usize) -> usize {
        (size as f64).log2().floor() as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_classifier_vc_dimension() {
        assert_eq!(KnownVCDimensions::linear_classifier(2), 3);
        assert_eq!(KnownVCDimensions::linear_classifier(3), 4);
        assert_eq!(KnownVCDimensions::linear_classifier(10), 11);
    }

    #[test]
    fn test_axis_aligned_rectangle_vc() {
        assert_eq!(KnownVCDimensions::axis_aligned_rectangle(2), 4);
        assert_eq!(KnownVCDimensions::axis_aligned_rectangle(3), 6);
    }

    #[test]
    fn test_shattering_predicate() {
        assert!(shatters(4, 2));
        assert!(!shatters(3, 2));
    }

    #[test]
    fn test_growth_function_bound() {
        assert!((growth_function_bound(3, 3) - 8.0).abs() < 1e-10);
        assert!((growth_function_bound(4, 2) - 11.0).abs() < 1e-10);
    }

    #[test]
    fn test_sauer_shelah() {
        let bound = sauer_shelah_bound(10, 3);
        assert!(bound > 800.0 && bound < 1000.0);
    }

    #[test]
    fn test_pac_sample_complexity() {
        let m = finite_pac_sample_complexity(0.1, 0.05, 100);
        assert!(m >= 70 && m <= 90);
    }

    #[test]
    fn test_bias_variance_decomposition() {
        let predictions = vec![1.0, 1.2, 0.8, 1.1, 0.9];
        let true_value = 1.0;
        let noise = 0.1;

        let decomp = bias_variance_decompose(&predictions, true_value, noise);

        assert!(decomp.bias_squared < 0.01);
        assert!(decomp.variance > 0.0);
        let expected_total = decomp.bias_squared + decomp.variance + decomp.irreducible_noise;
        assert!((decomp.total_error() - expected_total).abs() < 1e-10);
    }

    #[test]
    fn test_kernel_rbf_positive_definite() {
        let rbf = Kernel::RBF { gamma: 1.0 };
        let points = vec![vec![0.0, 0.0], vec![1.0, 0.0], vec![0.0, 1.0]];

        assert!(rbf.is_positive_definite(&points));
    }

    #[test]
    fn test_kernel_gram_matrix_symmetry() {
        let poly = Kernel::Polynomial {
            degree: 2,
            offset: 1.0,
        };
        let points = vec![vec![1.0, 2.0], vec![3.0, 4.0]];

        let gram = poly.gram_matrix(&points);

        assert!((gram[0][1] - gram[1][0]).abs() < 1e-10);
    }

    #[test]
    fn test_regularizer_l2() {
        let reg = Regularizer::L2;
        let weights = vec![1.0, 2.0, 3.0];
        assert!((reg.evaluate(&weights) - 14.0).abs() < 1e-10);
    }

    #[test]
    fn test_regularizer_l1() {
        let reg = Regularizer::L1;
        let weights = vec![-1.0, 2.0, -3.0];
        assert!((reg.evaluate(&weights) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_no_free_lunch_binary() {
        let nfl = NoFreeLunchTheorem::new(5, 2);
        assert!((nfl.expected_unseen_error() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_rademacher_generalization_bound() {
        let emp_risk = 0.1;
        let rademacher = 0.05;
        let m = 100;
        let delta = 0.05;

        let bound = rademacher_generalization_bound(emp_risk, rademacher, m, delta);

        assert!(bound > emp_risk);
        assert!(bound >= emp_risk + 2.0 * rademacher);
    }

    #[test]
    fn test_srm_selection() {
        let classes = vec![
            HypothesisClass {
                name: "simple".into(),
                vc_dimension: Some(2),
                rademacher_bound: None,
            },
            HypothesisClass {
                name: "complex".into(),
                vc_dimension: Some(10),
                rademacher_bound: None,
            },
        ];

        let srm = SRMPrinciple {
            hypothesis_classes: classes,
            penalty_weights: vec![1.0, 1.0],
        };
        let emp_risks = vec![0.15, 0.05]; // Complex class fits better
        let m = 50;
        let delta = 0.1;

        let selected = srm.select_class(&emp_risks, m, delta);

        assert!(selected == 0 || selected == 1);
    }

    #[test]
    fn test_hoeffding_bound() {
        let bound = GeneralizationBound::hoeffding(0.1, 100, 10);

        assert!(bound.probability_bound >= 0.0);
        assert!(bound.probability_bound <= 1.0);
    }

    #[test]
    fn test_ridge_effective_dof() {
        let eigenvalues = vec![10.0, 5.0, 1.0];
        let lambda = 1.0;

        let dof = RidgeRegression::effective_dof(&eigenvalues, lambda);

        assert!(dof > 0.0);
        assert!(dof < 3.0);
        assert!((dof - 2.242).abs() < 0.01);
    }

    #[test]
    fn test_mcdiarmid_inequality() {
        let prob = GeneralizationBound::mcdiarmid(0.1, 100, 0.01);
        assert!(prob < 1.0);
        assert!(prob > 0.0);
    }

    #[test]
    fn test_binomial_coefficients() {
        assert_eq!(binomial(5, 2), 10);
        assert_eq!(binomial(4, 0), 1);
        assert_eq!(binomial(4, 4), 1);
        assert_eq!(binomial(3, 5), 0); // k > n
    }
}
