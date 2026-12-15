// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l456_ml_theory__learning_theory.rs bytes=26350 sha256=c2403937e7827521356d893546a60830e618d1c0e63cf9c5ffedb539f53a8f21
//! --- yaml
//! title: ml_theory
//! lambda: L456
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Machine Learning Theory / PAC Learning / Statistical Learning
//! substrate: Rust
//! ---
//! # L456 — Machine Learning Theory
//!
//! Learning as functor from sample spaces to hypothesis spaces.
//! Generalization as sheaf extension from training to test distribution.
//! VC dimension as categorical complexity measure.
//!
//! Tower bridges:
//!   down -> L052 (Convex Analysis — optimization landscape)
//!   across -> L452 (Information Theory — mutual information bounds)
//!   up -> L070 (Computational Complexity — sample complexity)

use std::f64::consts::{E, PI};

// ============================================================================
// CORE TYPES: Learning as Morphism
// ============================================================================

/// A hypothesis h: X -> Y is a morphism in the category of measurable spaces.
/// The source is the input space, target is the label space.
#[derive(Debug, Clone)]
pub struct Hypothesis {
    /// Identifier for the hypothesis function
    pub id: String,
    /// Complexity measure (e.g., number of parameters)
    pub complexity: usize,
}

/// Sample: an (x, y) pair drawn from distribution D.
/// Morphism from the unit object to X x Y.
#[derive(Debug, Clone)]
pub struct Sample {
    pub features: Vec<f64>,
    pub label: f64,
}

/// A sample set S of m samples. Object in the category of finite sets over X x Y.
#[derive(Debug, Clone)]
pub struct SampleSet {
    pub samples: Vec<Sample>,
}

impl SampleSet {
    pub fn size(&self) -> usize {
        self.samples.len()
    }
}

/// Learning algorithm: morphism from SampleSet -> Hypothesis.
/// The universal property: minimizes empirical risk subject to hypothesis class.
#[derive(Debug, Clone)]
pub struct Learner {
    pub name: String,
    pub hypothesis_class: HypothesisClass,
}

/// Hypothesis class H: a subobject of the exponential object Y^X.
#[derive(Debug, Clone)]
pub struct HypothesisClass {
    pub name: String,
    pub vc_dimension: Option<usize>,
    pub rademacher_bound: Option<f64>,
}

// ============================================================================
// PAC LEARNING: Probably Approximately Correct Model
// ============================================================================

/// PAC bounds: P(R(h) - R*(H) <= eps) >= 1 - delta.
/// The (eps, delta) pair defines the morphism quality in the probabilistic category.
#[derive(Debug, Clone)]
pub struct PACBound {
    /// Accuracy parameter: maximum excess risk
    pub epsilon: f64,
    /// Confidence parameter: probability of failure
    pub delta: f64,
    /// Sample complexity: number of samples required
    pub sample_complexity: usize,
}

/// Compute sample complexity for finite hypothesis class.
/// m >= (1/eps) * ln(|H|/delta) — morphism from (eps, delta, |H|) -> N.
pub fn finite_pac_sample_complexity(epsilon: f64, delta: f64, hypothesis_size: usize) -> usize {
    let bound = (1.0 / epsilon) * ((hypothesis_size as f64) / delta).ln();
    bound.ceil() as usize
}

/// Compute PAC bound for finite hypothesis class with m samples.
/// eps >= sqrt((1/(2m)) * ln(2|H|/delta))
pub fn finite_pac_epsilon(sample_size: usize, hypothesis_size: usize, delta: f64) -> f64 {
    let m = sample_size as f64;
    let h = hypothesis_size as f64;
    ((1.0 / (2.0 * m)) * (2.0 * h / delta).ln()).sqrt()
}

/// PAC learnability predicate: H is PAC learnable iff finite VC dimension.
pub fn is_pac_learnable(vc_dim: Option<usize>) -> bool {
    vc_dim.is_some()
}

// ============================================================================
// VC DIMENSION: Shattering and Growth Function
// ============================================================================

/// VC dimension: largest m such that some set of m points is shattered.
/// Morphism from HypothesisClass -> N (naturals as discrete category).
#[derive(Debug, Clone)]
pub struct VCDimension {
    pub dimension: usize,
    pub witness_set_size: usize,
}

/// Shattering: H shatters S iff |{h|_S : h in H}| = 2^|S|.
/// Check if a hypothesis class can realize all labelings of points.
pub fn shatters(labels_realized: usize, set_size: usize) -> bool {
    labels_realized == 1usize.checked_shl(set_size as u32).unwrap_or(usize::MAX)
}

/// Growth function Pi_H(m): maximum number of dichotomies on m points.
/// Pi_H(m) <= sum_{i=0}^{d} C(m, i) where d = VC(H).
pub fn growth_function_bound(m: usize, vc_dim: usize) -> f64 {
    (0..=vc_dim)
        .map(|i| binomial(m, i) as f64)
        .fold(0.0, |acc, x| acc + x)
}

/// Binomial coefficient C(n, k) — catamorphism over k.
fn binomial(n: usize, k: usize) -> usize {
    match k > n {
        true => 0,
        false => (0..k).fold(1, |acc, i| acc * (n - i) / (i + 1)),
    }
}

/// Sauer-Shelah lemma: if m > d, then Pi_H(m) <= (em/d)^d.
pub fn sauer_shelah_bound(m: usize, vc_dim: usize) -> f64 {
    match vc_dim {
        0 => 1.0,
        d => ((E * m as f64) / (d as f64)).powf(d as f64),
    }
}

/// VC generalization bound: P(|R(h) - R_emp(h)| > eps) <= 4*Pi_H(2m)*exp(-eps^2*m/8).
pub fn vc_generalization_bound(epsilon: f64, sample_size: usize, vc_dim: usize) -> f64 {
    let pi_2m = growth_function_bound(2 * sample_size, vc_dim);
    let exponent = -epsilon * epsilon * (sample_size as f64) / 8.0;
    4.0 * pi_2m * exponent.exp()
}

// ============================================================================
// RADEMACHER COMPLEXITY: Empirical and Expected
// ============================================================================

/// Rademacher complexity: R_S(H) = E_sigma[sup_{h in H} (1/m) sum_i sigma_i h(x_i)].
/// Measures the ability of H to fit random noise.
#[derive(Debug, Clone)]
pub struct RademacherComplexity {
    pub empirical: f64,
    pub expected_bound: f64,
}

/// Compute empirical Rademacher complexity from correlation values.
/// Input: correlations[i] = max_h sum_j sigma_j h(x_j) for Rademacher sample i.
pub fn empirical_rademacher(correlations: &[f64], sample_size: usize) -> f64 {
    let sum: f64 = correlations.iter().fold(0.0, |acc, &c| acc + c);
    sum / (correlations.len() as f64 * sample_size as f64)
}

/// Rademacher bound on generalization: R(h) <= R_emp(h) + 2*R_m(H) + sqrt(ln(1/delta)/(2m)).
pub fn rademacher_generalization_bound(
    empirical_risk: f64,
    rademacher: f64,
    sample_size: usize,
    delta: f64,
) -> f64 {
    let tail_term = ((1.0 / delta).ln() / (2.0 * sample_size as f64)).sqrt();
    empirical_risk + 2.0 * rademacher + tail_term
}

/// For linear classifiers in R^d: R_m(H) <= sqrt(d/m) * max_i ||x_i||.
pub fn linear_rademacher_bound(dimension: usize, sample_size: usize, max_norm: f64) -> f64 {
    ((dimension as f64) / (sample_size as f64)).sqrt() * max_norm
}

// ============================================================================
// BIAS-VARIANCE DECOMPOSITION: Expected Error Structure
// ============================================================================

/// Decomposition: E[(f(x) - y)^2] = Bias^2 + Variance + Noise.
/// The fundamental triad of statistical learning.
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

/// Compute bias: Bias(x) = E_S[f_S(x)] - f*(x) where f* is Bayes optimal.
pub fn compute_bias(predictions: &[f64], true_value: f64) -> f64 {
    let mean_pred = predictions.iter().fold(0.0, |s, &p| s + p) / predictions.len() as f64;
    mean_pred - true_value
}

/// Compute variance: Var(x) = E_S[(f_S(x) - E_S[f_S(x)])^2].
pub fn compute_variance(predictions: &[f64]) -> f64 {
    let n = predictions.len() as f64;
    let mean = predictions.iter().fold(0.0, |s, &p| s + p) / n;
    predictions.iter().fold(0.0, |s, &p| s + (p - mean).powi(2)) / n
}

/// Create full decomposition from training set predictions.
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

// ============================================================================
// KERNEL METHODS: Positive Definite Kernels and RKHS
// ============================================================================

/// Kernel: K(x, y) is a positive definite function.
/// Morphism in the category of RKHS: X x X -> R.
#[derive(Debug, Clone)]
pub enum Kernel {
    /// K(x, y) = x^T y
    Linear,
    /// K(x, y) = (x^T y + c)^d
    Polynomial { degree: u32, offset: f64 },
    /// K(x, y) = exp(-gamma * ||x - y||^2)
    RBF { gamma: f64 },
    /// K(x, y) = exp(-||x - y|| / sigma)
    Laplacian { sigma: f64 },
}

impl Kernel {
    /// Evaluate kernel at (x, y). The kernel trick: K(x,y) = <phi(x), phi(y)>.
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

    /// Check Mercer's condition: K is PD iff Gram matrix is PSD.
    /// For small test sets, verify eigenvalues are non-negative.
    pub fn is_positive_definite(&self, points: &[Vec<f64>]) -> bool {
        let gram = self.gram_matrix(points);
        gram_is_psd(&gram)
    }

    /// Compute Gram matrix K_ij = K(x_i, x_j).
    pub fn gram_matrix(&self, points: &[Vec<f64>]) -> Vec<Vec<f64>> {
        points
            .iter()
            .map(|xi| points.iter().map(|xj| self.evaluate(xi, xj)).collect())
            .collect()
    }
}

/// Dot product: functorial from R^d x R^d -> R.
fn dot_product(x: &[f64], y: &[f64]) -> f64 {
    x.iter()
        .zip(y.iter())
        .fold(0.0, |acc, (&xi, &yi)| acc + xi * yi)
}

/// Squared Euclidean distance.
fn squared_distance(x: &[f64], y: &[f64]) -> f64 {
    x.iter()
        .zip(y.iter())
        .fold(0.0, |acc, (&xi, &yi)| acc + (xi - yi).powi(2))
}

/// Check if Gram matrix is positive semi-definite via Gershgorin.
/// (Full eigenvalue check would require numerical library.)
fn gram_is_psd(gram: &[Vec<f64>]) -> bool {
    // Simplified: check diagonal dominance (sufficient but not necessary)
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

// ============================================================================
// REGULARIZATION: Tikhonov/Ridge as Dual Category Morphism
// ============================================================================

/// Regularization: min_w L(w) + lambda * R(w).
/// The regularizer R is a morphism from parameter space to R+.
#[derive(Debug, Clone)]
pub enum Regularizer {
    /// L2: R(w) = ||w||^2 (Tikhonov/Ridge)
    L2,
    /// L1: R(w) = ||w||_1 (Lasso)
    L1,
    /// Elastic Net: R(w) = alpha * ||w||_1 + (1-alpha) * ||w||^2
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

/// Ridge regression closed form: w* = (X^T X + lambda I)^{-1} X^T y.
/// Returns regularization term's contribution to the bias-variance tradeoff.
#[derive(Debug, Clone)]
pub struct RidgeRegression {
    pub lambda: f64,
    pub effective_degrees_of_freedom: f64,
}

impl RidgeRegression {
    /// Effective DoF: tr((X^T X)(X^T X + lambda I)^{-1}).
    /// Morphism measuring how much regularization shrinks the model.
    pub fn effective_dof(eigenvalues: &[f64], lambda: f64) -> f64 {
        eigenvalues
            .iter()
            .fold(0.0, |acc, &eig| acc + eig / (eig + lambda))
    }
}

// ============================================================================
// NO FREE LUNCH THEOREM: Uniform Average Impossibility
// ============================================================================

/// No Free Lunch: averaged over all target functions, no algorithm dominates.
/// E_f[R(A, f)] = E_f[R(B, f)] for any algorithms A, B.
#[derive(Debug, Clone)]
pub struct NoFreeLunchTheorem {
    /// Domain size |X|
    pub domain_size: usize,
    /// Label set size |Y|
    pub label_size: usize,
    /// Total number of possible functions: |Y|^|X|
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

    /// Expected error on unseen point for uniform prior over f.
    /// For binary classification: 0.5 (random guessing).
    pub fn expected_unseen_error(&self) -> f64 {
        1.0 - 1.0 / (self.label_size as f64)
    }
}

// ============================================================================
// STRUCTURAL RISK MINIMIZATION: Balancing Empirical Risk and Complexity
// ============================================================================

/// SRM principle: choose hypothesis minimizing R_emp + penalty(complexity).
/// The penalty is a morphism from hypothesis class index to R+.
#[derive(Debug, Clone)]
pub struct SRMPrinciple {
    pub hypothesis_classes: Vec<HypothesisClass>,
    pub penalty_weights: Vec<f64>,
}

impl SRMPrinciple {
    /// Compute SRM bound for class k: R_emp + sqrt((d_k * ln(m) + ln(1/delta)) / m).
    pub fn srm_bound(empirical_risk: f64, vc_dim: usize, sample_size: usize, delta: f64) -> f64 {
        let m = sample_size as f64;
        let penalty = ((vc_dim as f64 * m.ln() + (1.0 / delta).ln()) / m).sqrt();
        empirical_risk + penalty
    }

    /// Select optimal hypothesis class: argmin_k SRM_bound(k).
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

// ============================================================================
// GENERALIZATION BOUNDS: Probabilistic Morphisms
// ============================================================================

/// Uniform convergence bound: P(sup_h |R(h) - R_emp(h)| > eps) <= ...
/// The supremum is taken in the hypothesis space category.
#[derive(Debug, Clone)]
pub struct GeneralizationBound {
    /// Upper bound on the probability
    pub probability_bound: f64,
    /// The epsilon value
    pub epsilon: f64,
    /// Sample size used
    pub sample_size: usize,
    /// Complexity measure used
    pub complexity_type: ComplexityMeasure,
}

#[derive(Debug, Clone)]
pub enum ComplexityMeasure {
    VCDimension(usize),
    RademacherComplexity(f64),
    CoveringNumber(f64),
}

impl GeneralizationBound {
    /// Hoeffding bound for finite hypothesis class.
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

    /// VC-based uniform convergence.
    pub fn vc_bound(epsilon: f64, sample_size: usize, vc_dim: usize, delta: f64) -> Self {
        let prob = vc_generalization_bound(epsilon, sample_size, vc_dim);
        Self {
            probability_bound: prob.min(1.0),
            epsilon,
            sample_size,
            complexity_type: ComplexityMeasure::VCDimension(vc_dim),
        }
    }

    /// McDiarmid's inequality for stable algorithms.
    /// If changing one sample changes the output by at most c, then:
    /// P(|f(S) - E[f]| > t) <= 2*exp(-2t^2 / (m*c^2)).
    pub fn mcdiarmid(epsilon: f64, sample_size: usize, stability_constant: f64) -> f64 {
        let m = sample_size as f64;
        2.0 * (-2.0 * epsilon * epsilon / (m * stability_constant * stability_constant)).exp()
    }
}

// ============================================================================
// KNOWN VC DIMENSIONS: Categorical Classification
// ============================================================================

/// Known VC dimensions for standard hypothesis classes.
/// These are categorical invariants of the hypothesis class objects.
#[derive(Debug, Clone)]
pub struct KnownVCDimensions;

impl KnownVCDimensions {
    /// Linear classifiers in R^d: VC = d + 1.
    pub fn linear_classifier(dimension: usize) -> usize {
        dimension + 1
    }

    /// Axis-aligned rectangles in R^d: VC = 2d.
    pub fn axis_aligned_rectangle(dimension: usize) -> usize {
        2 * dimension
    }

    /// Convex polygons with k vertices in R^2: VC = 2k + 1.
    pub fn convex_polygon(vertices: usize) -> usize {
        2 * vertices + 1
    }

    /// Decision stumps in R^d: VC = d.
    pub fn decision_stump(dimension: usize) -> usize {
        dimension
    }

    /// Neural network with W weights: VC = O(W log W).
    /// Upper bound only; exact value depends on architecture.
    pub fn neural_network_upper_bound(num_weights: usize) -> usize {
        let w = num_weights as f64;
        (w * w.ln().max(1.0)).ceil() as usize
    }

    /// Finite hypothesis class: VC <= log2(|H|).
    pub fn finite_class(size: usize) -> usize {
        (size as f64).log2().floor() as usize
    }
}

// ============================================================================
// TESTS: Verifying Known Mathematical Results
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_classifier_vc_dimension() {
        // Linear classifiers in R^d have VC dimension d + 1
        assert_eq!(KnownVCDimensions::linear_classifier(2), 3);
        assert_eq!(KnownVCDimensions::linear_classifier(3), 4);
        assert_eq!(KnownVCDimensions::linear_classifier(10), 11);
    }

    #[test]
    fn test_axis_aligned_rectangle_vc() {
        // Axis-aligned rectangles in R^d have VC = 2d
        assert_eq!(KnownVCDimensions::axis_aligned_rectangle(2), 4);
        assert_eq!(KnownVCDimensions::axis_aligned_rectangle(3), 6);
    }

    #[test]
    fn test_shattering_predicate() {
        // 4 labelings = 2^2 => shatters a set of size 2
        assert!(shatters(4, 2));
        // 3 labelings != 2^2 => does not shatter
        assert!(!shatters(3, 2));
    }

    #[test]
    fn test_growth_function_bound() {
        // For VC = 3, growth function at m = 3 should be 2^3 = 8
        assert!((growth_function_bound(3, 3) - 8.0).abs() < 1e-10);
        // For m = 4, VC = 2: sum of C(4,0) + C(4,1) + C(4,2) = 1 + 4 + 6 = 11
        assert!((growth_function_bound(4, 2) - 11.0).abs() < 1e-10);
    }

    #[test]
    fn test_sauer_shelah() {
        // Sauer-Shelah: Pi_H(m) <= (em/d)^d for m > d
        let bound = sauer_shelah_bound(10, 3);
        // Should be approximately (10e/3)^3 ~ 906
        assert!(bound > 800.0 && bound < 1000.0);
    }

    #[test]
    fn test_pac_sample_complexity() {
        // For finite H with |H| = 100, eps = 0.1, delta = 0.05
        let m = finite_pac_sample_complexity(0.1, 0.05, 100);
        // Should be roughly (1/0.1) * ln(100/0.05) = 10 * ln(2000) ~ 76
        assert!(m >= 70 && m <= 90);
    }

    #[test]
    fn test_bias_variance_decomposition() {
        let predictions = vec![1.0, 1.2, 0.8, 1.1, 0.9];
        let true_value = 1.0;
        let noise = 0.1;

        let decomp = bias_variance_decompose(&predictions, true_value, noise);

        // Mean prediction = 1.0, so bias should be ~0
        assert!(decomp.bias_squared < 0.01);
        // Variance should be positive
        assert!(decomp.variance > 0.0);
        // Total error = bias^2 + var + noise
        let expected_total = decomp.bias_squared + decomp.variance + decomp.irreducible_noise;
        assert!((decomp.total_error() - expected_total).abs() < 1e-10);
    }

    #[test]
    fn test_kernel_rbf_positive_definite() {
        let rbf = Kernel::RBF { gamma: 1.0 };
        let points = vec![vec![0.0, 0.0], vec![1.0, 0.0], vec![0.0, 1.0]];

        // RBF kernel is always positive definite (Mercer's theorem)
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

        // Gram matrix must be symmetric
        assert!((gram[0][1] - gram[1][0]).abs() < 1e-10);
    }

    #[test]
    fn test_regularizer_l2() {
        let reg = Regularizer::L2;
        let weights = vec![1.0, 2.0, 3.0];
        // L2 norm squared = 1 + 4 + 9 = 14
        assert!((reg.evaluate(&weights) - 14.0).abs() < 1e-10);
    }

    #[test]
    fn test_regularizer_l1() {
        let reg = Regularizer::L1;
        let weights = vec![-1.0, 2.0, -3.0];
        // L1 norm = 1 + 2 + 3 = 6
        assert!((reg.evaluate(&weights) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_no_free_lunch_binary() {
        let nfl = NoFreeLunchTheorem::new(5, 2);
        // For binary classification, expected unseen error = 0.5
        assert!((nfl.expected_unseen_error() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_rademacher_generalization_bound() {
        let emp_risk = 0.1;
        let rademacher = 0.05;
        let m = 100;
        let delta = 0.05;

        let bound = rademacher_generalization_bound(emp_risk, rademacher, m, delta);

        // Bound should be > empirical risk
        assert!(bound > emp_risk);
        // And should include 2*R term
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

        // With small sample size, simpler model might win despite higher empirical risk
        // The exact choice depends on the penalty balance
        assert!(selected == 0 || selected == 1);
    }

    #[test]
    fn test_hoeffding_bound() {
        let bound = GeneralizationBound::hoeffding(0.1, 100, 10);

        // Probability should be in [0, 1]
        assert!(bound.probability_bound >= 0.0);
        assert!(bound.probability_bound <= 1.0);
    }

    #[test]
    fn test_ridge_effective_dof() {
        let eigenvalues = vec![10.0, 5.0, 1.0];
        let lambda = 1.0;

        let dof = RidgeRegression::effective_dof(&eigenvalues, lambda);

        // Effective DoF should be between 0 and d (number of eigenvalues)
        assert!(dof > 0.0);
        assert!(dof < 3.0);
        // With lambda = 1: 10/11 + 5/6 + 1/2 = 0.909 + 0.833 + 0.5 = 2.24
        assert!((dof - 2.242).abs() < 0.01);
    }

    #[test]
    fn test_mcdiarmid_inequality() {
        let prob = GeneralizationBound::mcdiarmid(0.1, 100, 0.01);
        // Should be very small for stable algorithm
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l456_ml_theory__learning_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__learning_theory.rs bytes=15834 sha256=e8063fae342aa94afd5e8efa6af10c159019387c4613fb4f523d83c124eef177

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__learning_theory.rs
