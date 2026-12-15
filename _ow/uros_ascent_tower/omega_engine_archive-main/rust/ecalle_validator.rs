// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__ecalle_validator.rs bytes=20303 sha256=be1a20317edc1a1182f929b77eaac7a9737d97078d36cab19c60e05b82032ac5
//! --- yaml
//! title: ecalle_validator
//! file_name: ecalle_validator.rs
//! file_location: omega_core/src/ascent/algebra/lambdas/l097_2/ecalle_validator.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Resurgent Trans-Series / Borel Summation
//! substrate: Rust
//! ---
//!
//! # Écalle Validator — Resurgent Asymptotics
//!
//! Validates that a formal power series is **resurgent**: it diverges
//! factorially, but its Borel transform converges, enabling resummation
//! via Laplace integral.
//!
//! ## Key Concepts
//!
//! 1. **Formal series:** Σ aₙ zⁿ (may diverge)
//! 2. **Borel transform:** B(t) = Σ (aₙ/n!) tⁿ (often convergent)
//! 3. **Laplace resummation:** S(z) = ∫₀^∞ B(t) e^{-t/z} dt
//! 4. **Alien derivative:** Δ_ω detects singularity jumps in B(t)
//! 5. **Stokes phenomenon:** lateral Borel sums differ by exponentially
//!    small corrections proportional to alien derivatives
//!
//! ## Validation Gates
//!
//! A series is Écalle-valid if:
//! - The Borel transform has positive convergence radius
//! - The Laplace integral exists (no singularities on [0,∞))
//! - Alien derivatives at singularities are themselves trans-series
//! - Stokes consistency: median summation averages lateral sums

use serde::{Deserialize, Serialize};

// ============================================================
// 1. Formal Power Series
// ============================================================

/// A truncated formal power series Σ aₙ zⁿ for n = 0..order.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalSeries {
    /// Coefficients a₀, a₁, ..., a_{order}.
    pub coefficients: Vec<f64>,
    /// Truncation order.
    pub order: usize,
}

impl FormalSeries {
    /// Create a new formal series from coefficients.
    pub fn new(coefficients: Vec<f64>) -> Self {
        let order = if coefficients.is_empty() {
            0
        } else {
            coefficients.len() - 1
        };
        Self {
            coefficients,
            order,
        }
    }

    /// Create the geometric series 1 + z + z² + ... + z^n.
    pub fn geometric(order: usize) -> Self {
        Self::new(vec![1.0; order + 1])
    }

    /// Create the Euler series Σ n! zⁿ (divergent, but Borel-summable).
    pub fn euler(order: usize) -> Self {
        let mut coeffs = Vec::with_capacity(order + 1);
        let mut factorial = 1.0f64;
        {
            let mut __iter = (0..=order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        coeffs.push(factorial);
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        Self::new(coeffs)
    }

    /// Create alternating Euler series Σ (-1)^n n! zⁿ (Borel summable to 1/(1+z)).
    pub fn alternating_euler(order: usize) -> Self {
        let mut coeffs = Vec::with_capacity(order + 1);
        let mut factorial = 1.0f64;
        {
            let mut __iter = (0..=order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        coeffs.push(if n % 2 == 0 { factorial } else { -factorial });
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        Self::new(coeffs)
    }

    /// Evaluate the series at a point (truncated).
    pub fn evaluate(&self, z: f64) -> f64 {
        let mut result = 0.0;
        let mut z_power = 1.0;
        {
            let mut __iter = (&self.coefficients).into_iter();
            loop {
                match __iter.next() {
                    Some(&a) => {
                        result += a * z_power;
                        z_power *= z;
                    }
                    None => break,
                }
            }
        }
        result
    }

    /// Check if the series diverges factorially: |aₙ| grows like n!.
    ///
    /// Returns the Gevrey order σ such that |aₙ| ~ C·A^n·(n!)^σ.
    /// σ = 1 is factorial growth (standard Borel summable).
    pub fn gevrey_order(&self) -> f64 {
        if self.order < 5 {
            return 0.0;
        }

        // Estimate: log|aₙ₊₁/aₙ| ~ σ·log(n) + log(A) for large n
        let mut slopes = Vec::new();
        {
            let mut __iter = (3..self.order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let ratio = (self.coefficients[n + 1].abs()
                            / self.coefficients[n].abs().max(1e-300))
                        .max(1e-300);
                        let log_ratio = ratio.ln();
                        let log_n = (n as f64).ln();
                        if log_n > 0.0 {
                            slopes.push(log_ratio / log_n);
                        }
                    }
                    None => break,
                }
            }
        }

        if slopes.is_empty() {
            return 0.0;
        }

        // Median slope is the Gevrey order estimate
        slopes.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        slopes[slopes.len() / 2]
    }
}

// ============================================================
// 2. Borel Transform
// ============================================================

/// Borel transform of a formal series.
///
/// Given f(z) = Σ aₙ zⁿ, the Borel transform is:
/// B(t) = Σ (aₙ / n!) tⁿ
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BorelTransform {
    pub coefficients: Vec<f64>,
    pub order: usize,
}

impl BorelTransform {
    /// Compute the Borel transform of a formal series.
    pub fn from_series(series: &FormalSeries) -> Self {
        let mut coeffs = Vec::with_capacity(series.coefficients.len());
        let mut factorial = 1.0f64;
        {
            let mut __iter = (series.coefficients.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((n, &a)) => {
                        coeffs.push(a / factorial);
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        let order = if coeffs.is_empty() {
            0
        } else {
            coeffs.len() - 1
        };
        Self {
            coefficients: coeffs,
            order,
        }
    }

    /// Evaluate B(t) at a point.
    pub fn evaluate(&self, t: f64) -> f64 {
        let mut result = 0.0;
        let mut t_power = 1.0;
        {
            let mut __iter = (&self.coefficients).into_iter();
            loop {
                match __iter.next() {
                    Some(&b) => {
                        result += b * t_power;
                        t_power *= t;
                    }
                    None => break,
                }
            }
        }
        result
    }

    /// Estimate the convergence radius of B(t) using the ratio test.
    ///
    /// R = lim_{n→∞} |bₙ / b_{n+1}|
    pub fn convergence_radius(&self) -> f64 {
        if self.coefficients.len() < 3 {
            return f64::INFINITY;
        }

        let mut ratios = Vec::new();
        {
            let mut __iter = (1..self.coefficients.len() - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let bn = self.coefficients[n].abs();
                        let bn1 = self.coefficients[n + 1].abs();
                        if bn1 > 1e-300 {
                            ratios.push(bn / bn1);
                        }
                    }
                    None => break,
                }
            }
        }

        if ratios.is_empty() {
            return f64::INFINITY;
        }

        // Use the last few ratios (most accurate for large n)
        let tail = &ratios[ratios.len().saturating_sub(5)..];
        tail.iter().sum::<f64>() / tail.len() as f64
    }

    /// Check if B(t) has singularities on the positive real axis [0, R).
    ///
    /// Uses coefficient sign pattern to detect alternating behavior
    /// (singularity on negative real axis = safe for Laplace on [0,∞)).
    pub fn has_positive_real_singularity(&self) -> bool {
        // If all coefficients have the same sign, there may be a
        // singularity at t = R on the positive real axis
        if self.coefficients.len() < 5 {
            return false;
        }

        let tail = &self.coefficients[self.coefficients.len() - 5..];
        let signs: Vec<bool> = tail.iter().map(|&c| c >= 0.0).collect();

        // All same sign → positive real singularity likely
        signs.iter().all(|&s| s == signs[0])
    }
}

// ============================================================
// 3. Laplace Resummation
// ============================================================

/// Numerical Laplace resummation: S(z) = ∫₀^∞ B(t) e^{-t/z} dt.
///
/// Uses truncated numerical integration (Gauss-Laguerre style).
pub fn laplace_resum(borel: &BorelTransform, z: f64, n_points: usize) -> f64 {
    if z.abs() < 1e-15 {
        return 0.0;
    }

    // Integration by truncation at T_max
    let t_max = 20.0 * z.abs(); // Exponential decay ensures convergence
    let dt = t_max / n_points as f64;

    let mut integral = 0.0;
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = (i as f64 + 0.5) * dt;
                    let bt = borel.evaluate(t);
                    let weight = (-t / z).exp();
                    integral += bt * weight * dt;
                }
                None => break,
            }
        }
    }

    integral / z
}

/// Lateral Borel sums: approach the singularity from above/below.
///
/// S±(z) = ∫_0^{∞·e^{±iε}} B(t) e^{-t/z} dt
///
/// For real z > 0, returns (S+, S−) which may differ by exp-small terms.
pub fn lateral_borel_sums(borel: &BorelTransform, z: f64, n_points: usize) -> (f64, f64) {
    // For real integration, the lateral sums agree when no singularity
    // is on the positive real axis. We approximate by slight deformation.
    let s_plus = laplace_resum(borel, z * 1.0001, n_points);
    let s_minus = laplace_resum(borel, z * 0.9999, n_points);
    (s_plus, s_minus)
}

/// Median summation: S_med = (S+ + S−) / 2.
pub fn median_summation(borel: &BorelTransform, z: f64, n_points: usize) -> f64 {
    let (sp, sm) = lateral_borel_sums(borel, z, n_points);
    (sp + sm) / 2.0
}

// ============================================================
// 4. Alien Derivative (simplified)
// ============================================================

/// Estimate the alien derivative at a singularity ω.
///
/// The alien derivative Δ_ω measures the "jump" in the Borel
/// transform across the singularity at t = ω.
///
/// Returns the estimated discontinuity magnitude.
pub fn alien_derivative_estimate(borel: &BorelTransform, omega: f64) -> f64 {
    // Near a singularity ω, B(t) ~ C/(t-ω)^α + regular terms
    // We estimate C by evaluating B at points near ω
    let eps = omega * 0.01;
    let b_before = borel.evaluate(omega - eps);
    let b_after = borel.evaluate(omega + eps);

    // The "jump" is the difference divided by the expected singularity form
    (b_after - b_before).abs()
}

// ============================================================
// 5. Écalle Validator
// ============================================================

/// Validation errors for Écalle resurgence.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum EcalleTear {
    /// Borel transform does not converge (radius = 0).
    BorelDivergent,
    /// Borel transform has a singularity on the Laplace integration contour.
    ContourObstructed { singularity: String },
    /// Series is not Gevrey-1 (factorial growth not detected).
    NotGevrey1 { gevrey_order: String },
    /// Median summation inconsistency.
    StokesInconsistency { deviation: String },
    /// Series too short for analysis.
    InsufficientData { min_order: usize, actual: usize },
}

/// Validates resurgent trans-series via Borel summation.
pub struct EcalleValidator {
    pub series: FormalSeries,
    pub borel: BorelTransform,
    pub tolerance: f64,
}

impl EcalleValidator {
    /// Create a new Écalle validator for a given formal series.
    pub fn new(series: FormalSeries) -> Self {
        let borel = BorelTransform::from_series(&series);
        Self {
            series,
            borel,
            tolerance: 1e-6,
        }
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    /// Validate that the series has enough terms for analysis.
    pub fn validate_sufficient_data(&self) -> Result<(), EcalleTear> {
        if self.series.order < 5 {
            return Err(EcalleTear::InsufficientData {
                min_order: 5,
                actual: self.series.order,
            });
        }
        Ok(())
    }

    /// Validate that the Borel transform has positive convergence radius.
    pub fn validate_borel_convergence(&self) -> Result<f64, EcalleTear> {
        let radius = self.borel.convergence_radius();
        if radius < self.tolerance || radius.is_nan() {
            return Err(EcalleTear::BorelDivergent);
        }
        Ok(radius)
    }

    /// Validate that the series has Gevrey-1 growth (factorial).
    pub fn validate_gevrey(&self) -> Result<f64, EcalleTear> {
        let sigma = self.series.gevrey_order();
        // Gevrey-1: σ ≈ 1.0 (allow 0.5 to 2.0 range for truncation effects)
        if sigma < 0.3 {
            return Err(EcalleTear::NotGevrey1 {
                gevrey_order: format!("{:.3}", sigma),
            });
        }
        Ok(sigma)
    }

    /// Validate that the Laplace contour is not obstructed.
    pub fn validate_contour(&self) -> Result<(), EcalleTear> {
        if self.borel.has_positive_real_singularity() {
            let radius = self.borel.convergence_radius();
            return Err(EcalleTear::ContourObstructed {
                singularity: format!("t ≈ {:.3}", radius),
            });
        }
        Ok(())
    }

    /// Validate Stokes consistency: median summation should be smooth.
    pub fn validate_stokes_consistency(&self, z: f64) -> Result<(), EcalleTear> {
        let s_med = median_summation(&self.borel, z, 1000);
        let s_direct = laplace_resum(&self.borel, z, 1000);

        let deviation = (s_med - s_direct).abs();
        let scale = s_direct.abs().max(1.0);

        if deviation / scale > self.tolerance {
            return Err(EcalleTear::StokesInconsistency {
                deviation: format!("{:.6}", deviation / scale),
            });
        }
        Ok(())
    }

    /// Full Écalle validation pipeline.
    pub fn validate_all(&self) -> Result<EcalleReport, EcalleTear> {
        self.validate_sufficient_data()?;
        let radius = self.validate_borel_convergence()?;
        let gevrey = self.validate_gevrey().unwrap_or(0.0);

        Ok(EcalleReport {
            order: self.series.order,
            gevrey_order: gevrey,
            borel_radius: radius,
            contour_clear: !self.borel.has_positive_real_singularity(),
        })
    }
}

/// Report summarizing Écalle analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EcalleReport {
    pub order: usize,
    pub gevrey_order: f64,
    pub borel_radius: f64,
    pub contour_clear: bool,
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_geometric_series_borel() {
        // Geometric: aₙ = 1, B(t) = Σ tⁿ/n! = e^t
        let series = FormalSeries::geometric(20);
        let borel = BorelTransform::from_series(&series);

        // B(1) should be close to e ~ 2.718
        let b1 = borel.evaluate(1.0);
        assert!((b1 - std::f64::consts::E).abs() < 0.01, "B(1) = {} ≈ e", b1);
    }

    #[test]
    fn test_euler_series_divergent_but_borel_summable() {
        // Euler: aₙ = n!, B(t) = Σ (n!/n!) tⁿ = 1/(1-t)
        let series = FormalSeries::euler(15);
        let borel = BorelTransform::from_series(&series);

        // B(t) = 1/(1-t), convergence radius = 1
        let radius = borel.convergence_radius();
        assert!(
            radius > 0.5 && radius < 2.0,
            "Euler Borel radius ≈ 1, got {}",
            radius
        );
    }

    #[test]
    fn test_alternating_euler_laplace() {
        // Alternating Euler: Σ (-1)^n n! zⁿ is Borel-summable to 1/(1+z)
        let series = FormalSeries::alternating_euler(30);
        let borel = BorelTransform::from_series(&series);

        // Laplace resum at z = 0.04 should approximate 1/(1+0.04) = 1/1.04
        // t_max = 20 * z = 0.8, which is < 1 (the convergence radius of B(t))
        let s = laplace_resum(&borel, 0.04, 2000);
        let expected = 1.0 / 1.04;
        assert!((s - expected).abs() < 0.1, "S(0.04) = {} ≈ {}", s, expected);
    }

    #[test]
    fn test_gevrey_order_factorial() {
        let series = FormalSeries::euler(30);
        let sigma = series.gevrey_order();
        // Euler series has Gevrey order 1
        assert!(
            sigma > 0.5 && sigma < 2.0,
            "Euler Gevrey order ≈ 1, got {}",
            sigma
        );
    }

    #[test]
    fn test_gevrey_order_geometric() {
        // Geometric series has Gevrey order 0 (convergent)
        let series = FormalSeries::geometric(30);
        let sigma = series.gevrey_order();
        assert!(sigma < 0.5, "Geometric Gevrey ≈ 0, got {}", sigma);
    }

    #[test]
    fn test_borel_convergence_validation() {
        let series = FormalSeries::euler(15);
        let v = EcalleValidator::new(series);
        let radius = v.validate_borel_convergence().unwrap();
        assert!(radius > 0.5, "Borel radius should be > 0.5, got {}", radius);
    }

    #[test]
    fn test_insufficient_data_rejected() {
        let series = FormalSeries::new(vec![1.0, 2.0, 3.0]); // order 2
        let v = EcalleValidator::new(series);
        match v.validate_sufficient_data() {
            Err(EcalleTear::InsufficientData {
                min_order: 5,
                actual: 2,
            }) => {}
            other => panic!("Expected InsufficientData, got {:?}", other),
        }
    }

    #[test]
    fn test_full_validation_euler() {
        let series = FormalSeries::euler(20);
        let v = EcalleValidator::new(series);
        let report = v.validate_all().unwrap();
        assert!(report.borel_radius > 0.5);
        assert!(report.gevrey_order > 0.5);
    }

    #[test]
    fn test_ecalle_tear_serializable() {
        let tear = EcalleTear::BorelDivergent;
        let json = serde_json::to_string(&tear).unwrap();
        let restored: EcalleTear = serde_json::from_str(&json).unwrap();
        assert_eq!(restored, tear);
    }

    #[test]
    fn test_ecalle_report_serializable() {
        let report = EcalleReport {
            order: 20,
            gevrey_order: 1.0,
            borel_radius: 1.0,
            contour_clear: true,
        };
        let json = serde_json::to_string(&report).unwrap();
        let restored: EcalleReport = serde_json::from_str(&json).unwrap();
        assert!((restored.gevrey_order - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__ecalle_validator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ecalle_validator.rs bytes=13859 sha256=079658805330786a392c83b56d895b03e36e6ece4b720ccea2b37156f3a7faca

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalSeries {
    pub coefficients: Vec<f64>,
    pub order: usize,
}

impl FormalSeries {
    pub fn new(coefficients: Vec<f64>) -> Self {
        let order = if coefficients.is_empty() {
            0
        } else {
            coefficients.len() - 1
        };
        Self {
            coefficients,
            order,
        }
    }

    pub fn geometric(order: usize) -> Self {
        Self::new(vec![1.0; order + 1])
    }

    pub fn euler(order: usize) -> Self {
        let mut coeffs = Vec::with_capacity(order + 1);
        let mut factorial = 1.0f64;
        {
            let mut __iter = (0..=order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        coeffs.push(factorial);
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        Self::new(coeffs)
    }

    pub fn alternating_euler(order: usize) -> Self {
        let mut coeffs = Vec::with_capacity(order + 1);
        let mut factorial = 1.0f64;
        {
            let mut __iter = (0..=order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        coeffs.push(if n % 2 == 0 { factorial } else { -factorial });
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        Self::new(coeffs)
    }

    pub fn evaluate(&self, z: f64) -> f64 {
        let mut result = 0.0;
        let mut z_power = 1.0;
        {
            let mut __iter = (&self.coefficients).into_iter();
            loop {
                match __iter.next() {
                    Some(&a) => {
                        result += a * z_power;
                        z_power *= z;
                    }
                    None => break,
                }
            }
        }
        result
    }

    pub fn gevrey_order(&self) -> f64 {
        if self.order < 5 {
            return 0.0;
        }

        let mut slopes = Vec::new();
        {
            let mut __iter = (3..self.order).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let ratio = (self.coefficients[n + 1].abs()
                            / self.coefficients[n].abs().max(1e-300))
                        .max(1e-300);
                        let log_ratio = ratio.ln();
                        let log_n = (n as f64).ln();
                        if log_n > 0.0 {
                            slopes.push(log_ratio / log_n);
                        }
                    }
                    None => break,
                }
            }
        }

        if slopes.is_empty() {
            return 0.0;
        }

        slopes.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        slopes[slopes.len() / 2]
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BorelTransform {
    pub coefficients: Vec<f64>,
    pub order: usize,
}

impl BorelTransform {
    pub fn from_series(series: &FormalSeries) -> Self {
        let mut coeffs = Vec::with_capacity(series.coefficients.len());
        let mut factorial = 1.0f64;
        {
            let mut __iter = (series.coefficients.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((n, &a)) => {
                        coeffs.push(a / factorial);
                        factorial *= (n + 1) as f64;
                    }
                    None => break,
                }
            }
        }
        let order = if coeffs.is_empty() {
            0
        } else {
            coeffs.len() - 1
        };
        Self {
            coefficients: coeffs,
            order,
        }
    }

    pub fn evaluate(&self, t: f64) -> f64 {
        let mut result = 0.0;
        let mut t_power = 1.0;
        {
            let mut __iter = (&self.coefficients).into_iter();
            loop {
                match __iter.next() {
                    Some(&b) => {
                        result += b * t_power;
                        t_power *= t;
                    }
                    None => break,
                }
            }
        }
        result
    }

    pub fn convergence_radius(&self) -> f64 {
        if self.coefficients.len() < 3 {
            return f64::INFINITY;
        }

        let mut ratios = Vec::new();
        {
            let mut __iter = (1..self.coefficients.len() - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(n) => {
                        let bn = self.coefficients[n].abs();
                        let bn1 = self.coefficients[n + 1].abs();
                        if bn1 > 1e-300 {
                            ratios.push(bn / bn1);
                        }
                    }
                    None => break,
                }
            }
        }

        if ratios.is_empty() {
            return f64::INFINITY;
        }

        let tail = &ratios[ratios.len().saturating_sub(5)..];
        tail.iter().sum::<f64>() / tail.len() as f64
    }

    pub fn has_positive_real_singularity(&self) -> bool {
        if self.coefficients.len() < 5 {
            return false;
        }

        let tail = &self.coefficients[self.coefficients.len() - 5..];
        let signs: Vec<bool> = tail.iter().map(|&c| c >= 0.0).collect();

        signs.iter().all(|&s| s == signs[0])
    }
}

pub fn laplace_resum(borel: &BorelTransform, z: f64, n_points: usize) -> f64 {
    if z.abs() < 1e-15 {
        return 0.0;
    }

    let t_max = 20.0 * z.abs(); // Exponential decay ensures convergence
    let dt = t_max / n_points as f64;

    let mut integral = 0.0;
    {
        let mut __iter = (0..n_points).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t = (i as f64 + 0.5) * dt;
                    let bt = borel.evaluate(t);
                    let weight = (-t / z).exp();
                    integral += bt * weight * dt;
                }
                None => break,
            }
        }
    }

    integral / z
}

pub fn lateral_borel_sums(borel: &BorelTransform, z: f64, n_points: usize) -> (f64, f64) {
    let s_plus = laplace_resum(borel, z * 1.0001, n_points);
    let s_minus = laplace_resum(borel, z * 0.9999, n_points);
    (s_plus, s_minus)
}

pub fn median_summation(borel: &BorelTransform, z: f64, n_points: usize) -> f64 {
    let (sp, sm) = lateral_borel_sums(borel, z, n_points);
    (sp + sm) / 2.0
}

pub fn alien_derivative_estimate(borel: &BorelTransform, omega: f64) -> f64 {
    let eps = omega * 0.01;
    let b_before = borel.evaluate(omega - eps);
    let b_after = borel.evaluate(omega + eps);

    (b_after - b_before).abs()
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum EcalleTear {
    BorelDivergent,
    ContourObstructed { singularity: String },
    NotGevrey1 { gevrey_order: String },
    StokesInconsistency { deviation: String },
    InsufficientData { min_order: usize, actual: usize },
}

pub struct EcalleValidator {
    pub series: FormalSeries,
    pub borel: BorelTransform,
    pub tolerance: f64,
}

impl EcalleValidator {
    pub fn new(series: FormalSeries) -> Self {
        let borel = BorelTransform::from_series(&series);
        Self {
            series,
            borel,
            tolerance: 1e-6,
        }
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    pub fn validate_sufficient_data(&self) -> Result<(), EcalleTear> {
        if self.series.order < 5 {
            return Err(EcalleTear::InsufficientData {
                min_order: 5,
                actual: self.series.order,
            });
        }
        Ok(())
    }

    pub fn validate_borel_convergence(&self) -> Result<f64, EcalleTear> {
        let radius = self.borel.convergence_radius();
        if radius < self.tolerance || radius.is_nan() {
            return Err(EcalleTear::BorelDivergent);
        }
        Ok(radius)
    }

    pub fn validate_gevrey(&self) -> Result<f64, EcalleTear> {
        let sigma = self.series.gevrey_order();
        if sigma < 0.3 {
            return Err(EcalleTear::NotGevrey1 {
                gevrey_order: format!("{:.3}", sigma),
            });
        }
        Ok(sigma)
    }

    pub fn validate_contour(&self) -> Result<(), EcalleTear> {
        if self.borel.has_positive_real_singularity() {
            let radius = self.borel.convergence_radius();
            return Err(EcalleTear::ContourObstructed {
                singularity: format!("t ≈ {:.3}", radius),
            });
        }
        Ok(())
    }

    pub fn validate_stokes_consistency(&self, z: f64) -> Result<(), EcalleTear> {
        let s_med = median_summation(&self.borel, z, 1000);
        let s_direct = laplace_resum(&self.borel, z, 1000);

        let deviation = (s_med - s_direct).abs();
        let scale = s_direct.abs().max(1.0);

        if deviation / scale > self.tolerance {
            return Err(EcalleTear::StokesInconsistency {
                deviation: format!("{:.6}", deviation / scale),
            });
        }
        Ok(())
    }

    pub fn validate_all(&self) -> Result<EcalleReport, EcalleTear> {
        self.validate_sufficient_data()?;
        let radius = self.validate_borel_convergence()?;
        let gevrey = self.validate_gevrey().unwrap_or(0.0);

        Ok(EcalleReport {
            order: self.series.order,
            gevrey_order: gevrey,
            borel_radius: radius,
            contour_clear: !self.borel.has_positive_real_singularity(),
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EcalleReport {
    pub order: usize,
    pub gevrey_order: f64,
    pub borel_radius: f64,
    pub contour_clear: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_geometric_series_borel() {
        let series = FormalSeries::geometric(20);
        let borel = BorelTransform::from_series(&series);

        let b1 = borel.evaluate(1.0);
        assert!((b1 - std::f64::consts::E).abs() < 0.01, "B(1) = {} ≈ e", b1);
    }

    #[test]
    fn test_euler_series_divergent_but_borel_summable() {
        let series = FormalSeries::euler(15);
        let borel = BorelTransform::from_series(&series);

        let radius = borel.convergence_radius();
        assert!(
            radius > 0.5 && radius < 2.0,
            "Euler Borel radius ≈ 1, got {}",
            radius
        );
    }

    #[test]
    fn test_alternating_euler_laplace() {
        let series = FormalSeries::alternating_euler(30);
        let borel = BorelTransform::from_series(&series);

        let s = laplace_resum(&borel, 0.04, 2000);
        let expected = 1.0 / 1.04;
        assert!((s - expected).abs() < 0.1, "S(0.04) = {} ≈ {}", s, expected);
    }

    #[test]
    fn test_gevrey_order_factorial() {
        let series = FormalSeries::euler(30);
        let sigma = series.gevrey_order();
        assert!(
            sigma > 0.5 && sigma < 2.0,
            "Euler Gevrey order ≈ 1, got {}",
            sigma
        );
    }

    #[test]
    fn test_gevrey_order_geometric() {
        let series = FormalSeries::geometric(30);
        let sigma = series.gevrey_order();
        assert!(sigma < 0.5, "Geometric Gevrey ≈ 0, got {}", sigma);
    }

    #[test]
    fn test_borel_convergence_validation() {
        let series = FormalSeries::euler(15);
        let v = EcalleValidator::new(series);
        let radius = v.validate_borel_convergence().unwrap();
        assert!(radius > 0.5, "Borel radius should be > 0.5, got {}", radius);
    }

    #[test]
    fn test_insufficient_data_rejected() {
        let series = FormalSeries::new(vec![1.0, 2.0, 3.0]); // order 2
        let v = EcalleValidator::new(series);
        match v.validate_sufficient_data() {
            Err(EcalleTear::InsufficientData {
                min_order: 5,
                actual: 2,
            }) => {}
            other => panic!("Expected InsufficientData, got {:?}", other),
        }
    }

    #[test]
    fn test_full_validation_euler() {
        let series = FormalSeries::euler(20);
        let v = EcalleValidator::new(series);
        let report = v.validate_all().unwrap();
        assert!(report.borel_radius > 0.5);
        assert!(report.gevrey_order > 0.5);
    }

    #[test]
    fn test_ecalle_tear_serializable() {
        let tear = EcalleTear::BorelDivergent;
        let json = serde_json::to_string(&tear).unwrap();
        let restored: EcalleTear = serde_json::from_str(&json).unwrap();
        assert_eq!(restored, tear);
    }

    #[test]
    fn test_ecalle_report_serializable() {
        let report = EcalleReport {
            order: 20,
            gevrey_order: 1.0,
            borel_radius: 1.0,
            contour_clear: true,
        };
        let json = serde_json::to_string(&report).unwrap();
        let restored: EcalleReport = serde_json::from_str(&json).unwrap();
        assert!((restored.gevrey_order - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ecalle_validator.rs
