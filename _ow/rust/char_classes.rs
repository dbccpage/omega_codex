// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l056__char_classes.rs bytes=9721 sha256=a1ca12451799c46a7c200812f4a0d1ada82bcd68f1a2635ff258ef427019381a
//! # L056 — Characteristic Classes
//! status: Coal
//! Topological invariants of vector bundles: Chern, Pontryagin, Euler classes.
//! These ARE the obstruction classes from Paper 000 in their general form.
//! H*( BG ) classifies G-bundles. c_1 in H^2(M; Z) classifies line bundles.
//!
//! ## Key results:
//! - First Chern number c_1 is always an integer (Cech-de Rham)
//! - For Dirac monopole: c_1 = 2 * g_m, requiring quantization of magnetic charge
//! - Obstruction degree determines where trivialization fails
//!
//! Tower: down -> l055 (connections), up -> l165 (descent = trivialization obstruction)

/// Chern character: ch(E) = rank(E) + c₁ + (c₁²-2c₂)/2 + ...
/// Simplest case: rank 1 bundle (line bundle), ch = e^{c₁}.
pub fn chern_character_rank1(c1: f64) -> f64 {
    c1.exp()
}

/// Pontryagin class p₁: for a real vector bundle over a 4-manifold.
/// p₁ = -c₂(E⊗ℂ). Related to Euler characteristic by Hirzebruch signature theorem.
pub fn pontryagin_from_curvature(curvature_sq_trace: f64) -> f64 {
    -curvature_sq_trace / (8.0 * std::f64::consts::PI * std::f64::consts::PI)
}

/// Euler class: for an oriented rank-n bundle over an n-manifold.
/// e(E) ∈ H^n(M; ℤ). ∫_M e(E) = Euler characteristic χ(M).
pub fn euler_class_integral(euler_char: i64) -> i64 {
    euler_char
}

/// Obstruction class: the primary obstruction to finding a nowhere-zero section.
/// For a rank-r bundle over a manifold of dim n: obstruction in H^{n-r+1}(M; pi_{n-r}(GL_r)).
pub fn obstruction_degree(bundle_rank: usize, base_dim: usize) -> Option<usize> {
    if base_dim >= bundle_rank {
        Some(base_dim - bundle_rank + 1)
    } else {
        None
    }
}

// ============================================================================
// Problem 4 Implementation: Chern Integrality and Dirac Quantization
// ============================================================================

/// Result of checking Chern number integrality.
#[derive(Debug, Clone, PartialEq)]
pub struct ChernIntegralityResult {
    /// The computed Chern number (may be non-integer numerically).
    pub c1_computed: f64,
    /// The nearest integer to c1.
    pub c1_integer: i64,
    /// Whether c1 is sufficiently close to an integer.
    pub is_integral: bool,
    /// The deviation from the nearest integer.
    pub deviation: f64,
}

/// Check if a computed Chern number is an integer to within tolerance.
///
/// The first Chern number c_1 in H^2(M; Z) MUST be an integer by the
/// Cech-de Rham isomorphism: it counts the winding of transition functions.
///
/// This function verifies the integrality condition numerically.
pub fn chern_integrality_check(c1_computed: f64, tolerance: f64) -> ChernIntegralityResult {
    let c1_integer = c1_computed.round() as i64;
    let deviation = (c1_computed - c1_integer as f64).abs();
    let is_integral = deviation < tolerance;

    ChernIntegralityResult {
        c1_computed,
        c1_integer,
        is_integral,
        deviation,
    }
}

/// Result of Dirac quantization verification.
#[derive(Debug, Clone, PartialEq)]
pub struct DiracQuantizationResult {
    /// The monopole charge g_m.
    pub monopole_charge: f64,
    /// The first Chern number c_1 = 2 * g_m.
    pub chern_number: f64,
    /// Whether the quantization condition is satisfied.
    pub is_quantized: bool,
    /// The nearest valid monopole charge (half-integer).
    pub nearest_quantized_charge: f64,
    /// Physical interpretation.
    pub interpretation: DiracInterpretation,
}

/// Physical interpretation of the Dirac quantization result.
#[derive(Debug, Clone, PartialEq)]
pub enum DiracInterpretation {
    /// Valid magnetic monopole with integer Chern number.
    ValidMonopole { flux_quanta: i64 },
    /// Invalid: charge is not half-integer, bundle is ill-defined.
    InvalidCharge { deviation: f64 },
    /// Trivial: zero monopole charge, flat connection.
    Trivial,
}

/// Verify Dirac quantization for a magnetic monopole.
///
/// The Dirac quantization condition states:
///   2 * g_m * g_e = n  (n integer, in units where hbar = 1)
///
/// For unit electric charge g_e = 1:
/// - Monopole charge g_m must be a half-integer: 0, 1/2, 1, 3/2, ...
/// - First Chern number c_1 = 2 * g_m must be an integer.
///
/// This is the topological origin of charge quantization.
pub fn dirac_quantization(monopole_charge: f64, tolerance: f64) -> DiracQuantizationResult {
    let chern_number = 2.0 * monopole_charge;
    let check = chern_integrality_check(chern_number, tolerance);

    let interpretation = if monopole_charge.abs() < tolerance {
        DiracInterpretation::Trivial
    } else if check.is_integral {
        DiracInterpretation::ValidMonopole {
            flux_quanta: check.c1_integer,
        }
    } else {
        DiracInterpretation::InvalidCharge {
            deviation: check.deviation,
        }
    };

    let nearest_quantized_charge = (check.c1_integer as f64) / 2.0;

    DiracQuantizationResult {
        monopole_charge,
        chern_number,
        is_quantized: check.is_integral,
        nearest_quantized_charge,
        interpretation,
    }
}

/// Compose L054 -> L055 -> L056: from bundle to characteristic class.
///
/// Given a U(1) line bundle with monopole charge g_m, compute:
/// 1. Whether the bundle is well-defined (Dirac quantization)
/// 2. The first Chern number c_1
/// 3. The Chern character ch(E) = exp(c_1)
///
/// This is the complete pipeline for Problem 4.
pub fn line_bundle_classification(
    monopole_charge: f64,
    tolerance: f64,
) -> LineBundleClassification {
    let dirac = dirac_quantization(monopole_charge, tolerance);
    let chern_char = if dirac.is_quantized {
        Some(chern_character_rank1(dirac.chern_number))
    } else {
        None // Not a valid bundle
    };

    LineBundleClassification {
        monopole_charge,
        dirac_result: dirac,
        chern_character: chern_char,
        // Line bundle over S^2: obstruction in H^2
        obstruction_degree: obstruction_degree(1, 2),
    }
}

/// Classification of a U(1) line bundle.
#[derive(Debug, Clone)]
pub struct LineBundleClassification {
    /// The monopole charge defining the bundle.
    pub monopole_charge: f64,
    /// Dirac quantization check result.
    pub dirac_result: DiracQuantizationResult,
    /// Chern character (only if bundle is valid).
    pub chern_character: Option<f64>,
    /// Degree where trivialization obstruction lives.
    pub obstruction_degree: Option<usize>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_obstruction_line_bundle() {
        // Line bundle (rank 1) over n-manifold: obstruction in H^n
        assert_eq!(obstruction_degree(1, 2), Some(2));
    }

    // ========================================================================
    // Problem 4 Tests: Characteristic Classes
    // ========================================================================

    #[test]
    fn test_chern_integrality_integer() {
        let result = chern_integrality_check(2.0, 1e-10);
        assert!(result.is_integral);
        assert_eq!(result.c1_integer, 2);
    }

    #[test]
    fn test_chern_integrality_non_integer() {
        let result = chern_integrality_check(2.3, 1e-10);
        assert!(!result.is_integral);
        assert_eq!(result.c1_integer, 2);
        assert!((result.deviation - 0.3).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_valid_minimal_monopole() {
        // g_m = 0.5 is the minimal Dirac monopole
        let result = dirac_quantization(0.5, 1e-10);
        assert!(result.is_quantized);
        assert!((result.chern_number - 1.0).abs() < 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::ValidMonopole { flux_quanta: 1 }
        ));
    }

    #[test]
    fn test_dirac_valid_charge_3() {
        // g_m = 1.5 has c_1 = 3
        let result = dirac_quantization(1.5, 1e-10);
        assert!(result.is_quantized);
        assert!((result.chern_number - 3.0).abs() < 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::ValidMonopole { flux_quanta: 3 }
        ));
    }

    #[test]
    fn test_dirac_invalid_charge() {
        // g_m = 0.3 is not a half-integer
        let result = dirac_quantization(0.3, 1e-10);
        assert!(!result.is_quantized);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::InvalidCharge { .. }
        ));
        // Nearest valid charge is 0.5
        assert!((result.nearest_quantized_charge - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_trivial() {
        let result = dirac_quantization(0.0, 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::Trivial
        ));
    }

    #[test]
    fn test_line_bundle_classification_valid() {
        let class = line_bundle_classification(1.0, 1e-10);
        assert!(class.dirac_result.is_quantized);
        assert!(class.chern_character.is_some());
        // c_1 = 2, ch = e^2
        let expected_ch = 2.0_f64.exp();
        assert!((class.chern_character.unwrap() - expected_ch).abs() < 1e-10);
    }

    #[test]
    fn test_line_bundle_classification_invalid() {
        let class = line_bundle_classification(0.7, 1e-10);
        assert!(!class.dirac_result.is_quantized);
        assert!(class.chern_character.is_none());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l056__char_classes.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__char_classes.rs bytes=5627 sha256=a26f181462381172c6e1a5f25313f801684615925be49bfc3db46829c7b7d620

pub fn chern_character_rank1(c1: f64) -> f64 {
    c1.exp()
}

pub fn pontryagin_from_curvature(curvature_sq_trace: f64) -> f64 {
    -curvature_sq_trace / (8.0 * std::f64::consts::PI * std::f64::consts::PI)
}

pub fn euler_class_integral(euler_char: i64) -> i64 {
    euler_char
}

pub fn obstruction_degree(bundle_rank: usize, base_dim: usize) -> Option<usize> {
    if base_dim >= bundle_rank {
        Some(base_dim - bundle_rank + 1)
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ChernIntegralityResult {
    pub c1_computed: f64,
    pub c1_integer: i64,
    pub is_integral: bool,
    pub deviation: f64,
}

pub fn chern_integrality_check(c1_computed: f64, tolerance: f64) -> ChernIntegralityResult {
    let c1_integer = c1_computed.round() as i64;
    let deviation = (c1_computed - c1_integer as f64).abs();
    let is_integral = deviation < tolerance;

    ChernIntegralityResult {
        c1_computed,
        c1_integer,
        is_integral,
        deviation,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct DiracQuantizationResult {
    pub monopole_charge: f64,
    pub chern_number: f64,
    pub is_quantized: bool,
    pub nearest_quantized_charge: f64,
    pub interpretation: DiracInterpretation,
}

#[derive(Debug, Clone, PartialEq)]
pub enum DiracInterpretation {
    ValidMonopole { flux_quanta: i64 },
    InvalidCharge { deviation: f64 },
    Trivial,
}

pub fn dirac_quantization(monopole_charge: f64, tolerance: f64) -> DiracQuantizationResult {
    let chern_number = 2.0 * monopole_charge;
    let check = chern_integrality_check(chern_number, tolerance);

    let interpretation = if monopole_charge.abs() < tolerance {
        DiracInterpretation::Trivial
    } else if check.is_integral {
        DiracInterpretation::ValidMonopole {
            flux_quanta: check.c1_integer,
        }
    } else {
        DiracInterpretation::InvalidCharge {
            deviation: check.deviation,
        }
    };

    let nearest_quantized_charge = (check.c1_integer as f64) / 2.0;

    DiracQuantizationResult {
        monopole_charge,
        chern_number,
        is_quantized: check.is_integral,
        nearest_quantized_charge,
        interpretation,
    }
}

pub fn line_bundle_classification(
    monopole_charge: f64,
    tolerance: f64,
) -> LineBundleClassification {
    let dirac = dirac_quantization(monopole_charge, tolerance);
    let chern_char = if dirac.is_quantized {
        Some(chern_character_rank1(dirac.chern_number))
    } else {
        None // Not a valid bundle
    };

    LineBundleClassification {
        monopole_charge,
        dirac_result: dirac,
        chern_character: chern_char,
        obstruction_degree: obstruction_degree(1, 2),
    }
}

#[derive(Debug, Clone)]
pub struct LineBundleClassification {
    pub monopole_charge: f64,
    pub dirac_result: DiracQuantizationResult,
    pub chern_character: Option<f64>,
    pub obstruction_degree: Option<usize>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_obstruction_line_bundle() {
        assert_eq!(obstruction_degree(1, 2), Some(2));
    }

    #[test]
    fn test_chern_integrality_integer() {
        let result = chern_integrality_check(2.0, 1e-10);
        assert!(result.is_integral);
        assert_eq!(result.c1_integer, 2);
    }

    #[test]
    fn test_chern_integrality_non_integer() {
        let result = chern_integrality_check(2.3, 1e-10);
        assert!(!result.is_integral);
        assert_eq!(result.c1_integer, 2);
        assert!((result.deviation - 0.3).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_valid_minimal_monopole() {
        let result = dirac_quantization(0.5, 1e-10);
        assert!(result.is_quantized);
        assert!((result.chern_number - 1.0).abs() < 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::ValidMonopole { flux_quanta: 1 }
        ));
    }

    #[test]
    fn test_dirac_valid_charge_3() {
        let result = dirac_quantization(1.5, 1e-10);
        assert!(result.is_quantized);
        assert!((result.chern_number - 3.0).abs() < 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::ValidMonopole { flux_quanta: 3 }
        ));
    }

    #[test]
    fn test_dirac_invalid_charge() {
        let result = dirac_quantization(0.3, 1e-10);
        assert!(!result.is_quantized);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::InvalidCharge { .. }
        ));
        assert!((result.nearest_quantized_charge - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_trivial() {
        let result = dirac_quantization(0.0, 1e-10);
        assert!(matches!(
            result.interpretation,
            DiracInterpretation::Trivial
        ));
    }

    #[test]
    fn test_line_bundle_classification_valid() {
        let class = line_bundle_classification(1.0, 1e-10);
        assert!(class.dirac_result.is_quantized);
        assert!(class.chern_character.is_some());
        let expected_ch = 2.0_f64.exp();
        assert!((class.chern_character.unwrap() - expected_ch).abs() < 1e-10);
    }

    #[test]
    fn test_line_bundle_classification_invalid() {
        let class = line_bundle_classification(0.7, 1e-10);
        assert!(!class.dirac_result.is_quantized);
        assert!(class.chern_character.is_none());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__char_classes.rs
