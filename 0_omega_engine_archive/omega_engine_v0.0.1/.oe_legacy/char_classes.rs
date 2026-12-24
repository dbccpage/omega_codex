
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
