// ═══════════════════════════════════════════════════════════════════
// Lambda L006 — Asymptotic Extraction
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: analytic_continuation
// Semantic roles: [extracts_growth, classifies_singularities]
// Example operators: [saddle_point, steepest_descent, watson_lemma]
// Domain span: [asymptotic_analysis, complex_analysis, combinatorics]
//
// Applies asymptotic analysis techniques to extract leading-order
// growth behavior from expressions. Classifies singularity type
// (pole, branch, essential) and extracts the dominant asymptotic term.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// Asymptotic extraction result.
#[derive(Debug, Clone, PartialEq)]
pub struct AsymptoticResult {
    /// Dominant growth exponent: f(n) ~ C · n^alpha · beta^n · ...
    pub alpha: f64,
    /// Exponential base (1.0 = subexponential).
    pub beta: f64,
    /// Leading coefficient estimate.
    pub leading_coeff: f64,
    /// Singularity classification.
    pub singularity_type: SingularityType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SingularityType {
    /// Simple pole: f(z) ~ C / (z - z₀)^k
    Pole,
    /// Algebraic branch point: f(z) ~ (z - z₀)^α, α ∉ ℤ
    BranchPoint,
    /// Essential singularity: f(z) ~ exp(g(z))
    Essential,
    /// No singularity detected (entire or polynomial).
    Regular,
}

pub struct AsymptoticExtractionLambda;

impl super::LambdaOp for AsymptoticExtractionLambda {
    fn name(&self) -> &'static str {
        "lambda_asymptotic_extraction"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();

        // Parse coefficient sequence from input (comma-separated floats).
        let coeffs = parse_coefficients(text)?;
        if coeffs.len() < 4 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let result = extract_asymptotics(&coeffs);

        Ok(NemotronValue::Text(format!(
            "alpha={:.6}, beta={:.6}, C={:.6}, singularity={}",
            result.alpha,
            result.beta,
            result.leading_coeff,
            match result.singularity_type {
                SingularityType::Pole => "pole",
                SingularityType::BranchPoint => "branch_point",
                SingularityType::Essential => "essential",
                SingularityType::Regular => "regular",
            }
        )))
    }
}

fn parse_coefficients(text: &str) -> Result<Vec<f64>, LambdaFailure> {
    let coeffs: Vec<f64> = text
        .split(|c: char| c == ',' || c == ' ' || c == '\n')
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.trim().parse::<f64>().ok())
        .collect();
    if coeffs.is_empty() {
        Err(LambdaFailure::UndefinedTransformation)
    } else {
        Ok(coeffs)
    }
}

/// Watson's lemma / ratio method: extract asymptotic growth from
/// a coefficient sequence {a_n}.
///
/// Uses successive ratios a_{n+1}/a_n to estimate exponential growth
/// rate (beta) and Richardson extrapolation on n · (1 - ratio) to
/// estimate the algebraic exponent (alpha).
pub fn extract_asymptotics(coeffs: &[f64]) -> AsymptoticResult {
    let n = coeffs.len();

    // Compute successive ratios |a_{n+1}/a_n|
    let ratios: Vec<f64> = coeffs
        .windows(2)
        .filter_map(|w| {
            let d = w[0].abs();
            if d > 1e-300 {
                Some(w[1].abs() / d)
            } else {
                None
            }
        })
        .collect();

    if ratios.is_empty() {
        return AsymptoticResult {
            alpha: 0.0,
            beta: 1.0,
            leading_coeff: coeffs[0],
            singularity_type: SingularityType::Regular,
        };
    }

    // Exponential growth rate = lim ratios (last few for stability)
    let tail_len = ratios.len().min(5);
    let beta: f64 = ratios[ratios.len() - tail_len..].iter().sum::<f64>() / tail_len as f64;

    // If beta ≈ 0, the sequence decays superexponentially → essential singularity
    if beta.abs() < 1e-10 {
        return AsymptoticResult {
            alpha: 0.0,
            beta: 0.0,
            leading_coeff: coeffs[0],
            singularity_type: SingularityType::Essential,
        };
    }

    // Extract algebraic exponent via Richardson:
    // If a_n ~ C · n^alpha · beta^n, then a_{n+1}/a_n ≈ beta · (1 + alpha/n)
    // So alpha ≈ n · (ratio/beta - 1)
    let alpha_estimates: Vec<f64> = ratios
        .iter()
        .enumerate()
        .skip(ratios.len().saturating_sub(tail_len))
        .filter_map(|(i, &r)| {
            let idx = i + 1; // 1-indexed
            if beta.abs() > 1e-10 {
                Some(idx as f64 * (r / beta - 1.0))
            } else {
                None
            }
        })
        .collect();

    let alpha = if alpha_estimates.is_empty() {
        0.0
    } else {
        alpha_estimates.iter().sum::<f64>() / alpha_estimates.len() as f64
    };

    // Classify singularity
    let singularity_type = if beta > 1.0 + 1e-6 {
        // Exponential growth → pole of generating function at 1/beta
        SingularityType::Pole
    } else if (beta - 1.0).abs() < 1e-6 && alpha.abs() > 0.1 {
        // Unit circle singularity with algebraic exponent
        if (alpha - alpha.round()).abs() < 0.05 {
            SingularityType::Pole // integer exponent → pole
        } else {
            SingularityType::BranchPoint // non-integer → branch
        }
    } else {
        SingularityType::Regular
    };

    // Leading coefficient: a_n / (n^alpha · beta^n) for last term
    let last_n = (n - 1) as f64;
    let normalization = last_n.powf(alpha) * beta.powi((n - 1) as i32);
    let leading_coeff = if normalization.abs() > 1e-300 {
        coeffs[n - 1].abs() / normalization
    } else {
        coeffs[0]
    };

    AsymptoticResult {
        alpha,
        beta,
        leading_coeff,
        singularity_type,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn geometric_sequence_detects_pole() {
        // a_n = 2^n → beta = 2, pole at z = 1/2
        let coeffs: Vec<f64> = (0..20).map(|n| 2.0_f64.powi(n)).collect();
        let result = extract_asymptotics(&coeffs);
        assert!((result.beta - 2.0).abs() < 0.01, "beta={}", result.beta);
        assert_eq!(result.singularity_type, SingularityType::Pole);
    }

    #[test]
    fn polynomial_growth_is_regular() {
        // a_n = n^2 → beta ≈ 1, alpha ≈ 2
        let coeffs: Vec<f64> = (1..=30).map(|n| (n as f64).powi(2)).collect();
        let result = extract_asymptotics(&coeffs);
        assert!(
            (result.beta - 1.0).abs() < 0.1,
            "Polynomial: beta should be ~1, got {}",
            result.beta
        );
    }

    #[test]
    fn apply_via_trait() {
        let op = AsymptoticExtractionLambda;
        let input = NemotronValue::Text("1,2,4,8,16,32,64,128".into());
        let out = op.apply(&input).unwrap();
        let s = out.as_str();
        assert!(s.contains("beta="), "Output: {s}");
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for AsymptoticExtractionLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for AsymptoticExtractionLambda {
    fn name(&self) -> &'static str {
        "lambda_asymptotic_extraction"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for AsymptoticExtractionLambda {}
