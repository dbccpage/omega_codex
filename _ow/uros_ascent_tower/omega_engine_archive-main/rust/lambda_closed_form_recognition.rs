// ═══════════════════════════════════════════════════════════════════
// Lambda L007 — Closed-Form Recognition
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: pattern_recognizer
// Semantic roles: [identifies_structure, simplifies_expression]
// Example operators: [hypergeometric_id, gosper_algorithm, zeilberger]
// Domain span: [combinatorics, computer_algebra, special_functions]
//
// Recognizes whether a sequence or expression matches a known
// closed-form pattern (polynomial, rational, hypergeometric, etc.)
// via ratio analysis and structural fingerprinting.
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// Recognized closed-form pattern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClosedFormPattern {
    /// Constant sequence: a_n = C
    Constant,
    /// Polynomial: a_n = p(n) of degree d
    Polynomial { degree: usize },
    /// Rational function of n: a_n = p(n)/q(n)
    Rational {
        num_degree: usize,
        den_degree: usize,
    },
    /// Hypergeometric: a_{n+1}/a_n = R(n) for rational R
    Hypergeometric,
    /// Exponential: a_n = C · r^n
    Exponential,
    /// Factorial-class: a_n grows like n!
    Factorial,
    /// Unrecognized pattern.
    Unknown,
}

#[derive(Debug, Clone)]
pub struct ClosedFormResult {
    pub pattern: ClosedFormPattern,
    /// Confidence score in [0, 1].
    pub confidence: f64,
    /// Human-readable description of the recognized form.
    pub description: String,
}

pub struct ClosedFormRecognitionLambda;

impl super::LambdaOp for ClosedFormRecognitionLambda {
    fn name(&self) -> &'static str {
        "lambda_closed_form_recognition"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let coeffs = parse_coefficients(text)?;
        if coeffs.len() < 3 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let result = recognize_closed_form(&coeffs);
        Ok(NemotronValue::Text(format!(
            "pattern={:?}, confidence={:.4}, description={}",
            result.pattern, result.confidence, result.description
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

/// Gosper-style recognition: analyze the ratio a_{n+1}/a_n
/// and finite differences to classify the sequence.
pub fn recognize_closed_form(coeffs: &[f64]) -> ClosedFormResult {
    let n = coeffs.len();

    // Check constant
    if coeffs.windows(2).all(|w| (w[1] - w[0]).abs() < 1e-10) {
        return ClosedFormResult {
            pattern: ClosedFormPattern::Constant,
            confidence: 1.0,
            description: format!("Constant sequence: a_n = {:.6}", coeffs[0]),
        };
    }

    // Check polynomial via finite differences (Δ^k a_n = 0 for deg < k)
    if let Some(deg) = detect_polynomial_degree(coeffs) {
        return ClosedFormResult {
            pattern: ClosedFormPattern::Polynomial { degree: deg },
            confidence: 0.95,
            description: format!("Polynomial of degree {deg}"),
        };
    }

    // Compute ratios for exponential/hypergeometric detection
    let ratios: Vec<f64> = coeffs
        .windows(2)
        .filter_map(|w| {
            let d = w[0].abs();
            if d > 1e-300 {
                Some(w[1] / w[0])
            } else {
                None
            }
        })
        .collect();

    if ratios.is_empty() {
        return ClosedFormResult {
            pattern: ClosedFormPattern::Unknown,
            confidence: 0.0,
            description: "Insufficient nonzero terms for ratio analysis".into(),
        };
    }

    // Check exponential: constant ratio
    let ratio_var = variance(&ratios);
    if ratio_var < 1e-10 {
        let r = ratios[ratios.len() - 1];
        return ClosedFormResult {
            pattern: ClosedFormPattern::Exponential,
            confidence: 0.99,
            description: format!("Exponential: a_n = C · {r:.6}^n"),
        };
    }

    // Check hypergeometric: ratio is a rational function of n.
    // If ratio_{n+1}/ratio_n is approximately constant, ratios are
    // linear in n → hypergeometric.
    let ratio_ratios: Vec<f64> = ratios
        .windows(2)
        .filter_map(|w| {
            if w[0].abs() > 1e-300 {
                Some(w[1] / w[0])
            } else {
                None
            }
        })
        .collect();

    let rr_var = if ratio_ratios.is_empty() {
        f64::MAX
    } else {
        variance(&ratio_ratios)
    };
    if rr_var < 1e-6 {
        return ClosedFormResult {
            pattern: ClosedFormPattern::Hypergeometric,
            confidence: 0.85,
            description: "Hypergeometric: a_{n+1}/a_n is rational in n".into(),
        };
    }

    // Check factorial-class: ratios grow linearly
    let ratio_diffs: Vec<f64> = ratios.windows(2).map(|w| w[1] - w[0]).collect();
    let rd_var = if ratio_diffs.is_empty() {
        f64::MAX
    } else {
        variance(&ratio_diffs)
    };
    if rd_var < 1e-4 && !ratio_diffs.is_empty() {
        let avg_diff = ratio_diffs.iter().sum::<f64>() / ratio_diffs.len() as f64;
        if avg_diff > 0.5 {
            return ClosedFormResult {
                pattern: ClosedFormPattern::Factorial,
                confidence: 0.80,
                description: format!("Factorial-class: ratios grow ~linearly (Δ≈{avg_diff:.4})"),
            };
        }
    }

    // Check rational function: finite differences of ratios stabilize
    if let Some(deg) = detect_polynomial_degree(&ratios) {
        return ClosedFormResult {
            pattern: ClosedFormPattern::Rational {
                num_degree: deg + 1,
                den_degree: 1,
            },
            confidence: 0.70,
            description: format!("Rational: ratio is polynomial of degree {deg}"),
        };
    }

    ClosedFormResult {
        pattern: ClosedFormPattern::Unknown,
        confidence: 0.0,
        description: format!("No closed-form pattern recognized ({n} terms analyzed)"),
    }
}

/// Detect polynomial degree via finite differences.
/// Returns Some(d) if Δ^(d+1) a_n ≈ 0.
fn detect_polynomial_degree(coeffs: &[f64]) -> Option<usize> {
    let mut diffs = coeffs.to_vec();
    for d in 0..coeffs.len().saturating_sub(1).min(10) {
        let next: Vec<f64> = diffs.windows(2).map(|w| w[1] - w[0]).collect();
        if next.is_empty() {
            return None;
        }
        if next.iter().all(|&x| x.abs() < 1e-8) {
            return Some(d);
        }
        diffs = next;
    }
    None
}

fn variance(data: &[f64]) -> f64 {
    if data.is_empty() {
        return f64::MAX;
    }
    let mean = data.iter().sum::<f64>() / data.len() as f64;
    data.iter().map(|&x| (x - mean).powi(2)).sum::<f64>() / data.len() as f64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn recognizes_constant() {
        let coeffs = vec![5.0, 5.0, 5.0, 5.0, 5.0];
        let r = recognize_closed_form(&coeffs);
        assert_eq!(r.pattern, ClosedFormPattern::Constant);
    }

    #[test]
    fn recognizes_polynomial() {
        // a_n = n^2: 0, 1, 4, 9, 16, 25, 36
        let coeffs: Vec<f64> = (0..10).map(|n| (n as f64).powi(2)).collect();
        let r = recognize_closed_form(&coeffs);
        assert!(matches!(
            r.pattern,
            ClosedFormPattern::Polynomial { degree: 2 }
        ));
    }

    #[test]
    fn recognizes_exponential() {
        // a_n = 3^n
        let coeffs: Vec<f64> = (0..15).map(|n| 3.0_f64.powi(n)).collect();
        let r = recognize_closed_form(&coeffs);
        assert_eq!(r.pattern, ClosedFormPattern::Exponential);
    }

    #[test]
    fn recognizes_factorial() {
        // a_n = n!
        let coeffs: Vec<f64> = {
            let mut v = vec![1.0];
            for n in 1..12 {
                v.push(v[n - 1] * n as f64);
            }
            v
        };
        let r = recognize_closed_form(&coeffs);
        assert!(
            matches!(
                r.pattern,
                ClosedFormPattern::Factorial | ClosedFormPattern::Hypergeometric
            ),
            "n! should be factorial or hypergeometric, got {:?}",
            r.pattern
        );
    }

    #[test]
    fn apply_via_trait() {
        let op = ClosedFormRecognitionLambda;
        let input = NemotronValue::Text("1, 1, 1, 1, 1".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("Constant"));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for ClosedFormRecognitionLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for ClosedFormRecognitionLambda {
    fn name(&self) -> &'static str {
        "lambda_closed_form_recognition"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for ClosedFormRecognitionLambda {}
