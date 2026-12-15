// ═══════════════════════════════════════════════════════════════════
// Lambda L016 — Special Functions
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: analytic_continuation
// Semantic roles: [evaluates_transcendentals, connects_domains]
// Example operators: [gamma_function, bessel_function, hypergeometric, elliptic_integral]
// Domain span: [special_functions, mathematical_physics, number_theory]

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

#[derive(Debug, Clone, PartialEq)]
pub struct SpecialFunctionResult {
    pub function_name: String,
    pub value: f64,
    pub terms_used: usize,
    pub estimated_error: f64,
}

pub struct SpecialFunctionsLambda;

impl super::LambdaOp for SpecialFunctionsLambda {
    fn name(&self) -> &'static str {
        "lambda_016_special_functions"
    }
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let (func, args) = parse_func_call(text)?;
        let result = match func.as_str() {
            "gamma" => {
                let x = args
                    .first()
                    .copied()
                    .ok_or(LambdaFailure::UndefinedTransformation)?;
                gamma_lanczos(x)
            }
            "bessel" | "bessel_j" => {
                let n = args.first().copied().unwrap_or(0.0) as i32;
                let x = args
                    .get(1)
                    .copied()
                    .ok_or(LambdaFailure::UndefinedTransformation)?;
                bessel_j(n, x)
            }
            "erf" => {
                let x = args
                    .first()
                    .copied()
                    .ok_or(LambdaFailure::UndefinedTransformation)?;
                error_function(x)
            }
            "beta" => {
                let a = args
                    .first()
                    .copied()
                    .ok_or(LambdaFailure::UndefinedTransformation)?;
                let b = args
                    .get(1)
                    .copied()
                    .ok_or(LambdaFailure::UndefinedTransformation)?;
                beta_function(a, b)
            }
            _ => return Err(LambdaFailure::UndefinedTransformation),
        };
        Ok(NemotronValue::Text(format!(
            "{}={:.12}, terms={}, error≈{:.2e}",
            result.function_name, result.value, result.terms_used, result.estimated_error
        )))
    }
}

/// Γ(x) via Lanczos approximation (g=7, n=9).
pub fn gamma_lanczos(x: f64) -> SpecialFunctionResult {
    const P: [f64; 9] = [
        0.99999999999980993,
        676.5203681218851,
        -1259.1392167224028,
        771.32342877765313,
        -176.61502916214059,
        12.507343278686905,
        -0.13857109526572012,
        9.9843695780195716e-6,
        1.5056327351493116e-7,
    ];
    if x < 0.5 {
        let reflected = gamma_lanczos(1.0 - x);
        let value = std::f64::consts::PI / (std::f64::consts::PI * x).sin() / reflected.value;
        return SpecialFunctionResult {
            function_name: "Γ".into(),
            value,
            terms_used: reflected.terms_used + 1,
            estimated_error: reflected.estimated_error * 10.0,
        };
    }
    let x = x - 1.0;
    let mut sum = P[0];
    for (i, &p) in P.iter().enumerate().skip(1) {
        sum += p / (x + i as f64);
    }
    let t = x + 7.5;
    let value = (2.0 * std::f64::consts::PI).sqrt() * t.powf(x + 0.5) * (-t).exp() * sum;
    SpecialFunctionResult {
        function_name: "Γ".into(),
        value,
        terms_used: 9,
        estimated_error: 1e-14,
    }
}

/// Bessel J_n(x) via power series.
pub fn bessel_j(n: i32, x: f64) -> SpecialFunctionResult {
    let na = n.unsigned_abs() as usize;
    let half_x = x / 2.0;
    let mut factorial = 1.0;
    for k in 1..=na {
        factorial *= k as f64;
    }
    let mut term = half_x.powi(na as i32) / factorial;
    let mut sum = term;
    for k in 1..60 {
        term *= -half_x * half_x / (k as f64 * (k + na) as f64);
        sum += term;
        if term.abs() < 1e-15 * sum.abs().max(1e-300) {
            let v = if n < 0 && na % 2 == 1 { -sum } else { sum };
            return SpecialFunctionResult {
                function_name: format!("J_{}", n),
                value: v,
                terms_used: k + 1,
                estimated_error: term.abs(),
            };
        }
    }
    let v = if n < 0 && na % 2 == 1 { -sum } else { sum };
    SpecialFunctionResult {
        function_name: format!("J_{}", n),
        value: v,
        terms_used: 60,
        estimated_error: term.abs(),
    }
}

/// Error function erf(x) via series.
pub fn error_function(x: f64) -> SpecialFunctionResult {
    let mut sum = x;
    let mut term = x;
    let x2 = x * x;
    for n in 1..80 {
        term *= -x2 / n as f64;
        sum += term / (2 * n + 1) as f64;
        if term.abs() < 1e-15 {
            return SpecialFunctionResult {
                function_name: "erf".into(),
                value: sum * 2.0 / std::f64::consts::PI.sqrt(),
                terms_used: n + 1,
                estimated_error: term.abs(),
            };
        }
    }
    SpecialFunctionResult {
        function_name: "erf".into(),
        value: sum * 2.0 / std::f64::consts::PI.sqrt(),
        terms_used: 80,
        estimated_error: term.abs(),
    }
}

/// Beta function B(a,b) = Γ(a)Γ(b)/Γ(a+b).
pub fn beta_function(a: f64, b: f64) -> SpecialFunctionResult {
    let ga = gamma_lanczos(a);
    let gb = gamma_lanczos(b);
    let gab = gamma_lanczos(a + b);
    SpecialFunctionResult {
        function_name: "B".into(),
        value: ga.value * gb.value / gab.value,
        terms_used: 27,
        estimated_error: 1e-12,
    }
}

fn parse_func_call(text: &str) -> Result<(String, Vec<f64>), LambdaFailure> {
    let parts: Vec<&str> = text.splitn(2, ':').collect();
    if parts.is_empty() {
        return Err(LambdaFailure::UndefinedTransformation);
    }
    let func = parts[0].trim().to_lowercase();
    let args = if parts.len() > 1 {
        parts[1]
            .split(',')
            .filter_map(|s| s.trim().parse::<f64>().ok())
            .collect()
    } else {
        vec![]
    };
    Ok((func, args))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn gamma_5() {
        assert!((gamma_lanczos(5.0).value - 24.0).abs() < 1e-8);
    }
    #[test]
    fn gamma_half() {
        assert!((gamma_lanczos(0.5).value - std::f64::consts::PI.sqrt()).abs() < 1e-8);
    }
    #[test]
    fn bessel_j0_zero() {
        assert!((bessel_j(0, 0.0).value - 1.0).abs() < 1e-10);
    }
    #[test]
    fn erf_zero() {
        assert!(error_function(0.0).value.abs() < 1e-10);
    }
    #[test]
    fn erf_odd() {
        assert!((error_function(1.0).value + error_function(-1.0).value).abs() < 1e-10);
    }
    #[test]
    fn beta_sym() {
        assert!((beta_function(2.0, 3.0).value - beta_function(3.0, 2.0).value).abs() < 1e-10);
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for SpecialFunctionsLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for SpecialFunctionsLambda {
    fn name(&self) -> &'static str {
        "lambda_special_functions"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for SpecialFunctionsLambda {}
