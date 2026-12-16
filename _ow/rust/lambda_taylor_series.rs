// ═══════════════════════════════════════════════════════════════════
// Lambda L023 — Taylor Series Expansion
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: local_approximation
// Semantic roles: [expands_functions, estimates_derivatives]
// Example operators: [taylor_expand, remainder_bound, pade_approximant]
// Domain span: [real_analysis, complex_analysis, numerical_methods]
//
// Computes Taylor series expansions from sampled function values,
// estimates derivatives via finite differences, bounds the remainder
// term, and constructs Padé approximants for improved convergence.
//
// Complements:
//   - Cauchy-Hadamard (L004): convergence radius
//   - Asymptotic extraction (L006): growth classification
//   - Closed-form recognition (L007): pattern identification
//
// This is COMPUTATIONAL. It does NOT evaluate, score, accept, or
// make descent decisions.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

// ───────────────────────────────────────────────────────────────────
// Core types
// ───────────────────────────────────────────────────────────────────

/// Taylor expansion result centered at x₀.
#[derive(Debug, Clone)]
pub struct TaylorExpansion {
    /// Center point x₀.
    pub center: f64,
    /// Taylor coefficients: a_k = f^(k)(x₀) / k!
    /// so T_n(x) = Σ a_k (x - x₀)^k.
    pub coefficients: Vec<f64>,
    /// Estimated convergence radius (via Cauchy-Hadamard: 1/limsup |a_n|^{1/n}).
    pub convergence_radius: f64,
    /// Lagrange remainder bound at the last evaluation point.
    pub remainder_bound: Option<f64>,
}

/// Padé approximant [L/M]: rational function p(x)/q(x) with
/// deg(p) = L, deg(q) = M, matching the Taylor series to order L+M.
#[derive(Debug, Clone)]
pub struct PadeApproximant {
    /// Numerator coefficients (ascending order: p₀ + p₁x + ...).
    pub numerator: Vec<f64>,
    /// Denominator coefficients (ascending order: 1 + q₁x + ...).
    pub denominator: Vec<f64>,
    /// Order [L/M].
    pub l_order: usize,
    pub m_order: usize,
}

// ───────────────────────────────────────────────────────────────────
// Derivative estimation via finite differences
// ───────────────────────────────────────────────────────────────────

/// Estimate derivatives f'(x₀), f''(x₀), ..., f^(n)(x₀) from
/// uniformly-spaced samples f(x₀ + k·h), k = 0, 1, ..., n.
///
/// Uses forward finite differences: Δ^k f / h^k ≈ f^(k)(x₀).
pub fn estimate_derivatives(samples: &[f64], h: f64) -> Vec<f64> {
    let n = samples.len();
    if n == 0 || h.abs() < 1e-15 {
        return vec![];
    }

    // Build forward difference table
    // Δ⁰f_i = f_i
    // Δ^k f_i = Δ^{k-1} f_{i+1} - Δ^{k-1} f_i
    let mut table = vec![samples.to_vec()];
    for k in 1..n {
        let prev = &table[k - 1];
        let row: Vec<f64> = prev.windows(2).map(|w| w[1] - w[0]).collect();
        if row.is_empty() {
            break;
        }
        table.push(row);
    }

    // f^(k)(x₀) ≈ Δ^k f_0 / h^k
    // Taylor coefficient a_k = f^(k)(x₀) / k!
    let mut derivatives = Vec::new();
    for k in 0..table.len() {
        let delta_k = table[k][0];
        let deriv = delta_k / h.powi(k as i32);
        derivatives.push(deriv);
    }

    derivatives
}

// ───────────────────────────────────────────────────────────────────
// Taylor expansion construction
// ───────────────────────────────────────────────────────────────────

/// Compute a Taylor expansion from uniformly-spaced function samples.
///
/// Given samples f(x₀), f(x₀+h), ..., f(x₀+n·h), computes
/// Taylor coefficients a_k = f^(k)(x₀) / k! and estimates
/// the convergence radius.
pub fn taylor_from_samples(
    samples: &[f64],
    center: f64,
    h: f64,
) -> Result<TaylorExpansion, String> {
    if samples.len() < 2 {
        return Err("Need at least 2 samples".into());
    }
    if h.abs() < 1e-15 {
        return Err("Step size h too small".into());
    }

    let derivatives = estimate_derivatives(samples, h);

    // Taylor coefficients: a_k = f^(k)(x₀) / k!
    let mut coefficients = Vec::new();
    let mut factorial = 1.0_f64;
    for (k, &deriv) in derivatives.iter().enumerate() {
        if k > 0 {
            factorial *= k as f64;
        }
        coefficients.push(deriv / factorial);
    }

    // Convergence radius via Cauchy-Hadamard: R = 1 / limsup |a_n|^{1/n}
    let convergence_radius = cauchy_hadamard_radius(&coefficients);

    // Lagrange remainder bound: |R_n(x)| ≤ M · |x - x₀|^(n+1) / (n+1)!
    // where M = max |f^(n+1)| on the interval. Estimate from last derivative.
    let n = coefficients.len() - 1;
    let remainder_bound = if n >= 1 && derivatives.len() > n {
        let m_bound = derivatives.last().map(|d| d.abs()).unwrap_or(0.0);
        let eval_distance = h * samples.len() as f64; // radius of sample region
        let mut nplus1_factorial = factorial * (n + 1) as f64;
        if nplus1_factorial.abs() < 1e-300 {
            nplus1_factorial = 1.0;
        }
        Some(m_bound * eval_distance.powi((n + 1) as i32) / nplus1_factorial)
    } else {
        None
    };

    Ok(TaylorExpansion {
        center,
        coefficients,
        convergence_radius,
        remainder_bound,
    })
}

/// Evaluate a Taylor polynomial at x.
///
/// T_n(x) = Σ_{k=0}^{n} a_k (x - x₀)^k
pub fn taylor_evaluate(expansion: &TaylorExpansion, x: f64) -> f64 {
    let dx = x - expansion.center;
    let mut result = 0.0;
    let mut power = 1.0;
    for &a_k in &expansion.coefficients {
        result += a_k * power;
        power *= dx;
    }
    result
}

/// Cauchy-Hadamard radius: R = 1 / limsup_{n→∞} |a_n|^{1/n}.
///
/// Practical estimate: use the last few coefficients.
pub fn cauchy_hadamard_radius(coeffs: &[f64]) -> f64 {
    if coeffs.is_empty() {
        return f64::INFINITY;
    }

    let tail_len = coeffs.len().min(5);
    let start = coeffs.len().saturating_sub(tail_len);

    let mut max_root = 0.0_f64;
    for (i, &a) in coeffs[start..].iter().enumerate() {
        let n = (start + i) as f64;
        if n < 1.0 || a.abs() < 1e-300 {
            continue;
        }
        let root = a.abs().powf(1.0 / n);
        max_root = max_root.max(root);
    }

    if max_root < 1e-15 {
        f64::INFINITY
    } else {
        1.0 / max_root
    }
}

// ───────────────────────────────────────────────────────────────────
// Padé approximant [L/M]
// ───────────────────────────────────────────────────────────────────

/// Construct a Padé approximant [L/M] from Taylor coefficients.
///
/// The Padé approximant p(x)/q(x) satisfies:
///   T_{L+M}(x) · q(x) = p(x) + O(x^{L+M+1})
///
/// We use the classical Padé table construction via linear algebra.
pub fn pade_approximant(taylor_coeffs: &[f64], l: usize, m: usize) -> Option<PadeApproximant> {
    let required = l + m + 1;
    if taylor_coeffs.len() < required {
        return None;
    }

    // q(x) = 1 + q₁x + q₂x² + ... + q_m x^m
    // p(x) = p₀ + p₁x + ... + p_L x^L
    //
    // From the matching condition, q coefficients satisfy a
    // linear system. For simplicity, solve the lower-triangular system.

    if m == 0 {
        // Pure polynomial: p = truncated Taylor
        return Some(PadeApproximant {
            numerator: taylor_coeffs[..=l].to_vec(),
            denominator: vec![1.0],
            l_order: l,
            m_order: 0,
        });
    }

    // Build the m×m linear system for q₁, ..., q_m:
    // Σ_{j=1}^{m} c_{l+i-j} · q_j = -c_{l+i} for i = 1, ..., m
    let c = taylor_coeffs;

    let mut mat = vec![0.0; m * m];
    let mut rhs = vec![0.0; m];

    for i in 0..m {
        for j in 0..m {
            let idx = l as isize + i as isize - j as isize;
            if idx >= 0 && (idx as usize) < c.len() {
                mat[i * m + j] = c[idx as usize];
            }
        }
        let idx = l + i + 1;
        if idx < c.len() {
            rhs[i] = -c[idx];
        }
    }

    // Solve via Gaussian elimination
    let q_coeffs = solve_linear_system(&mut mat, &mut rhs, m)?;

    // Compute p coefficients: p_i = c_i + Σ_{j=1}^{min(i,m)} q_j · c_{i-j}
    let mut numerator = Vec::new();
    for i in 0..=l {
        let mut p_i = c[i];
        for j in 1..=m.min(i) {
            if (i - j) < c.len() {
                p_i += q_coeffs[j - 1] * c[i - j];
            }
        }
        numerator.push(p_i);
    }

    // Denominator: [1, q₁, q₂, ..., q_m]
    let mut denominator = vec![1.0];
    denominator.extend_from_slice(&q_coeffs);

    Some(PadeApproximant {
        numerator,
        denominator,
        l_order: l,
        m_order: m,
    })
}

/// Evaluate a Padé approximant at x.
pub fn pade_evaluate(pade: &PadeApproximant, x: f64) -> Option<f64> {
    let mut num = 0.0;
    let mut power = 1.0;
    for &p in &pade.numerator {
        num += p * power;
        power *= x;
    }

    let mut den = 0.0;
    power = 1.0;
    for &q in &pade.denominator {
        den += q * power;
        power *= x;
    }

    if den.abs() < 1e-15 {
        None // pole
    } else {
        Some(num / den)
    }
}

/// Solve Ax = b in place via Gaussian elimination with partial pivoting.
fn solve_linear_system(a: &mut [f64], b: &mut [f64], n: usize) -> Option<Vec<f64>> {
    for col in 0..n {
        // Pivot
        let mut max_row = col;
        let mut max_val = a[col * n + col].abs();
        for row in (col + 1)..n {
            let val = a[row * n + col].abs();
            if val > max_val {
                max_val = val;
                max_row = row;
            }
        }
        if max_val < 1e-14 {
            return None; // singular
        }
        if max_row != col {
            for k in 0..n {
                a.swap(col * n + k, max_row * n + k);
            }
            b.swap(col, max_row);
        }

        let pivot = a[col * n + col];
        for row in (col + 1)..n {
            let factor = a[row * n + col] / pivot;
            for k in col..n {
                a[row * n + k] -= factor * a[col * n + k];
            }
            b[row] -= factor * b[col];
        }
    }

    // Back-substitution
    let mut x = vec![0.0; n];
    for col in (0..n).rev() {
        let mut sum = b[col];
        for k in (col + 1)..n {
            sum -= a[col * n + k] * x[k];
        }
        x[col] = sum / a[col * n + col];
    }

    Some(x)
}

// ───────────────────────────────────────────────────────────────────
// Lambda trait impl
// ───────────────────────────────────────────────────────────────────

pub struct TaylorSeriesLambda;

impl super::LambdaOp for TaylorSeriesLambda {
    fn name(&self) -> &'static str {
        "lambda_taylor_series"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let (samples, h) = parse_samples(text)?;
        if samples.len() < 3 {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let expansion = taylor_from_samples(&samples, 0.0, h)
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;

        let order = expansion.coefficients.len() - 1;
        let r = expansion.convergence_radius;
        let remainder = expansion
            .remainder_bound
            .map(|r| format!("{r:.6e}"))
            .unwrap_or_else(|| "N/A".into());

        Ok(NemotronValue::Text(format!(
            "order={order}, radius={r:.6}, remainder={remainder}, a_0={:.6}",
            expansion.coefficients[0],
        )))
    }
}

/// Parse input format: "h=0.01 1.0, 1.01, 1.04, ..."
/// First token is step size, rest are samples.
fn parse_samples(text: &str) -> Result<(Vec<f64>, f64), LambdaFailure> {
    let text = text.trim();

    // Try to find h= prefix
    let (h, rest) = if let Some(stripped) = text.strip_prefix("h=") {
        let parts: Vec<&str> = stripped
            .splitn(2, |c: char| c == ' ' || c == '\n')
            .collect();
        let h: f64 = parts[0]
            .trim()
            .parse()
            .map_err(|_| LambdaFailure::UndefinedTransformation)?;
        (h, if parts.len() > 1 { parts[1] } else { "" })
    } else {
        (1.0, text) // default step size
    };

    let samples: Vec<f64> = rest
        .split(|c: char| c == ',' || c == ' ' || c == '\n')
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.trim().parse::<f64>().ok())
        .collect();

    if samples.is_empty() {
        Err(LambdaFailure::UndefinedTransformation)
    } else {
        Ok((samples, h))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn taylor_of_exponential() {
        // f(x) = e^x, sampled at x = 0, 0.01, 0.02, ..., 0.10
        let h = 0.01;
        let samples: Vec<f64> = (0..11).map(|k| (k as f64 * h).exp()).collect();
        let expansion = taylor_from_samples(&samples, 0.0, h).unwrap();

        // a₀ = f(0) = 1
        assert!(
            (expansion.coefficients[0] - 1.0).abs() < 1e-6,
            "a₀ = {:.6}",
            expansion.coefficients[0]
        );
        // a₁ = f'(0)/1! = 1
        assert!(
            (expansion.coefficients[1] - 1.0).abs() < 0.1,
            "a₁ = {:.6}",
            expansion.coefficients[1]
        );

        // Convergence radius should be large (e^x is entire)
        assert!(
            expansion.convergence_radius > 1.0,
            "R = {:.6}",
            expansion.convergence_radius
        );
    }

    #[test]
    fn taylor_evaluation_matches_polynomial() {
        // f(x) = 1 + 2x + 3x² (exact polynomial)
        let coeffs = vec![1.0, 2.0, 3.0];
        let expansion = TaylorExpansion {
            center: 0.0,
            coefficients: coeffs,
            convergence_radius: f64::INFINITY,
            remainder_bound: None,
        };

        // Evaluate at x = 1: 1 + 2 + 3 = 6
        let val = taylor_evaluate(&expansion, 1.0);
        assert!((val - 6.0).abs() < 1e-10, "T(1) = {val:.6}, expected 6");

        // Evaluate at x = -1: 1 - 2 + 3 = 2
        let val = taylor_evaluate(&expansion, -1.0);
        assert!((val - 2.0).abs() < 1e-10, "T(-1) = {val:.6}, expected 2");
    }

    #[test]
    fn pade_11_of_geometric_series() {
        // Taylor of 1/(1-x): coefficients are all 1
        let taylor = vec![1.0, 1.0, 1.0, 1.0, 1.0];

        // [1/1] Padé should recover 1/(1-x) exactly
        let pade = pade_approximant(&taylor, 1, 1).unwrap();
        assert_eq!(pade.l_order, 1);
        assert_eq!(pade.m_order, 1);

        // Evaluate at x = 0.5: 1/(1-0.5) = 2
        let val = pade_evaluate(&pade, 0.5).unwrap();
        assert!(
            (val - 2.0).abs() < 1e-6,
            "Padé[1/1](0.5) = {val:.6}, expected 2.0"
        );
    }

    #[test]
    fn pade_pure_polynomial() {
        // [2/0] Padé is just the truncated polynomial
        let taylor = vec![1.0, 2.0, 3.0, 4.0];
        let pade = pade_approximant(&taylor, 2, 0).unwrap();
        assert_eq!(pade.numerator.len(), 3);
        assert_eq!(pade.denominator, vec![1.0]);

        let val = pade_evaluate(&pade, 1.0).unwrap();
        assert!((val - 6.0).abs() < 1e-10);
    }

    #[test]
    fn finite_differences_of_linear() {
        // f(x) = 3x + 1, sampled at 0, 1, 2, 3
        let samples = vec![1.0, 4.0, 7.0, 10.0];
        let derivs = estimate_derivatives(&samples, 1.0);
        // f(0) = 1
        assert!((derivs[0] - 1.0).abs() < 1e-10);
        // f'(0) = 3
        assert!((derivs[1] - 3.0).abs() < 1e-10);
        // f''(0) = 0
        assert!((derivs[2]).abs() < 1e-10);
    }

    #[test]
    fn convergence_radius_geometric() {
        // a_n = r^n has R = 1/r
        let r: f64 = 2.0;
        let coeffs: Vec<f64> = (0..20).map(|n| r.powi(n)).collect();
        let radius = cauchy_hadamard_radius(&coeffs);
        assert!((radius - 0.5).abs() < 0.1, "R = {radius:.6}, expected ~0.5");
    }

    #[test]
    fn apply_via_trait() {
        let op = TaylorSeriesLambda;
        let input = NemotronValue::Text("h=0.1 1.0, 1.1052, 1.2214, 1.3499, 1.4918".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("order="), "Output: {}", out.as_str());
    }

    #[test]
    fn too_few_samples_rejected() {
        let op = TaylorSeriesLambda;
        let input = NemotronValue::Text("1.0, 2.0".into());
        assert!(op.apply(&input).is_err());
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for TaylorSeriesLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for TaylorSeriesLambda {
    fn name(&self) -> &'static str {
        "lambda_taylor_series"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for TaylorSeriesLambda {}
