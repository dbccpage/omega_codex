// ═══════════════════════════════════════════════════════════════════
// Lambda L015 — Measure-Theoretic Probability
// ═══════════════════════════════════════════════════════════════════
//
// Generator type: measure_construction
// Semantic roles: [constructs_measures, computes_expectations]
// Example operators: [lebesgue_integral, radon_nikodym, conditional_expectation]
// Domain span: [measure_theory, probability, stochastic_processes]
//
// Provides measure-theoretic primitives: discrete measure construction,
// Radon-Nikodym density estimation, conditional expectation via
// sigma-algebra projection, and Lebesgue-style numerical integration.

use crate::obstruction_engine::types::failure_lambda::LambdaFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// A discrete probability measure on a finite set.
#[derive(Debug, Clone, PartialEq)]
pub struct DiscreteMeasure {
    /// Atom labels.
    pub atoms: Vec<String>,
    /// Non-negative weights summing to total_mass.
    pub weights: Vec<f64>,
    /// Total mass (1.0 for probability measures).
    pub total_mass: f64,
}

/// Result of a Radon-Nikodym derivative computation.
#[derive(Debug, Clone, PartialEq)]
pub struct RadonNikodymResult {
    /// dν/dμ evaluated at each atom.
    pub density: Vec<f64>,
    /// Whether ν is absolutely continuous w.r.t. μ.
    pub is_absolutely_continuous: bool,
    /// Singular part mass (0 if absolutely continuous).
    pub singular_mass: f64,
}

/// Result of a conditional expectation computation.
#[derive(Debug, Clone, PartialEq)]
pub struct ConditionalExpectationResult {
    /// E[X | partition] values for each partition cell.
    pub cell_values: Vec<f64>,
    /// Partition cell sizes.
    pub cell_sizes: Vec<usize>,
    /// Variance reduction: Var(X) - Var(E[X|F]).
    pub variance_reduction: f64,
}

pub struct MeasureProbabilityLambda;

impl super::LambdaOp for MeasureProbabilityLambda {
    fn name(&self) -> &'static str {
        "lambda_015_measure_probability"
    }

    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, LambdaFailure> {
        let text = input.as_str();
        let values = parse_floats(text)?;

        if values.is_empty() {
            return Err(LambdaFailure::UndefinedTransformation);
        }

        let measure = construct_discrete_measure(&values)?;
        let expectation = compute_expectation(
            &measure,
            &(0..values.len()).map(|i| i as f64).collect::<Vec<_>>(),
        );

        Ok(NemotronValue::Text(format!(
            "total_mass={:.6}, expectation={:.6}, entropy={:.6}, atoms={}",
            measure.total_mass,
            expectation,
            shannon_entropy(&measure),
            measure.atoms.len(),
        )))
    }
}

/// Construct a normalized discrete probability measure from non-negative weights.
pub fn construct_discrete_measure(weights: &[f64]) -> Result<DiscreteMeasure, LambdaFailure> {
    if weights.is_empty() || weights.iter().any(|w| !w.is_finite() || *w < 0.0) {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }

    let total_mass: f64 = weights.iter().sum();
    if total_mass < 1e-300 {
        return Err(LambdaFailure::OutsideAdmissibleDomain);
    }

    let atoms = (0..weights.len()).map(|i| format!("ω_{}", i)).collect();
    let normalized: Vec<f64> = weights.iter().map(|w| w / total_mass).collect();

    Ok(DiscreteMeasure {
        atoms,
        weights: normalized,
        total_mass: 1.0,
    })
}

/// Compute E[f] = Σ f(ωᵢ) · μ(ωᵢ).
pub fn compute_expectation(measure: &DiscreteMeasure, values: &[f64]) -> f64 {
    measure
        .weights
        .iter()
        .zip(values.iter())
        .map(|(w, v)| w * v)
        .sum()
}

/// Shannon entropy: H(μ) = -Σ pᵢ log pᵢ.
pub fn shannon_entropy(measure: &DiscreteMeasure) -> f64 {
    measure
        .weights
        .iter()
        .filter(|&&w| w > 0.0)
        .map(|w| -w * w.ln())
        .sum()
}

/// Radon-Nikodym derivative: dν/dμ at each atom.
/// Returns density and absolute continuity verdict.
pub fn radon_nikodym(mu: &DiscreteMeasure, nu: &DiscreteMeasure) -> RadonNikodymResult {
    let mut density = Vec::with_capacity(mu.weights.len());
    let mut singular_mass = 0.0;

    for (i, &mu_w) in mu.weights.iter().enumerate() {
        let nu_w = nu.weights.get(i).copied().unwrap_or(0.0);
        if mu_w > 1e-300 {
            density.push(nu_w / mu_w);
        } else if nu_w > 1e-300 {
            density.push(f64::INFINITY);
            singular_mass += nu_w;
        } else {
            density.push(0.0);
        }
    }

    RadonNikodymResult {
        is_absolutely_continuous: singular_mass < 1e-10,
        density,
        singular_mass,
    }
}

/// Conditional expectation E[X | partition].
/// Partition is given as a mapping: atom index → cell index.
pub fn conditional_expectation(
    measure: &DiscreteMeasure,
    values: &[f64],
    partition: &[usize],
) -> Result<ConditionalExpectationResult, LambdaFailure> {
    let n = measure.weights.len();
    if values.len() != n || partition.len() != n {
        return Err(LambdaFailure::UndefinedTransformation);
    }

    let num_cells = partition.iter().max().map(|m| m + 1).unwrap_or(0);
    let mut cell_sums = vec![0.0; num_cells];
    let mut cell_masses = vec![0.0; num_cells];
    let mut cell_sizes = vec![0usize; num_cells];

    for i in 0..n {
        let c = partition[i];
        cell_sums[c] += measure.weights[i] * values[i];
        cell_masses[c] += measure.weights[i];
        cell_sizes[c] += 1;
    }

    let cell_values: Vec<f64> = cell_sums
        .iter()
        .zip(cell_masses.iter())
        .map(|(s, m)| if *m > 1e-300 { s / m } else { 0.0 })
        .collect();

    // Variance reduction
    let global_mean = compute_expectation(measure, values);
    let total_var: f64 = measure
        .weights
        .iter()
        .zip(values.iter())
        .map(|(w, v)| w * (v - global_mean).powi(2))
        .sum();
    let cond_var: f64 = (0..n)
        .map(|i| {
            let c = partition[i];
            measure.weights[i] * (values[i] - cell_values[c]).powi(2)
        })
        .sum();

    Ok(ConditionalExpectationResult {
        cell_values,
        cell_sizes,
        variance_reduction: total_var - cond_var,
    })
}

fn parse_floats(text: &str) -> Result<Vec<f64>, LambdaFailure> {
    let vals: Vec<f64> = text
        .split(|c: char| c == ',' || c == ' ' || c == '\n')
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.trim().parse::<f64>().ok())
        .collect();
    if vals.is_empty() {
        Err(LambdaFailure::UndefinedTransformation)
    } else {
        Ok(vals)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::operators::lambdas::LambdaOp;

    #[test]
    fn uniform_measure_has_max_entropy() {
        let m = construct_discrete_measure(&[1.0, 1.0, 1.0, 1.0]).unwrap();
        let h = shannon_entropy(&m);
        assert!((h - 4.0_f64.ln()).abs() < 1e-10);
    }

    #[test]
    fn dirac_measure_has_zero_entropy() {
        let m = construct_discrete_measure(&[1.0, 0.0, 0.0]).unwrap();
        let h = shannon_entropy(&m);
        assert!(h.abs() < 1e-10);
    }

    #[test]
    fn radon_nikodym_identity_gives_unit_density() {
        let m = construct_discrete_measure(&[0.5, 0.3, 0.2]).unwrap();
        let rn = radon_nikodym(&m, &m);
        assert!(rn.is_absolutely_continuous);
        for d in &rn.density {
            assert!((*d - 1.0).abs() < 1e-10);
        }
    }

    #[test]
    fn conditional_expectation_preserves_mean() {
        let m = construct_discrete_measure(&[0.25, 0.25, 0.25, 0.25]).unwrap();
        let vals = vec![1.0, 2.0, 3.0, 4.0];
        let partition = vec![0, 0, 1, 1];
        let ce = conditional_expectation(&m, &vals, &partition).unwrap();
        // E[E[X|F]] = E[X]
        let cond_mean: f64 = ce
            .cell_values
            .iter()
            .zip(vec![0.5, 0.5].iter())
            .map(|(v, w)| v * w)
            .sum();
        let global_mean = compute_expectation(&m, &vals);
        assert!((cond_mean - global_mean).abs() < 1e-10);
    }

    #[test]
    fn apply_via_trait() {
        let op = MeasureProbabilityLambda;
        let input = NemotronValue::Text("0.3, 0.5, 0.2".into());
        let out = op.apply(&input).unwrap();
        assert!(out.as_str().contains("total_mass="));
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::StrictLambdaContract for MeasureProbabilityLambda {}

impl crate::obstruction_engine::contracts::traits::operator_identity::OperatorIdentity for MeasureProbabilityLambda {
    fn name(&self) -> &'static str {
        "lambda_measure_probability"
    }
}

impl crate::obstruction_engine::contracts::traits::operator_identity::LambdaKind for MeasureProbabilityLambda {}
