//! Exact weighted repair on covers with disjoint private scopes.

use super::running_intersection::{
    conditional_table, measurement_strides, project_table, projected_cell, Factor, JoinLaw,
};
use super::{power, validate_contexts, GluingContext, ProbabilisticGluingError};
use num_rational::BigRational;
use std::collections::HashMap;

#[derive(Debug, Eq, PartialEq)]
pub enum CommonSeparatorError {
    InvalidTable(ProbabilisticGluingError),
    WeightCount { expected: usize, actual: usize },
    NegativeWeight(usize),
    SharedPrivateMeasurement { context: usize, measurement: usize },
    OptimalityCertificate,
}

#[derive(Debug)]
pub struct CommonSeparatorRepair {
    /// Shared measurements in the first context's order.
    pub separator: Vec<usize>,
    pub separator_marginal: Vec<BigRational>,
    /// A common supporting slope on the separator simplex.
    pub slope: BigRational,
    pub joint: JoinLaw,
    /// Repaired tables in the input context and cell order.
    pub marginals: Vec<Vec<BigRational>>,
    pub weighted_l1: BigRational,
}

struct Segment {
    cell: usize,
    slope: BigRational,
    width: BigRational,
}

fn minimize_separator(
    observations: &[Vec<BigRational>],
    weights: &[BigRational],
    cells: usize,
) -> Result<(Vec<BigRational>, BigRational), CommonSeparatorError> {
    let one = BigRational::from_integer(1.into());
    let total: BigRational = weights.iter().sum();
    let mut segments = Vec::new();
    for cell in 0..cells {
        let mut events: Vec<_> = observations
            .iter()
            .map(|table| &table[cell])
            .zip(weights)
            .collect();
        events.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut from = BigRational::ZERO;
        let mut slope = -&total;
        for (at, weight) in events {
            if *at > from {
                segments.push(Segment {
                    cell,
                    slope: slope.clone(),
                    width: at - &from,
                });
                from = at.clone();
            }
            slope += weight + weight;
        }
        if from < one {
            segments.push(Segment {
                cell,
                slope,
                width: &one - from,
            });
        }
    }
    segments.sort_by(|a, b| a.slope.cmp(&b.slope));
    let mut marginal = vec![BigRational::ZERO; cells];
    let mut remaining = one.clone();
    for segment in segments {
        let take = segment.width.min(remaining.clone());
        marginal[segment.cell] += &take;
        remaining -= take;
        if remaining == BigRational::ZERO {
            verify_slope(observations, weights, &marginal, &segment.slope, &one)?;
            return Ok((marginal, segment.slope));
        }
    }
    Err(CommonSeparatorError::OptimalityCertificate)
}

fn verify_slope(
    observations: &[Vec<BigRational>],
    weights: &[BigRational],
    marginal: &[BigRational],
    slope: &BigRational,
    one: &BigRational,
) -> Result<(), CommonSeparatorError> {
    if marginal.iter().sum::<BigRational>() != *one {
        return Err(CommonSeparatorError::OptimalityCertificate);
    }
    for (cell, mass) in marginal.iter().enumerate() {
        if mass < &BigRational::ZERO || mass > one {
            return Err(CommonSeparatorError::OptimalityCertificate);
        }
        let mut left = BigRational::ZERO;
        let mut right = BigRational::ZERO;
        for (table, weight) in observations.iter().zip(weights) {
            left += if table[cell] < *mass {
                weight.clone()
            } else {
                -weight
            };
            right += if table[cell] <= *mass {
                weight.clone()
            } else {
                -weight
            };
        }
        if (mass > &BigRational::ZERO && left > *slope) || (mass < one && right < *slope) {
            return Err(CommonSeparatorError::OptimalityCertificate);
        }
    }
    Ok(())
}

/// Minimize weighted entrywise L1 repair when every two scopes intersect in the
/// same separator. The rest of each scope is private to that context.
///
/// The solver allocates tables only on the supplied scopes and their separator.
/// It minimizes the separator objective by increasing slope and verifies a
/// supporting slope before constructing the factored joint law.
pub fn repair_probabilistic_common_separator(
    measurements: usize,
    outcomes: usize,
    contexts: &[GluingContext],
    weights: &[BigRational],
) -> Result<CommonSeparatorRepair, CommonSeparatorError> {
    if outcomes == 0 {
        return Err(CommonSeparatorError::InvalidTable(
            ProbabilisticGluingError::EmptyAlphabet,
        ));
    }
    validate_contexts(measurements, outcomes, contexts)
        .map_err(CommonSeparatorError::InvalidTable)?;
    if weights.len() != contexts.len() {
        return Err(CommonSeparatorError::WeightCount {
            expected: contexts.len(),
            actual: weights.len(),
        });
    }
    if let Some(i) = weights
        .iter()
        .position(|weight| *weight < BigRational::ZERO)
    {
        return Err(CommonSeparatorError::NegativeWeight(i));
    }

    let mut incidence = HashMap::new();
    for (context, local) in contexts.iter().enumerate() {
        for &m in &local.measurements {
            let count = incidence.entry(m).or_insert((0, context));
            count.0 += 1;
        }
    }
    for (context, local) in contexts.iter().enumerate() {
        for &measurement in &local.measurements {
            let (count, first) = incidence[&measurement];
            if count != contexts.len() && first != context {
                return Err(CommonSeparatorError::SharedPrivateMeasurement {
                    context,
                    measurement,
                });
            }
        }
    }
    let separator: Vec<_> = contexts
        .first()
        .into_iter()
        .flat_map(|local| &local.measurements)
        .copied()
        .filter(|m| incidence[m].0 == contexts.len())
        .collect();
    let cells = power(outcomes, separator.len()).map_err(CommonSeparatorError::InvalidTable)?;
    let strides: Vec<Vec<_>> = contexts
        .iter()
        .map(|local| {
            let strides = measurement_strides(local, outcomes);
            separator.iter().map(|m| strides[m]).collect()
        })
        .collect();
    let observations: Vec<_> = contexts
        .iter()
        .zip(&strides)
        .map(|(local, strides)| project_table(&local.probabilities, strides, outcomes, cells))
        .collect();
    let (separator_marginal, slope) = minimize_separator(&observations, weights, cells)?;
    let weighted_l1 = observations
        .iter()
        .zip(weights)
        .map(|(old, weight)| {
            let cost: BigRational = old
                .iter()
                .zip(&separator_marginal)
                .map(|(a, b)| a.max(b) - a.min(b))
                .sum();
            weight * cost
        })
        .sum();
    let mut factors = vec![Factor {
        measurements: separator.clone(),
        weights: separator_marginal.clone(),
    }];
    let mut marginals = Vec::with_capacity(contexts.len());
    for ((local, strides), old) in contexts.iter().zip(strides).zip(observations) {
        let conditional = conditional_table(&local.probabilities, &strides, outcomes, &old);
        marginals.push(
            conditional
                .iter()
                .enumerate()
                .map(|(cell, weight)| {
                    weight * &separator_marginal[projected_cell(cell, &strides, outcomes)]
                })
                .collect(),
        );
        factors.push(Factor {
            measurements: local.measurements.clone(),
            weights: conditional,
        });
    }
    Ok(CommonSeparatorRepair {
        separator,
        separator_marginal,
        slope,
        joint: JoinLaw::from_factors(measurements, outcomes, factors),
        marginals,
        weighted_l1,
    })
}
