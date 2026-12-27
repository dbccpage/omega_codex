//! Exact lower bounds from fractional packings of separator discrepancies.

use super::running_intersection::{measurement_strides, separator_tables};
use super::{
    check_tableau_size, scaled, solve_standard, validate_contexts, Equality, GluingContext,
    ProbabilisticGluingError, SolveError, SolveLimits,
};
use crate::BigInt;
use num_rational::BigRational;

#[derive(Debug, Eq, PartialEq)]
pub enum SeparatorPackingError {
    InvalidTable(ProbabilisticGluingError),
    CapacityCount { expected: usize, actual: usize },
    NegativeCapacity(usize),
    InvalidEndpoint { edge: usize, context: usize },
    SelfEdge(usize),
    WeightCount { expected: usize, actual: usize },
    NegativeWeight(usize),
    CapacityExceeded(usize),
    PriceCount { expected: usize, actual: usize },
    NegativePrice(usize),
    UncoveredEdge(usize),
    ValueMismatch,
    Solver(SolveError),
}

#[derive(Debug, Eq, PartialEq)]
pub struct SeparatorPackingBound {
    /// Total incident packing weight at each context.
    pub loads: Vec<BigRational>,
    /// A lower bound on the weighted joint repair cost.
    pub lower_bound: BigRational,
}

#[derive(Debug, Eq, PartialEq)]
pub struct SolvedSeparatorPacking {
    /// Optimal fractional edge weights in the caller's pair order.
    pub weights: Vec<BigRational>,
    /// Nonnegative prices certifying optimality within the packing problem.
    pub covering_prices: Vec<BigRational>,
    pub bound: SeparatorPackingBound,
    pub pivots: usize,
}

pub struct SeparatorPackingProblem<'a> {
    pairs: &'a [(usize, usize)],
    capacities: &'a [BigRational],
    discrepancies: Vec<BigRational>,
}

impl<'a> SeparatorPackingProblem<'a> {
    /// Use each context's nonnegative repair weight as its packing capacity.
    /// Each pair uses the full intersection of its two measurement scopes.
    pub fn new(
        measurements: usize,
        outcomes: usize,
        contexts: &[GluingContext],
        capacities: &'a [BigRational],
        pairs: &'a [(usize, usize)],
    ) -> Result<Self, SeparatorPackingError> {
        if outcomes == 0 {
            return Err(SeparatorPackingError::InvalidTable(
                ProbabilisticGluingError::EmptyAlphabet,
            ));
        }
        validate_contexts(measurements, outcomes, contexts)
            .map_err(SeparatorPackingError::InvalidTable)?;
        if capacities.len() != contexts.len() {
            return Err(SeparatorPackingError::CapacityCount {
                expected: contexts.len(),
                actual: capacities.len(),
            });
        }
        if let Some(i) = capacities.iter().position(|c| *c < BigRational::ZERO) {
            return Err(SeparatorPackingError::NegativeCapacity(i));
        }
        for (edge, &(left, right)) in pairs.iter().enumerate() {
            for context in [left, right] {
                if context >= contexts.len() {
                    return Err(SeparatorPackingError::InvalidEndpoint { edge, context });
                }
            }
            if left == right {
                return Err(SeparatorPackingError::SelfEdge(edge));
            }
        }
        let strides: Vec<_> = contexts
            .iter()
            .map(|context| measurement_strides(context, outcomes))
            .collect();
        let discrepancies = pairs
            .iter()
            .map(|&(left, right)| {
                separator_tables(
                    &contexts[left],
                    &contexts[right],
                    &strides[left],
                    &strides[right],
                    outcomes,
                )
                .map(|tables| tables.distance())
            })
            .collect::<Result<_, _>>()
            .map_err(SeparatorPackingError::InvalidTable)?;
        Ok(Self {
            pairs,
            capacities,
            discrepancies,
        })
    }

    pub fn discrepancies(&self) -> &[BigRational] {
        &self.discrepancies
    }

    /// Replay the incidence capacities and compute the exact lower bound.
    pub fn evaluate(
        &self,
        weights: &[BigRational],
    ) -> Result<SeparatorPackingBound, SeparatorPackingError> {
        if weights.len() != self.pairs.len() {
            return Err(SeparatorPackingError::WeightCount {
                expected: self.pairs.len(),
                actual: weights.len(),
            });
        }
        let mut loads = vec![BigRational::ZERO; self.capacities.len()];
        for (edge, (&(left, right), weight)) in self.pairs.iter().zip(weights).enumerate() {
            if *weight < BigRational::ZERO {
                return Err(SeparatorPackingError::NegativeWeight(edge));
            }
            loads[left] += weight;
            loads[right] += weight;
        }
        if let Some(context) = loads.iter().zip(self.capacities).position(|(a, b)| a > b) {
            return Err(SeparatorPackingError::CapacityExceeded(context));
        }
        let lower_bound = weights
            .iter()
            .zip(&self.discrepancies)
            .map(|(weight, gap)| weight * gap)
            .sum();
        Ok(SeparatorPackingBound { loads, lower_bound })
    }

    /// Check a feasible packing and a covering price vector with equal values.
    pub fn verify_optimum(
        &self,
        weights: &[BigRational],
        prices: &[BigRational],
    ) -> Result<SeparatorPackingBound, SeparatorPackingError> {
        let bound = self.evaluate(weights)?;
        if prices.len() != self.capacities.len() {
            return Err(SeparatorPackingError::PriceCount {
                expected: self.capacities.len(),
                actual: prices.len(),
            });
        }
        if let Some(i) = prices.iter().position(|price| *price < BigRational::ZERO) {
            return Err(SeparatorPackingError::NegativePrice(i));
        }
        if let Some(edge) = self
            .pairs
            .iter()
            .zip(&self.discrepancies)
            .position(|(&(left, right), gap)| &prices[left] + &prices[right] < *gap)
        {
            return Err(SeparatorPackingError::UncoveredEdge(edge));
        }
        let upper: BigRational = prices
            .iter()
            .zip(self.capacities)
            .map(|(price, capacity)| price * capacity)
            .sum();
        if bound.lower_bound != upper {
            return Err(SeparatorPackingError::ValueMismatch);
        }
        Ok(bound)
    }

    /// Optimize the lower bound over the supplied overlap pairs.
    ///
    /// The LP has one price per context, one slack per pair, and one cost
    /// variable. The dual provides the edge weights. Replay both sides
    /// against the rational discrepancies before returning.
    pub fn solve(
        &self,
        limits: SolveLimits,
    ) -> Result<SolvedSeparatorPacking, SeparatorPackingError> {
        let contexts = self.capacities.len();
        if self.pairs.is_empty() {
            return Ok(SolvedSeparatorPacking {
                weights: Vec::new(),
                covering_prices: vec![BigRational::ZERO; contexts],
                bound: self.evaluate(&[])?,
                pivots: 0,
            });
        }
        let columns = contexts
            .checked_add(self.pairs.len())
            .and_then(|n| n.checked_add(1))
            .ok_or(SeparatorPackingError::Solver(SolveError::TableauSizeLimit))?;
        let cost = columns - 1;
        let rows = self.pairs.len() + 1;
        check_tableau_size(columns, rows, limits).map_err(SeparatorPackingError::Solver)?;
        let mut equalities: Vec<_> = self
            .pairs
            .iter()
            .zip(&self.discrepancies)
            .enumerate()
            .map(|(edge, (&(left, right), gap))| Equality {
                entries: vec![
                    (left, gap.denom().clone()),
                    (right, gap.denom().clone()),
                    (contexts + edge, -gap.denom()),
                ],
                rhs: gap.numer().clone(),
            })
            .collect();
        let (numerators, denominator) = scaled(self.capacities);
        equalities.push(Equality {
            entries: numerators
                .into_iter()
                .enumerate()
                .filter(|(_, n)| *n != BigInt::ZERO)
                .map(|(context, n)| (context, -n))
                .chain([(cost, denominator)])
                .collect(),
            rhs: BigInt::ZERO,
        });
        let solution = solve_standard(&equalities, columns, cost, limits)
            .map_err(SeparatorPackingError::Solver)?;
        let weights: Vec<_> = self
            .discrepancies
            .iter()
            .zip(&solution.dual)
            .map(|(gap, price)| price * gap.denom())
            .collect();
        let covering_prices = solution.primal[..contexts].to_vec();
        let bound = self.verify_optimum(&weights, &covering_prices)?;
        if bound.lower_bound != solution.primal[cost] {
            return Err(SeparatorPackingError::ValueMismatch);
        }
        Ok(SolvedSeparatorPacking {
            weights,
            covering_prices,
            bound,
            pivots: solution.pivots,
        })
    }
}
