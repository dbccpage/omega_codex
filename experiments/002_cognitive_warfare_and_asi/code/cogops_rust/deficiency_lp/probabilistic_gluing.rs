//! Exact L1 repair to the marginals of a nonnegative joint distribution.

use super::simplex::{check_tableau_size, scaled, solve_standard};
use super::{verify_standard, Certificate, Equality, SolveError, SolveLimits};
use crate::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use std::collections::HashSet;

mod biased_cycle;
mod common_separator;
mod componentwise;
mod elimination;
mod forest_repair;
mod running_intersection;
mod separator_packing;
pub use biased_cycle::{
    biased_cycle_law, minimum_closing_disagreement, BiasedCycleError, BiasedCycleLaw,
};
pub use common_separator::{
    repair_probabilistic_common_separator, CommonSeparatorError, CommonSeparatorRepair,
};
pub use componentwise::{
    solve_componentwise_gluing, FactoredProbabilisticGluing, GluingComponentSolution,
};
pub use elimination::{
    elimination_bags, fill_free_bags, search_elimination_bags, EliminationBags, EliminationError,
};
pub use forest_repair::{
    BagDecomposition, CertifiedForestRepair, ForestRepairError, ForestRepairLp, SolvedForestRepair,
};
pub use running_intersection::{
    probabilistic_join_forest, repair_probabilistic_pair, JoinLaw, JoinLawError, PairGluingRepair,
};
pub use separator_packing::{
    SeparatorPackingBound, SeparatorPackingError, SeparatorPackingProblem, SolvedSeparatorPacking,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GluingContext {
    pub measurements: Vec<usize>,
    /// Lexicographic outcome rows in the supplied measurement order.
    pub probabilities: Vec<BigRational>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilisticGluingError {
    EmptyAlphabet,
    UnknownMeasurement {
        context: usize,
        measurement: usize,
    },
    DuplicateMeasurement {
        context: usize,
        measurement: usize,
    },
    ProbabilityCount {
        context: usize,
        expected: usize,
        actual: usize,
    },
    NegativeProbability {
        context: usize,
        cell: usize,
    },
    NonunitContext {
        context: usize,
    },
    Solver(SolveError),
    CostMismatch,
}

#[derive(Debug, Eq, PartialEq)]
pub struct CertifiedProbabilisticGluing {
    /// Probabilities of global words in lexicographic measurement order.
    pub joint: Vec<BigRational>,
    /// Repaired entries in the input context and cell order.
    pub marginals: Vec<BigRational>,
    /// Sum of absolute differences over every context and outcome cell.
    pub unweighted_l1: BigRational,
}

pub struct SolvedProbabilisticGluing {
    primal: Vec<BigInt>,
    primal_denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
    pub optimum: CertifiedProbabilisticGluing,
    pub pivots: usize,
}

impl SolvedProbabilisticGluing {
    pub fn certificate(&self) -> Certificate<'_> {
        Certificate {
            primal: &self.primal,
            primal_denominator: &self.primal_denominator,
            dual: &self.dual,
            dual_denominator: &self.dual_denominator,
        }
    }
}

pub struct ProbabilisticGluingLp {
    rows: Vec<Equality>,
    columns: usize,
    joint_count: usize,
    mass_scale: BigInt,
}

const SIZE_LIMIT: ProbabilisticGluingError =
    ProbabilisticGluingError::Solver(SolveError::TableauSizeLimit);

fn power(base: usize, exponent: usize) -> Result<usize, ProbabilisticGluingError> {
    if base == 1 {
        return Ok(1);
    }
    let exponent = u32::try_from(exponent).map_err(|_| SIZE_LIMIT)?;
    base.checked_pow(exponent).ok_or(SIZE_LIMIT)
}

fn validate_scope(
    measurements: usize,
    scope: &[usize],
    context: usize,
) -> Result<(), ProbabilisticGluingError> {
    let mut seen = HashSet::with_capacity(scope.len());
    for &measurement in scope {
        if measurement >= measurements {
            return Err(ProbabilisticGluingError::UnknownMeasurement {
                context,
                measurement,
            });
        }
        if !seen.insert(measurement) {
            return Err(ProbabilisticGluingError::DuplicateMeasurement {
                context,
                measurement,
            });
        }
    }
    Ok(())
}

fn validate_contexts(
    measurements: usize,
    outcomes: usize,
    contexts: &[GluingContext],
) -> Result<usize, ProbabilisticGluingError> {
    let mut cells = 0_usize;
    let one = BigRational::from_integer(1.into());
    for (context, local) in contexts.iter().enumerate() {
        validate_scope(measurements, &local.measurements, context)?;
        let expected = power(outcomes, local.measurements.len())?;
        if expected != local.probabilities.len() {
            return Err(ProbabilisticGluingError::ProbabilityCount {
                context,
                expected,
                actual: local.probabilities.len(),
            });
        }
        if let Some(cell) = local
            .probabilities
            .iter()
            .position(|p| *p < BigRational::ZERO)
        {
            return Err(ProbabilisticGluingError::NegativeProbability { context, cell });
        }
        if local.probabilities.iter().sum::<BigRational>() != one {
            return Err(ProbabilisticGluingError::NonunitContext { context });
        }
        cells = cells.checked_add(expected).ok_or(SIZE_LIMIT)?;
    }
    Ok(cells)
}

impl ProbabilisticGluingLp {
    /// Build the LP within the given tableau bound, before enumerating global words.
    /// The target rows must be normalized. Compatibility across overlaps is optional.
    pub fn new(
        measurements: usize,
        outcomes: usize,
        contexts: &[GluingContext],
        limits: SolveLimits,
    ) -> Result<Self, ProbabilisticGluingError> {
        if outcomes == 0 {
            return Err(ProbabilisticGluingError::EmptyAlphabet);
        }
        let joint_count = power(outcomes, measurements)?;
        let cells = validate_contexts(measurements, outcomes, contexts)?;
        let columns = joint_count
            .checked_add(1)
            .and_then(|start| {
                cells
                    .checked_mul(3)
                    .and_then(|extra| start.checked_add(extra))
            })
            .ok_or(SIZE_LIMIT)?;
        let equations = cells
            .checked_mul(2)
            .and_then(|n| n.checked_add(2))
            .ok_or(SIZE_LIMIT)?;
        check_tableau_size(columns, equations, limits).map_err(ProbabilisticGluingError::Solver)?;
        let mass_scale = contexts
            .iter()
            .flat_map(|ctx| &ctx.probabilities)
            .fold(BigInt::from(1), |scale, p| scale.lcm(p.denom()));
        let mut rows = Vec::with_capacity(equations);
        rows.push(Equality {
            entries: (0..joint_count).map(|column| (column, 1.into())).collect(),
            rhs: 1.into(),
        });
        let mut total = vec![(joint_count, (-1).into())];
        let mut slack = joint_count + 1;
        for context in contexts {
            let strides = context
                .measurements
                .iter()
                .map(|&m| power(outcomes, measurements - m - 1))
                .collect::<Result<Vec<_>, _>>()?;
            let mut per_cell = vec![Vec::new(); context.probabilities.len()];
            for column in 0..joint_count {
                let cell = strides.iter().fold(0, |index, stride| {
                    index * outcomes + (column / stride) % outcomes
                });
                per_cell[cell].push(column);
            }
            for (p, contributors) in context.probabilities.iter().zip(per_cell) {
                let rhs = p.numer() * (&mass_scale / p.denom());
                let mut upper: Vec<_> = contributors
                    .iter()
                    .map(|&column| (column, mass_scale.clone()))
                    .collect();
                let mut lower: Vec<_> = contributors
                    .into_iter()
                    .map(|column| (column, -&mass_scale))
                    .collect();
                upper.extend([(slack, (-1).into()), (slack + 1, 1.into())]);
                lower.extend([(slack, (-1).into()), (slack + 2, 1.into())]);
                rows.push(Equality {
                    entries: upper,
                    rhs: rhs.clone(),
                });
                rows.push(Equality {
                    entries: lower,
                    rhs: -rhs,
                });
                total.push((slack, 1.into()));
                slack += 3;
            }
        }
        rows.push(Equality {
            entries: total,
            rhs: BigInt::ZERO,
        });
        Ok(Self {
            rows,
            columns,
            joint_count,
            mass_scale,
        })
    }

    /// Replay primal feasibility, the dual bound and zero gap, and reconstruct the repair.
    pub fn verify(
        &self,
        certificate: Certificate<'_>,
    ) -> Result<CertifiedProbabilisticGluing, ProbabilisticGluingError> {
        verify_standard(&self.rows, self.columns, self.joint_count, &certificate)
            .map_err(|error| ProbabilisticGluingError::Solver(SolveError::Certificate(error)))?;
        let denominator = &self.mass_scale * certificate.primal_denominator;
        let mut actual_cost = BigInt::ZERO;
        let marginals = self.rows[1..self.rows.len() - 1]
            .iter()
            .step_by(2)
            .map(|row| {
                let predicted: BigInt = row
                    .entries
                    .iter()
                    .take_while(|(column, _)| *column < self.joint_count)
                    .map(|(column, coefficient)| coefficient * &certificate.primal[*column])
                    .sum();
                let residual = &predicted - &row.rhs * certificate.primal_denominator;
                actual_cost += residual.clone().max(-residual);
                BigRational::new(predicted, denominator.clone())
            })
            .collect();
        if actual_cost != certificate.primal[self.joint_count] {
            return Err(ProbabilisticGluingError::CostMismatch);
        }
        let joint = certificate.primal[..self.joint_count]
            .iter()
            .map(|numerator| {
                BigRational::new(numerator.clone(), certificate.primal_denominator.clone())
            })
            .collect();
        Ok(CertifiedProbabilisticGluing {
            joint,
            marginals,
            unweighted_l1: BigRational::new(actual_cost, denominator),
        })
    }

    pub fn solve(
        &self,
        limits: SolveLimits,
    ) -> Result<SolvedProbabilisticGluing, ProbabilisticGluingError> {
        let solution = solve_standard(&self.rows, self.columns, self.joint_count, limits)
            .map_err(ProbabilisticGluingError::Solver)?;
        let (primal, primal_denominator) = scaled(&solution.primal);
        let (dual, dual_denominator) = scaled(&solution.dual);
        let optimum = self.verify(Certificate {
            primal: &primal,
            primal_denominator: &primal_denominator,
            dual: &dual,
            dual_denominator: &dual_denominator,
        })?;
        Ok(SolvedProbabilisticGluing {
            primal,
            primal_denominator,
            dual,
            dual_denominator,
            optimum,
            pivots: solution.pivots,
        })
    }
}
