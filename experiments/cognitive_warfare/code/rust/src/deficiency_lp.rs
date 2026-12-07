//! Standard-form LP for uniform and prior-weighted finite experiment comparison.

use crate::bounded_loss::{PrimalError, SimulationCase, SimulationError, StochasticKernel};
use crate::BigInt;

mod compression;
mod decision;
mod least_favorable;
mod probabilistic_gluing;
mod simplex;
mod support_erasure;
pub use compression::{
    ClassificationRecoveryBound, CompressionError, CrossFiberRecoveryBound, FiberRecoveryError,
    MinimaxFiberRecovery, PointRecovery, PricedRecovery, PriorFiberRecovery, PriorPointRecovery,
    RecoveryLowerBound, RecoveryOptimality, RecoveryPerturbationBounds, RecoveryPriorCertificate,
    RecoverySegment, RecoveryUpperBound, RecoveryWitnessError, ReportCompression,
    StrongestPairRecoveryBound,
};
pub use decision::{DecisionWitness, DecisionWitnessError};
pub use least_favorable::{LeastFavorablePrior, PriorCertificateError};
pub use probabilistic_gluing::{
    biased_cycle_law, elimination_bags, fill_free_bags, minimum_closing_disagreement,
    probabilistic_join_forest, repair_probabilistic_common_separator, repair_probabilistic_pair,
    search_elimination_bags, solve_componentwise_gluing, BagDecomposition, BiasedCycleError,
    BiasedCycleLaw, CertifiedForestRepair, CertifiedProbabilisticGluing, CommonSeparatorError,
    CommonSeparatorRepair, EliminationBags, EliminationError, FactoredProbabilisticGluing,
    ForestRepairError, ForestRepairLp, GluingComponentSolution, GluingContext, JoinLaw,
    JoinLawError, PairGluingRepair, ProbabilisticGluingError, ProbabilisticGluingLp,
    SeparatorPackingBound, SeparatorPackingError, SeparatorPackingProblem, SolvedForestRepair,
    SolvedProbabilisticGluing, SolvedSeparatorPacking,
};
pub use simplex::{SolveError, SolveLimits, SolvedDeficiency};
pub use support_erasure::{
    CertifiedErasureRecovery, PriorErasureRecovery, PriorSupportRecovery, SupportErasureError,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProblemError {
    EmptyExperiment,
    ParameterCountMismatch,
    RaggedExperiment { parameter: usize },
    NegativeMass { parameter: usize },
    InconsistentMass { parameter: usize },
    PriorLengthMismatch,
    NegativePriorWeight { parameter: usize },
    ZeroPriorMass,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateError {
    NonpositiveDenominator,
    DimensionMismatch,
    NegativePrimal { column: usize },
    PrimalEquality { row: usize },
    DualInequality { column: usize },
    DualityGap,
    InvalidKernel(SimulationError),
    InvalidSimulation(PrimalError),
}

pub struct Equality {
    pub entries: Vec<(usize, BigInt)>,
    pub rhs: BigInt,
}

pub struct DeficiencyLp<'a> {
    rows: Vec<Equality>,
    source: &'a [Vec<BigInt>],
    target: &'a [Vec<BigInt>],
    inputs: usize,
    outputs: usize,
    columns: usize,
    mass_scale: BigInt,
    prior: Option<&'a [BigInt]>,
    prior_mass: BigInt,
}

/// All primal coordinates share one positive denominator, and all dual
/// coordinates share another. Dual numerators may be signed.
pub struct Certificate<'a> {
    pub primal: &'a [BigInt],
    pub primal_denominator: &'a BigInt,
    pub dual: &'a [BigInt],
    pub dual_denominator: &'a BigInt,
}

pub struct CertifiedDeficiency {
    pub kernel: StochasticKernel,
    /// Exact error in probability units, represented as numerator / denominator.
    pub numerator: BigInt,
    pub denominator: BigInt,
}

fn prior_total(weights: &[BigInt], parameters: usize) -> Result<BigInt, ProblemError> {
    if weights.len() != parameters {
        return Err(ProblemError::PriorLengthMismatch);
    }
    if let Some(parameter) = weights.iter().position(|weight| weight < &BigInt::ZERO) {
        return Err(ProblemError::NegativePriorWeight { parameter });
    }
    let total = weights.iter().sum();
    if total == BigInt::ZERO {
        return Err(ProblemError::ZeroPriorMass);
    }
    Ok(total)
}

impl<'a> DeficiencyLp<'a> {
    /// Build the LP from paired parameter rows on nonempty alphabets.
    /// All experiment rows must have the same positive integer mass.
    pub fn new(source: &'a [Vec<BigInt>], target: &'a [Vec<BigInt>]) -> Result<Self, ProblemError> {
        Self::build(source, target, None)
    }

    /// Minimize mean variation under the supplied nonnegative prior weights.
    pub fn with_prior(
        source: &'a [Vec<BigInt>],
        target: &'a [Vec<BigInt>],
        weights: &'a [BigInt],
    ) -> Result<Self, ProblemError> {
        Self::build(source, target, Some(weights))
    }

    fn build(
        source: &'a [Vec<BigInt>],
        target: &'a [Vec<BigInt>],
        prior: Option<&'a [BigInt]>,
    ) -> Result<Self, ProblemError> {
        if source.len() != target.len() {
            return Err(ProblemError::ParameterCountMismatch);
        }
        let (Some(first_source), Some(first_target)) = (source.first(), target.first()) else {
            return Err(ProblemError::EmptyExperiment);
        };
        let inputs = first_source.len();
        let outputs = first_target.len();
        if inputs == 0 || outputs == 0 {
            return Err(ProblemError::EmptyExperiment);
        }
        let mass_scale: BigInt = first_source.iter().sum();
        for (parameter, (p, q)) in source.iter().zip(target).enumerate() {
            if p.len() != inputs || q.len() != outputs {
                return Err(ProblemError::RaggedExperiment { parameter });
            }
            if p.iter().chain(q).any(|mass| *mass < BigInt::ZERO) {
                return Err(ProblemError::NegativeMass { parameter });
            }
            if mass_scale == BigInt::ZERO
                || p.iter().sum::<BigInt>() != mass_scale
                || q.iter().sum::<BigInt>() != mass_scale
            {
                return Err(ProblemError::InconsistentMass { parameter });
            }
        }

        let prior_mass = match prior {
            Some(weights) => prior_total(weights, source.len())?,
            None => BigInt::from(1),
        };
        let error_column = inputs * outputs;
        let mut next = error_column + 1;
        let mut rows = (0..inputs)
            .map(|i| Equality {
                entries: (0..outputs).map(|j| (i * outputs + j, 1.into())).collect(),
                rhs: 1.into(),
            })
            .collect::<Vec<_>>();
        let mut weighted_budget = vec![(error_column, (-2).into())];
        for (parameter, (p, q)) in source.iter().zip(target).enumerate() {
            let mut budget = vec![(error_column, (-2).into())];
            for (j, mass) in q.iter().enumerate() {
                let (absolute, upper, lower) = (next, next + 1, next + 2);
                next += 3;
                let mut positive = Vec::new();
                let mut negative = Vec::new();
                for (i, coefficient) in p.iter().enumerate() {
                    if *coefficient != BigInt::ZERO {
                        let column = i * outputs + j;
                        positive.push((column, coefficient.clone()));
                        negative.push((column, -coefficient));
                    }
                }
                positive.extend([(absolute, (-1).into()), (upper, 1.into())]);
                negative.extend([(absolute, (-1).into()), (lower, 1.into())]);
                rows.push(Equality {
                    entries: positive,
                    rhs: mass.clone(),
                });
                rows.push(Equality {
                    entries: negative,
                    rhs: -mass,
                });
                if let Some(weights) = prior {
                    weighted_budget.push((absolute, weights[parameter].clone()));
                } else {
                    budget.push((absolute, 1.into()));
                }
            }
            if prior.is_none() {
                budget.push((next, 1.into()));
                next += 1;
                rows.push(Equality {
                    entries: budget,
                    rhs: BigInt::ZERO,
                });
            }
        }
        if prior.is_some() {
            weighted_budget.push((next, 1.into()));
            next += 1;
            rows.push(Equality {
                entries: weighted_budget,
                rhs: BigInt::ZERO,
            });
        }
        Ok(Self {
            rows,
            source,
            target,
            inputs,
            outputs,
            columns: next,
            mass_scale,
            prior,
            prior_mass,
        })
    }

    pub fn rows(&self) -> &[Equality] {
        &self.rows
    }

    pub fn columns(&self) -> usize {
        self.columns
    }

    /// This column has cost one. All other columns have cost zero.
    pub fn error_column(&self) -> usize {
        self.inputs * self.outputs
    }

    pub fn verify(&self, cert: Certificate<'_>) -> Result<CertifiedDeficiency, CertificateError> {
        verify_standard(&self.rows, self.columns, self.error_column(), &cert)?;
        let error_column = self.error_column();
        let numerator = &cert.primal[error_column];
        let rows = cert.primal[..error_column]
            .chunks_exact(self.outputs)
            .map(<[_]>::to_vec)
            .collect();
        let kernel = StochasticKernel::new(rows, self.outputs, cert.primal_denominator.clone())
            .map_err(CertificateError::InvalidKernel)?;
        let cases = self
            .source
            .iter()
            .zip(self.target)
            .map(|(source, target)| SimulationCase { source, target })
            .collect::<Vec<_>>();
        let stride = 3 * self.outputs + usize::from(self.prior.is_none());
        let slacks = cert.primal[error_column + 1..]
            .chunks_exact(stride)
            .map(|parameter| {
                parameter[..3 * self.outputs]
                    .iter()
                    .step_by(3)
                    .cloned()
                    .collect()
            })
            .collect::<Vec<_>>();
        let replay = match self.prior {
            Some(weights) => kernel.verify_weighted_slacks(&cases, &slacks, weights, numerator),
            None => kernel.verify_primal_slacks(&cases, &slacks, numerator),
        };
        replay.map_err(CertificateError::InvalidSimulation)?;
        Ok(CertifiedDeficiency {
            kernel,
            numerator: numerator.clone(),
            denominator: cert.primal_denominator * &self.mass_scale * &self.prior_mass,
        })
    }
}

fn verify_standard(
    rows: &[Equality],
    columns: usize,
    error_column: usize,
    cert: &Certificate<'_>,
) -> Result<(), CertificateError> {
    if *cert.primal_denominator <= BigInt::ZERO || *cert.dual_denominator <= BigInt::ZERO {
        return Err(CertificateError::NonpositiveDenominator);
    }
    if cert.primal.len() != columns || cert.dual.len() != rows.len() {
        return Err(CertificateError::DimensionMismatch);
    }
    for (column, value) in cert.primal.iter().enumerate() {
        if *value < BigInt::ZERO {
            return Err(CertificateError::NegativePrimal { column });
        }
    }
    let mut transpose = vec![BigInt::ZERO; columns];
    let mut dual_value = BigInt::ZERO;
    for (row, (equality, dual)) in rows.iter().zip(cert.dual).enumerate() {
        let mut value = BigInt::ZERO;
        for (column, coefficient) in &equality.entries {
            value += coefficient * &cert.primal[*column];
            transpose[*column] += coefficient * dual;
        }
        if value != &equality.rhs * cert.primal_denominator {
            return Err(CertificateError::PrimalEquality { row });
        }
        dual_value += &equality.rhs * dual;
    }
    for (column, value) in transpose.iter().enumerate() {
        let limit = if column == error_column {
            cert.dual_denominator
        } else {
            &BigInt::ZERO
        };
        if value > limit {
            return Err(CertificateError::DualInequality { column });
        }
    }
    let numerator = &cert.primal[error_column];
    if numerator * cert.dual_denominator != dual_value * cert.primal_denominator {
        return Err(CertificateError::DualityGap);
    }
    Ok(())
}
