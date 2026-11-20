use num_traits::{One, Signed, Zero};
use engine_number_theory::rational::Rational;

use crate::error::ClassicalShadowError;
use crate::simplex::ProbabilitySimplex;
use crate::stochastic_map::StochasticMap;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SignedRepresentationError {
    #[error("empty carrier, nonpositive total, or invalid report partition")]
    InvalidCarrier,
    #[error("instrument matrices must be nonempty square matrices on the carrier")]
    InvalidShape,
    #[error("sum of outcome row masses at {row} is {mass}, not one")]
    MassNotPreserved { row: usize, mass: Rational },
    #[error("outcome {outcome} rows {first},{second} in one source block disagree on target block {target}")]
    NotDescending {
        outcome: usize,
        first: usize,
        second: usize,
        target: usize,
    },
    #[error("outcome {outcome} has negative report transition at ({source_report},{target})")]
    NegativeReportTransition {
        outcome: usize,
        source_report: usize,
        target: usize,
    },
    #[error("classical probability refusal: {0}")]
    Classical(#[from] ClassicalShadowError),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedValuation {
    masses: Vec<Rational>,
}

impl SignedValuation {
    pub fn from_weights(weights: Vec<Rational>) -> Result<Self, SignedRepresentationError> {
        let total: Rational = weights.iter().cloned().sum();
        if weights.is_empty() || !total.is_positive() {
            return Err(SignedRepresentationError::InvalidCarrier);
        }
        Ok(Self {
            masses: weights.into_iter().map(|w| w / &total).collect(),
        })
    }
    pub fn masses(&self) -> &[Rational] {
        &self.masses
    }
    pub fn negative_indicator(&self) -> Option<(usize, Rational)> {
        self.masses
            .iter()
            .enumerate()
            .find(|(_, mass)| mass.is_negative())
            .map(|(i, mass)| (i, mass.clone()))
    }
    pub fn negativity(&self) -> Rational {
        self.masses
            .iter()
            .filter(|p| p.is_negative())
            .map(|p| -p)
            .sum()
    }
    pub fn jordan_parts(&self) -> (Vec<Rational>, Vec<Rational>) {
        (
            self.masses
                .iter()
                .map(|p| p.clone().max(Rational::zero()))
                .collect(),
            self.masses
                .iter()
                .map(|p| (-p).max(Rational::zero()))
                .collect(),
        )
    }
    pub fn expectation_negativity_bound(
        &self,
        readouts: &[Rational],
        bound: Rational,
    ) -> Result<SignedExpectationBound, SignedRepresentationError> {
        if readouts.len() != self.masses.len()
            || !bound.is_positive()
            || readouts.iter().any(|x| x.abs() > bound)
        {
            return Err(SignedRepresentationError::InvalidCarrier);
        }
        let expectation: Rational = self.masses.iter().zip(readouts).map(|(w, f)| w * f).sum();
        let negativity = self.negativity();
        let upper_bound = &bound * (Rational::one() + &negativity + &negativity);
        let required_negativity = ((expectation.abs() / &bound - Rational::one())
            / Rational::from_integer(2.into()))
        .max(Rational::zero());
        Ok(SignedExpectationBound {
            expectation,
            negativity,
            upper_bound,
            required_negativity,
        })
    }

    pub fn report_state(
        &self,
        reports: &[usize],
        count: usize,
    ) -> Result<ProbabilitySimplex, SignedRepresentationError> {
        validate_partition(reports, count, self.masses.len())?;
        let mut blocks = vec![Rational::zero(); count];
        for (mass, &report) in self.masses.iter().zip(reports) {
            blocks[report] += mass;
        }
        Ok(ProbabilitySimplex::try_new(blocks)?)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedExpectationBound {
    pub expectation: Rational,
    pub negativity: Rational,
    pub upper_bound: Rational,
    pub required_negativity: Rational,
}

fn validate_partition(
    reports: &[usize],
    count: usize,
    size: usize,
) -> Result<(), SignedRepresentationError> {
    if size == 0
        || count == 0
        || reports.len() != size
        || reports.iter().any(|&r| r >= count)
        || (0..count).any(|r| !reports.contains(&r))
    {
        return Err(SignedRepresentationError::InvalidCarrier);
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct SignedInstrumentQuotient {
    reports: Vec<usize>,
    outcome_maps: Vec<Vec<Vec<Rational>>>,
    forgetting: StochasticMap,
}
impl SignedInstrumentQuotient {
    pub fn try_new(
        reports: Vec<usize>,
        count: usize,
        maps: Vec<Vec<Vec<Rational>>>,
    ) -> Result<Self, SignedRepresentationError> {
        let size = reports.len();
        validate_partition(&reports, count, size)?;
        if maps.is_empty()
            || maps
                .iter()
                .any(|m| m.len() != size || m.iter().any(|row| row.len() != size))
        {
            return Err(SignedRepresentationError::InvalidShape);
        }
        for row in 0..size {
            let mass: Rational = maps.iter().flat_map(|m| m[row].iter()).cloned().sum();
            if !mass.is_one() {
                return Err(SignedRepresentationError::MassNotPreserved { row, mass });
            }
        }
        let representatives: Vec<usize> = (0..count)
            .map(|r| {
                reports
                    .iter()
                    .position(|&x| x == r)
                    .expect("surjective partition")
            })
            .collect();
        let mut outcome_maps = Vec::with_capacity(maps.len());
        for (outcome, map) in maps.iter().enumerate() {
            let mut quotient = vec![vec![Rational::zero(); count]; count];
            for row in 0..size {
                let source = reports[row];
                for target in 0..count {
                    let block_sum: Rational = map[row]
                        .iter()
                        .zip(&reports)
                        .filter(|(_, r)| **r == target)
                        .map(|(x, _)| x.clone())
                        .sum();
                    if row == representatives[source] {
                        quotient[source][target] = block_sum;
                    } else if quotient[source][target] != block_sum {
                        return Err(SignedRepresentationError::NotDescending {
                            outcome,
                            first: representatives[source],
                            second: row,
                            target,
                        });
                    }
                }
            }
            for source in 0..count {
                for target in 0..count {
                    if quotient[source][target].is_negative() {
                        return Err(SignedRepresentationError::NegativeReportTransition {
                            outcome,
                            source_report: source,
                            target,
                        });
                    }
                }
            }
            outcome_maps.push(quotient);
        }
        let mut total = vec![vec![Rational::zero(); count]; count];
        for map in &outcome_maps {
            for i in 0..count {
                for j in 0..count {
                    total[i][j] += &map[i][j];
                }
            }
        }
        let forgetting =
            StochasticMap::try_from_rows(count, count, total, "signed-instrument-report-quotient")?;
        Ok(Self {
            reports,
            outcome_maps,
            forgetting,
        })
    }
    pub fn reports(&self) -> &[usize] {
        &self.reports
    }
    pub fn outcome_maps(&self) -> &[Vec<Vec<Rational>>] {
        &self.outcome_maps
    }
    pub fn forgetting(&self) -> &StochasticMap {
        &self.forgetting
    }
}
