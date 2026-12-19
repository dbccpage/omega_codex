use crate::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LossError {
    LengthMismatch,
    NonpositiveScale,
    LossOutOfRange { index: usize },
    UnequalMass,
}

#[derive(Debug, Eq, PartialEq)]
pub struct LossBound {
    /// Difference of expected losses in supplied mass units, times the loss scale.
    pub gap_numerator: BigInt,
    /// Half the sum of absolute mass differences, in supplied mass units.
    pub variation: BigInt,
    /// Indicator of the coordinates attaining the positive loss gap at full scale.
    pub attaining_event: Vec<bool>,
}

/// Compute sharp bounded-loss transfer for integer masses and scaled losses.
///
/// The represented loss is `loss[i] / scale`; divide the gap numerator by
/// `scale` for the difference in mass units. Signed masses are admitted for
/// the algebraic inequality. For probabilities the inputs need their own
/// nonnegativity and normalization.
pub fn bounded_loss(
    source: &[BigInt],
    target: &[BigInt],
    loss: &[BigInt],
    scale: &BigInt,
) -> Result<LossBound, LossError> {
    if source.len() != target.len() || source.len() != loss.len() {
        return Err(LossError::LengthMismatch);
    }
    if *scale <= BigInt::ZERO {
        return Err(LossError::NonpositiveScale);
    }

    let mut variation = BigInt::ZERO;
    let mut mass_difference = BigInt::ZERO;
    let mut gap_numerator = BigInt::ZERO;
    let mut attaining_event = Vec::with_capacity(source.len());
    for (index, ((p, q), value)) in source.iter().zip(target).zip(loss).enumerate() {
        if *value < BigInt::ZERO || value > scale {
            return Err(LossError::LossOutOfRange { index });
        }
        let delta = p - q;
        let positive = delta > BigInt::ZERO;
        attaining_event.push(positive);
        if positive {
            variation += &delta;
        }
        mass_difference += &delta;
        gap_numerator += delta * value;
    }
    if mass_difference != BigInt::ZERO {
        return Err(LossError::UnequalMass);
    }
    Ok(LossBound {
        gap_numerator,
        variation,
        attaining_event,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SimulationError {
    NonpositiveDenominator,
    InvalidRow { row: usize },
    SourceLengthMismatch,
    NegativeSourceMass { index: usize },
    NegativeTargetMass { parameter: usize, index: usize },
    InvalidLoss { parameter: usize, error: LossError },
    NonpositiveLossScale,
    NegativeTolerance,
    ExcessVariation { parameter: usize },
}

pub struct StochasticKernel {
    rows: Vec<Vec<BigInt>>,
    outputs: usize,
    denominator: BigInt,
}

pub struct RiskCase<'a> {
    pub source: &'a [BigInt],
    pub target: &'a [BigInt],
    pub loss: &'a [BigInt],
}

pub struct WeightedEvent<'a> {
    pub source: &'a [BigInt],
    pub target: &'a [BigInt],
    pub weight: &'a BigInt,
    pub event: &'a [bool],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeficiencyError {
    NegativeWeight { parameter: usize },
    ZeroWeight,
    EventLengthMismatch { parameter: usize },
    InvalidSimulation(SimulationError),
    BoundsDoNotMatch,
}

pub struct SimulationCase<'a> {
    pub source: &'a [BigInt],
    pub target: &'a [BigInt],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrimalError {
    InvalidSource {
        parameter: usize,
        error: SimulationError,
    },
    TargetLengthMismatch {
        parameter: usize,
    },
    NegativeTargetMass {
        parameter: usize,
        index: usize,
    },
    UnequalMass {
        parameter: usize,
    },
    NegativeTolerance,
    SlackParameterCountMismatch,
    PriorParameterCountMismatch,
    NegativePriorWeight {
        parameter: usize,
    },
    ExcessWeightedSlack,
    SlackLengthMismatch {
        parameter: usize,
    },
    SlackTooSmall {
        parameter: usize,
        index: usize,
    },
    ExcessSlack {
        parameter: usize,
    },
}

pub struct SimulationChain<'a> {
    pub source: &'a [BigInt],
    pub intermediate: &'a [BigInt],
    pub target: &'a [BigInt],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompositionError {
    IncompatibleAlphabets,
    FirstLeg(PrimalError),
    SecondLeg(PrimalError),
    Composed(PrimalError),
}

pub struct ComposedSimulation {
    pub kernel: StochasticKernel,
    /// Uniform bound in composed numerator units.
    pub tolerance: BigInt,
}

impl StochasticKernel {
    /// Each entry represents its numerator divided by the common denominator.
    pub fn new(
        rows: Vec<Vec<BigInt>>,
        outputs: usize,
        denominator: BigInt,
    ) -> Result<Self, SimulationError> {
        if denominator <= BigInt::ZERO {
            return Err(SimulationError::NonpositiveDenominator);
        }
        for (row, entries) in rows.iter().enumerate() {
            if entries.len() != outputs
                || entries.iter().any(|entry| *entry < BigInt::ZERO)
                || entries.iter().sum::<BigInt>() != denominator
            {
                return Err(SimulationError::InvalidRow { row });
            }
        }
        Ok(Self {
            rows,
            outputs,
            denominator,
        })
    }

    /// Output numerators are in source mass units multiplied by the kernel denominator.
    pub fn simulate(&self, source: &[BigInt]) -> Result<Vec<BigInt>, SimulationError> {
        if source.len() != self.rows.len() {
            return Err(SimulationError::SourceLengthMismatch);
        }
        for (index, mass) in source.iter().enumerate() {
            if *mass < BigInt::ZERO {
                return Err(SimulationError::NegativeSourceMass { index });
            }
        }
        Ok(self.apply_numerators(source))
    }

    fn apply_numerators(&self, source: &[BigInt]) -> Vec<BigInt> {
        let mut output = vec![BigInt::ZERO; self.outputs];
        for (mass, row) in source.iter().zip(&self.rows) {
            for (value, entry) in output.iter_mut().zip(row) {
                *value += mass * entry;
            }
        }
        output
    }

    /// The denominator shared by the stored kernel entries.
    pub fn denominator(&self) -> &BigInt {
        &self.denominator
    }

    pub(crate) fn numerator_rows(&self) -> &[Vec<BigInt>] {
        &self.rows
    }

    /// Apply this kernel first and the supplied kernel second.
    pub fn compose(&self, second: &Self) -> Result<Self, CompositionError> {
        if self.outputs != second.rows.len() {
            return Err(CompositionError::IncompatibleAlphabets);
        }
        let rows = self
            .rows
            .iter()
            .map(|row| second.apply_numerators(row))
            .collect();
        Ok(Self {
            rows,
            outputs: second.outputs,
            denominator: &self.denominator * &second.denominator,
        })
    }

    /// Check both leg tolerances and replay their sum on the composed kernel.
    pub fn compose_certified(
        &self,
        second: &Self,
        cases: &[SimulationChain<'_>],
        first_tolerance: &BigInt,
        second_tolerance: &BigInt,
    ) -> Result<ComposedSimulation, CompositionError> {
        let kernel = self.compose(second)?;
        let first_cases = cases
            .iter()
            .map(|case| SimulationCase {
                source: case.source,
                target: case.intermediate,
            })
            .collect::<Vec<_>>();
        let second_cases = cases
            .iter()
            .map(|case| SimulationCase {
                source: case.intermediate,
                target: case.target,
            })
            .collect::<Vec<_>>();
        self.check_tolerance(&first_cases, first_tolerance)
            .map_err(CompositionError::FirstLeg)?;
        second
            .check_tolerance(&second_cases, second_tolerance)
            .map_err(CompositionError::SecondLeg)?;
        let tolerance =
            first_tolerance * &second.denominator + second_tolerance * &self.denominator;
        let composed_cases = cases
            .iter()
            .map(|case| SimulationCase {
                source: case.source,
                target: case.target,
            })
            .collect::<Vec<_>>();
        kernel
            .check_tolerance(&composed_cases, &tolerance)
            .map_err(CompositionError::Composed)?;
        Ok(ComposedSimulation { kernel, tolerance })
    }

    fn check_tolerance(
        &self,
        cases: &[SimulationCase<'_>],
        tolerance: &BigInt,
    ) -> Result<(), PrimalError> {
        if *tolerance < BigInt::ZERO {
            return Err(PrimalError::NegativeTolerance);
        }
        for (parameter, case) in cases.iter().enumerate() {
            let variation: BigInt = self
                .residuals(parameter, case)?
                .into_iter()
                .filter(|delta| *delta > BigInt::ZERO)
                .sum();
            if &variation > tolerance {
                return Err(PrimalError::ExcessSlack { parameter });
            }
        }
        Ok(())
    }

    fn residuals(
        &self,
        parameter: usize,
        case: &SimulationCase<'_>,
    ) -> Result<Vec<BigInt>, PrimalError> {
        let mut simulated = self
            .simulate(case.source)
            .map_err(|error| PrimalError::InvalidSource { parameter, error })?;
        if case.target.len() != self.outputs {
            return Err(PrimalError::TargetLengthMismatch { parameter });
        }
        for (index, (value, mass)) in simulated.iter_mut().zip(case.target).enumerate() {
            if *mass < BigInt::ZERO {
                return Err(PrimalError::NegativeTargetMass { parameter, index });
            }
            *value -= mass * &self.denominator;
        }
        if simulated.iter().sum::<BigInt>() != BigInt::ZERO {
            return Err(PrimalError::UnequalMass { parameter });
        }
        Ok(simulated)
    }

    /// Construct the least slack at each coordinate in simulated numerator units.
    pub fn minimal_slacks(
        &self,
        cases: &[SimulationCase<'_>],
    ) -> Result<Vec<Vec<BigInt>>, PrimalError> {
        cases
            .iter()
            .enumerate()
            .map(|(parameter, case)| {
                Ok(self
                    .residuals(parameter, case)?
                    .into_iter()
                    .map(|value| if value < BigInt::ZERO { -value } else { value })
                    .collect())
            })
            .collect()
    }

    /// Replay supplied linear inequalities against the original source and target masses.
    ///
    /// Each supplied slack must dominate both signs of the residual. Each row
    /// sum must be at most twice the uniform error in simulated numerator units.
    pub fn verify_primal_slacks(
        &self,
        cases: &[SimulationCase<'_>],
        slacks: &[Vec<BigInt>],
        epsilon: &BigInt,
    ) -> Result<(), PrimalError> {
        if *epsilon < BigInt::ZERO {
            return Err(PrimalError::NegativeTolerance);
        }
        if slacks.len() != cases.len() {
            return Err(PrimalError::SlackParameterCountMismatch);
        }
        let budget = epsilon * 2;
        for (parameter, (case, slack)) in cases.iter().zip(slacks).enumerate() {
            if self.checked_slack_total(parameter, case, slack)? > budget {
                return Err(PrimalError::ExcessSlack { parameter });
            }
        }
        Ok(())
    }

    /// Replay the shared weighted budget in unnormalized prior numerator units.
    pub(crate) fn verify_weighted_slacks(
        &self,
        cases: &[SimulationCase<'_>],
        slacks: &[Vec<BigInt>],
        weights: &[BigInt],
        epsilon: &BigInt,
    ) -> Result<(), PrimalError> {
        if *epsilon < BigInt::ZERO {
            return Err(PrimalError::NegativeTolerance);
        }
        if slacks.len() != cases.len() {
            return Err(PrimalError::SlackParameterCountMismatch);
        }
        if weights.len() != cases.len() {
            return Err(PrimalError::PriorParameterCountMismatch);
        }
        let mut used = BigInt::ZERO;
        for (parameter, ((case, slack), weight)) in
            cases.iter().zip(slacks).zip(weights).enumerate()
        {
            if *weight < BigInt::ZERO {
                return Err(PrimalError::NegativePriorWeight { parameter });
            }
            used += self.checked_slack_total(parameter, case, slack)? * weight;
        }
        if used > epsilon * 2 {
            return Err(PrimalError::ExcessWeightedSlack);
        }
        Ok(())
    }

    fn checked_slack_total(
        &self,
        parameter: usize,
        case: &SimulationCase<'_>,
        slack: &[BigInt],
    ) -> Result<BigInt, PrimalError> {
        if slack.len() != self.outputs {
            return Err(PrimalError::SlackLengthMismatch { parameter });
        }
        let residuals = self.residuals(parameter, case)?;
        for (index, (difference, allowed)) in residuals.into_iter().zip(slack).enumerate() {
            if &difference > allowed || &(-difference) > allowed {
                return Err(PrimalError::SlackTooSmall { parameter, index });
            }
        }
        Ok(slack.iter().sum())
    }

    /// Check the same variation tolerance, in output numerator units, for all supplied cases.
    /// Gap numerators include both the kernel denominator and the loss scale.
    pub fn risk_transfer(
        &self,
        cases: &[RiskCase<'_>],
        loss_scale: &BigInt,
        epsilon: &BigInt,
    ) -> Result<Vec<LossBound>, SimulationError> {
        if *loss_scale <= BigInt::ZERO {
            return Err(SimulationError::NonpositiveLossScale);
        }
        if *epsilon < BigInt::ZERO {
            return Err(SimulationError::NegativeTolerance);
        }
        cases
            .iter()
            .enumerate()
            .map(|(parameter, case)| {
                let source = self.simulate(case.source)?;
                let target = case
                    .target
                    .iter()
                    .enumerate()
                    .map(|(index, mass)| {
                        if *mass < BigInt::ZERO {
                            return Err(SimulationError::NegativeTargetMass { parameter, index });
                        }
                        Ok(mass * &self.denominator)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let bound = bounded_loss(&source, &target, case.loss, loss_scale)
                    .map_err(|error| SimulationError::InvalidLoss { parameter, error })?;
                if &bound.variation > epsilon {
                    return Err(SimulationError::ExcessVariation { parameter });
                }
                Ok(bound)
            })
            .collect()
    }

    /// Certify that the supplied kernel attains the minimum uniform variation.
    ///
    /// The claimed error is in simulated numerator units. Matching a weighted
    /// event lower bound certifies an optimum of `epsilon / denominator` in
    /// the supplied mass units, over all stochastic kernels on these alphabets.
    pub fn verify_deficiency(
        &self,
        witness: &[WeightedEvent<'_>],
        epsilon: &BigInt,
    ) -> Result<(), DeficiencyError> {
        let losses = witness
            .iter()
            .enumerate()
            .map(|(parameter, case)| {
                if *case.weight < BigInt::ZERO {
                    return Err(DeficiencyError::NegativeWeight { parameter });
                }
                if case.event.len() != self.outputs {
                    return Err(DeficiencyError::EventLengthMismatch { parameter });
                }
                Ok(case
                    .event
                    .iter()
                    .map(|flag| BigInt::from(*flag as u8))
                    .collect::<Vec<_>>())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let weight_sum: BigInt = witness.iter().map(|case| case.weight).sum();
        if weight_sum == BigInt::ZERO {
            return Err(DeficiencyError::ZeroWeight);
        }
        let risks = witness
            .iter()
            .zip(&losses)
            .map(|(case, loss)| RiskCase {
                source: case.source,
                target: case.target,
                loss,
            })
            .collect::<Vec<_>>();
        self.risk_transfer(&risks, &1.into(), epsilon)
            .map_err(DeficiencyError::InvalidSimulation)?;

        let target_score: BigInt = witness
            .iter()
            .map(|case| {
                case.target
                    .iter()
                    .zip(case.event)
                    .filter_map(|(mass, flag)| flag.then_some(mass))
                    .sum::<BigInt>()
                    * case.weight
            })
            .sum();
        let cap_sum: BigInt = (0..self.rows.len())
            .map(|i| {
                (0..self.outputs)
                    .map(|j| {
                        witness
                            .iter()
                            .filter(|case| case.event[j])
                            .map(|case| case.weight * &case.source[i])
                            .sum::<BigInt>()
                    })
                    .max()
                    .unwrap_or(BigInt::ZERO)
            })
            .sum();
        if (target_score - cap_sum) * &self.denominator != weight_sum * epsilon {
            return Err(DeficiencyError::BoundsDoNotMatch);
        }
        Ok(())
    }
}
