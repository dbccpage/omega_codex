use super::decision::{optimal_rule, DecisionWitness};
use super::simplex::{check_tableau_size, scaled, solve_standard};
use super::support_erasure::allocate_overlap;
use super::{
    prior_total, verify_standard, Certificate, CertificateError, DeficiencyLp, Equality,
    ProblemError, SolveError, SolveLimits,
};
use crate::bounded_loss::{SimulationError, StochasticKernel};
use crate::{decoder, BigInt};
use num_integer::Integer;
use num_rational::BigRational;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompressionError {
    ExpectedTwoParameters,
    RecoveryOutputLengthMismatch,
    InvalidRecoveryWitness,
    EmptyAlphabet,
    InvalidReport {
        observation: usize,
    },
    EmptyReport {
        report: usize,
    },
    TaskLengthMismatch,
    TaskCollision,
    Garbling {
        parameter: usize,
        error: SimulationError,
    },
    InvalidExperiment(ProblemError),
    CompressionMismatch,
    ConditionalMismatch {
        report: usize,
        reference: usize,
        parameter: usize,
        observation: usize,
    },
}

/// A surjective deterministic map from fine observations to report labels.
pub struct ReportCompression {
    report: Vec<usize>,
    kernel: StochasticKernel,
    fiber_sizes: Vec<usize>,
}

/// Exact recovery result for the experiment consisting of every fine point mass.
pub struct PointRecovery {
    pub kernel: StochasticKernel,
    /// Worst-case error in kernel numerator units.
    pub error_numerator: BigInt,
    /// Report label attaining the worst-case error and certifying the lower bound.
    pub largest_fiber: usize,
}

/// Exact minimum error under the supplied prior on fine point masses.
pub struct PriorPointRecovery {
    /// The selected fine observation for each report, in report order.
    pub chosen_points: Vec<usize>,
    pub kernel: StochasticKernel,
    /// The error probability is error_weight / prior_weight.
    pub error_weight: BigInt,
    pub prior_weight: BigInt,
}

/// A lower bound on uniform reverse deficiency, witnessed by two normalized rows.
pub struct RecoveryLowerBound {
    pub fine_positive_mass: BigInt,
    pub reported_positive_mass: BigInt,
    pub bound: BigRational,
}

/// A maximizing report breakpoint among all distinct parameter pairs.
pub struct StrongestPairRecoveryBound {
    pub first: usize,
    pub second: usize,
    pub report: usize,
    pub witness: RecoveryLowerBound,
}

/// Optimal correct-classification masses in common prior-times-row units.
#[derive(Debug, Eq, PartialEq)]
pub struct ClassificationRecoveryBound {
    pub fine_correct_mass: BigInt,
    pub report_correct_mass: BigInt,
    pub bound: BigRational,
}

/// A feasible recovery and its exact worst-case error on the supplied family.
pub struct RecoveryUpperBound {
    pub kernel: StochasticKernel,
    pub bound: BigRational,
    /// The first parameter attaining the reported error.
    pub worst_parameter: usize,
}

/// A minimizing kernel among those supported on their own report fibers.
pub struct PriorFiberRecovery {
    pub kernel: StochasticKernel,
    /// Exact prior-weighted error within the fiber restriction.
    pub error: BigRational,
}

/// Minimax recovery and a matching prior within the fiber restriction.
pub struct MinimaxFiberRecovery {
    pub recovery: RecoveryUpperBound,
    /// Unnormalized least-favorable prior in parameter order.
    pub weights: Vec<BigInt>,
}

/// A certified interval for unrestricted deficiency from a fiber-restricted solve.
pub struct CrossFiberRecoveryBound {
    pub restricted: MinimaxFiberRecovery,
    pub lower_bound: BigRational,
}

/// Exact unrestricted recovery certified by pricing every omitted column.
pub struct PricedRecovery {
    pub recovery: RecoveryUpperBound,
    pub witness: DecisionWitness,
    /// Number of verified restricted LP solutions used.
    pub master_solves: usize,
    /// Number of recovery columns in the final LP.
    pub recovery_columns: usize,
    /// Total pivots across all solves.
    pub pivots: usize,
}

struct FiberLpSolution {
    restricted: MinimaxFiberRecovery,
    master: RecoveryMaster,
    coarse: Vec<Vec<BigInt>>,
    mass: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
}

struct RecoveryMaster {
    equalities: Vec<Equality>,
    columns: usize,
    error_column: usize,
    budget_start: usize,
    recovery: Vec<(usize, usize, usize)>,
    cap_rows: Vec<Vec<(usize, usize)>>,
}

struct RecoveryMasterOptimum {
    primal: Vec<BigInt>,
    denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
    pivots: usize,
}

impl RecoveryMaster {
    fn decision_payoffs(
        &self,
        parameters: usize,
        optimum: &RecoveryMasterOptimum,
    ) -> (Vec<BigInt>, Vec<Vec<BigInt>>) {
        let mut weights = optimum.dual[self.budget_start..].to_vec();
        let mut payoffs = vec![vec![BigInt::ZERO; self.cap_rows.len()]; parameters];
        for (x, rows) in self.cap_rows.iter().enumerate() {
            for &(t, cap) in rows {
                // The overlap column gives w <= a + b. Clipping a to w
                // yields a bounded payoff and leaves w - payoff <= b.
                payoffs[t][x] = (-&optimum.dual[cap]).min(weights[t].clone());
            }
        }
        let padding = &optimum.dual_denominator - weights.iter().sum::<BigInt>();
        weights[0] += padding;
        (weights, payoffs)
    }

    fn solve(&self, limits: SolveLimits) -> Result<RecoveryMasterOptimum, SolveError> {
        let solution = solve_standard(&self.equalities, self.columns, self.error_column, limits)?;
        let (primal, denominator) = scaled(&solution.primal);
        let (dual, dual_denominator) = scaled(&solution.dual);
        verify_standard(
            &self.equalities,
            self.columns,
            self.error_column,
            &Certificate {
                primal: &primal,
                primal_denominator: &denominator,
                dual: &dual,
                dual_denominator: &dual_denominator,
            },
        )
        .map_err(SolveError::Certificate)?;
        Ok(RecoveryMasterOptimum {
            primal,
            denominator,
            dual,
            dual_denominator,
            pivots: solution.pivots,
        })
    }

    // The verified master dual already covers all present columns.
    // One most violated column per report suffices to make finite progress.
    fn price(
        &self,
        coarse: &[Vec<BigInt>],
        dual: &[BigInt],
        labels: usize,
    ) -> Vec<Option<(usize, BigInt)>> {
        let mut violations = vec![None::<(usize, BigInt)>; labels];
        for (point, rows) in self.cap_rows.iter().enumerate() {
            for (label, best) in violations.iter_mut().enumerate() {
                let score = &dual[label]
                    - rows
                        .iter()
                        .map(|&(t, cap)| &coarse[t][label] * &dual[cap])
                        .sum::<BigInt>();
                if score > BigInt::ZERO
                    && best.as_ref().is_none_or(|(_, previous)| score > *previous)
                {
                    *best = Some((point, score));
                }
            }
        }
        violations
    }

    fn add_columns(
        &mut self,
        coarse: &[Vec<BigInt>],
        violations: Vec<Option<(usize, BigInt)>>,
        limits: SolveLimits,
    ) -> Result<(), SolveError> {
        let count = violations.iter().flatten().count();
        let expanded = self
            .columns
            .checked_add(count)
            .ok_or(SolveError::TableauSizeLimit)?;
        check_tableau_size(expanded, self.equalities.len(), limits)?;
        for (label, violation) in violations.into_iter().enumerate() {
            if let Some((point, _)) = violation {
                let column = self.columns;
                self.columns += 1;
                self.recovery.push((label, point, column));
                self.equalities[label].entries.push((column, 1.into()));
                for &(t, cap) in &self.cap_rows[point] {
                    if coarse[t][label] != BigInt::ZERO {
                        self.equalities[cap]
                            .entries
                            .push((column, -&coarse[t][label]));
                    }
                }
            }
        }
        Ok(())
    }

    fn replay(
        &self,
        optimum: &RecoveryMasterOptimum,
        coarse: &[Vec<BigInt>],
        fine: &[Vec<BigInt>],
        mass: &BigInt,
    ) -> Result<RecoveryUpperBound, FiberRecoveryError> {
        let width = fine[0].len();
        let mut rows = vec![vec![BigInt::ZERO; width]; coarse[0].len()];
        for &(label, point, column) in &self.recovery {
            rows[label][point] = optimum.primal[column].clone();
        }
        let kernel = StochasticKernel::new(rows, width, optimum.denominator.clone())
            .map_err(|error| SolveError::Certificate(CertificateError::InvalidKernel(error)))?;
        let (worst_parameter, worst_error) = recovery_worst_error(&kernel, coarse, fine)
            .map_err(FiberRecoveryError::InvalidExperiment)?;
        if worst_error != optimum.primal[self.error_column] {
            return Err(SolveError::TableauInvariant.into());
        }
        let bound = BigRational::new(worst_error, kernel.denominator() * mass);
        Ok(RecoveryUpperBound {
            kernel,
            bound,
            worst_parameter,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiberRecoveryError {
    InvalidExperiment(CompressionError),
    Solve(SolveError),
    Witness(RecoveryWitnessError),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RecoveryWitnessError {
    InvalidExperiment(CompressionError),
    InvalidKernelShape,
    InvalidPayoff,
    GapMismatch,
}

/// A least-favorable prior and the row errors of a matching recovery kernel.
pub struct RecoveryPriorCertificate {
    pub witness: DecisionWitness,
    /// Exact error for every parameter, in the original parameter order.
    pub row_errors: Vec<BigRational>,
    /// The shared uniform and prior-weighted deficiency.
    pub deficiency: BigRational,
}

/// Bounds for a new experiment with the same parameters and reporting map.
pub struct RecoveryPerturbationBounds {
    /// Report-law and fine-law total variations, in parameter order.
    pub row_changes: Vec<(BigRational, BigRational)>,
    /// Old exact deficiency minus the prior-weighted changes, clipped at zero.
    pub transported_lower: BigRational,
    /// Lower bound using signed payoff changes and the original fine rule.
    pub directional_lower: BigRational,
    /// Old exact deficiency plus the largest combined row change, capped at one.
    pub transported_upper: BigRational,
    /// Decision gap recomputed on the new experiment with the old prior and payoffs.
    pub lower: BigRational,
    /// Worst-row error of the old recovery kernel on the new experiment.
    pub upper: BigRational,
}

/// The optimal recovery kernels described by one verified decision problem.
pub struct RecoveryOptimality<'a> {
    fine: &'a [Vec<BigInt>],
    coarse: Vec<Vec<BigInt>>,
    mass: BigInt,
    bound: BigRational,
    weights: Vec<BigInt>,
    selected_payoffs: Vec<Vec<BigInt>>,
    allowed_outputs: Vec<Vec<bool>>,
}

/// Closed interval of right-endpoint weights in an optimal kernel mixture.
#[derive(Debug, PartialEq, Eq)]
pub struct RecoverySegment {
    pub first: BigRational,
    pub last: BigRational,
}

impl RecoveryOptimality<'_> {
    /// Whether the action induced by a fine output maximizes the score at this report.
    pub fn allows_output(&self, report: usize, output: usize) -> Option<bool> {
        self.allowed_outputs.get(report)?.get(output).copied()
    }

    /// Test membership in the optimal set using the saved support and residual constraints.
    pub fn contains(&self, kernel: &StochasticKernel) -> Result<bool, RecoveryWitnessError> {
        self.check_kernel_shape(kernel)?;
        if kernel
            .numerator_rows()
            .iter()
            .zip(&self.allowed_outputs)
            .any(|(row, allowed)| {
                row.iter()
                    .zip(allowed)
                    .any(|(mass, allowed)| *mass > BigInt::ZERO && !allowed)
            })
        {
            return Ok(false);
        }

        let scale = kernel.denominator();
        let scaled_bound = self.bound.numer() * &self.mass * scale;
        for (t, (reported, target)) in self.coarse.iter().zip(self.fine).enumerate() {
            let recovered = kernel
                .simulate(reported)
                .map_err(|_| RecoveryWitnessError::InvalidKernelShape)?;
            let weight = &self.weights[t];
            let mut positive = BigInt::ZERO;
            for ((actual, expected), payoff) in recovered
                .into_iter()
                .zip(target)
                .zip(&self.selected_payoffs[t])
            {
                let residual = expected * scale - actual;
                if residual > BigInt::ZERO {
                    if payoff != weight {
                        return Ok(false);
                    }
                    positive += residual;
                } else if residual < BigInt::ZERO && *payoff != BigInt::ZERO {
                    return Ok(false);
                }
            }
            let scaled_error = positive * self.bound.denom();
            if scaled_error > scaled_bound
                || (*weight > BigInt::ZERO && scaled_error != scaled_bound)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// All s in [0, 1] for which (1 - s) left + s right is minimax.
    /// Returns None when the segment misses the optimal set.
    pub fn optimal_segment(
        &self,
        left: &StochasticKernel,
        right: &StochasticKernel,
    ) -> Result<Option<RecoverySegment>, RecoveryWitnessError> {
        self.check_kernel_shape(left)?;
        self.check_kernel_shape(right)?;
        let mut interval = RecoverySegment {
            first: BigRational::ZERO,
            last: BigRational::from_integer(1.into()),
        };
        let tolerance = &self.bound * &self.mass;
        for (reported, target) in self.coarse.iter().zip(self.fine) {
            let endpoints = |kernel: &StochasticKernel| {
                kernel
                    .simulate(reported)
                    .map(|recovered| {
                        recovered
                            .into_iter()
                            .zip(target)
                            .map(|(actual, expected)| {
                                BigRational::new(
                                    expected * kernel.denominator() - actual,
                                    kernel.denominator().clone(),
                                )
                            })
                            .collect::<Vec<_>>()
                    })
                    .map_err(|_| RecoveryWitnessError::InvalidKernelShape)
            };
            let Some(row) = recovery_row_segment(&endpoints(left)?, &endpoints(right)?, &tolerance)
            else {
                return Ok(None);
            };
            interval.first = interval.first.max(row.first);
            interval.last = interval.last.min(row.last);
            if interval.first > interval.last {
                return Ok(None);
            }
        }
        Ok(Some(interval))
    }

    fn check_kernel_shape(&self, kernel: &StochasticKernel) -> Result<(), RecoveryWitnessError> {
        let rows = kernel.numerator_rows();
        let outputs = self.fine[0].len();
        if rows.len() != self.allowed_outputs.len() || rows.iter().any(|row| row.len() != outputs) {
            return Err(RecoveryWitnessError::InvalidKernelShape);
        }
        Ok(())
    }
}

fn recovery_row_segment(
    left: &[BigRational],
    right: &[BigRational],
    tolerance: &BigRational,
) -> Option<RecoverySegment> {
    let mut value = BigRational::ZERO;
    let mut slope = BigRational::ZERO;
    let mut breaks = Vec::new();
    for (start, end) in left.iter().zip(right) {
        let change = end - start;
        if *start > BigRational::ZERO {
            value += start;
            slope += &change;
        } else if *start == BigRational::ZERO && change > BigRational::ZERO {
            slope += &change;
        }
        if (*start < BigRational::ZERO && *end > BigRational::ZERO)
            || (*start > BigRational::ZERO && *end < BigRational::ZERO)
        {
            let crossing = -start / &change;
            breaks.push((
                crossing,
                if change < BigRational::ZERO {
                    -change
                } else {
                    change
                },
            ));
        }
    }
    breaks.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
    breaks.push((BigRational::from_integer(1.into()), BigRational::ZERO));
    let mut point = BigRational::ZERO;
    let mut interval: Option<RecoverySegment> = None;
    for (next, slope_increase) in breaks {
        let next_value = &value + &slope * (&next - &point);
        if &value <= tolerance || &next_value <= tolerance {
            let first = if &value <= tolerance {
                point.clone()
            } else {
                &point + (tolerance - &value) / &slope
            };
            let last = if &next_value <= tolerance {
                next.clone()
            } else {
                &point + (tolerance - &value) / &slope
            };
            match &mut interval {
                Some(interval) => interval.last = last,
                None => interval = Some(RecoverySegment { first, last }),
            }
        }
        value = next_value;
        point = next;
        slope += slope_increase;
    }
    interval
}

impl From<SolveError> for FiberRecoveryError {
    fn from(error: SolveError) -> Self {
        Self::Solve(error)
    }
}

impl ReportCompression {
    /// Minimize worst-row error over kernels confined to their report fibers.
    /// The returned prior reproduces the optimum under the same restriction.
    pub fn minimax_fiber_recovery(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<MinimaxFiberRecovery, FiberRecoveryError> {
        Ok(self.solve_fiber_recovery(fine, limits)?.restricted)
    }

    /// Repair the restricted dual to certify a lower bound on unrestricted
    /// worst-row error. The restricted recovery supplies the upper bound.
    /// Equality certifies that a fiber-preserving kernel is globally optimal.
    pub fn cross_fiber_recovery_bound(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<CrossFiberRecoveryBound, FiberRecoveryError> {
        let solution = self.solve_fiber_recovery(fine, limits)?;
        let correction: BigInt = solution
            .master
            .price(&solution.coarse, &solution.dual, self.fiber_sizes.len())
            .into_iter()
            .flatten()
            .map(|(_, score)| score)
            .sum();
        let penalty = BigRational::new(correction, solution.dual_denominator * solution.mass);
        let lower_bound = (&solution.restricted.recovery.bound - penalty).max(BigRational::ZERO);
        Ok(CrossFiberRecoveryBound {
            restricted: solution.restricted,
            lower_bound,
        })
    }

    /// Solve unrestricted recovery by adding violated cross-fiber columns.
    /// The pivot limit covers every master solve combined.
    pub fn priced_recovery(
        &self,
        fine: &[Vec<BigInt>],
        mut limits: SolveLimits,
    ) -> Result<PricedRecovery, FiberRecoveryError> {
        let (coarse, mass) = self
            .recovery_rows(fine)
            .map_err(FiberRecoveryError::InvalidExperiment)?;
        let mut master = self.recovery_master(fine, &coarse, &mass, limits)?;
        let mut master_solves = 0;
        let initial_pivots = limits.pivots;
        loop {
            let optimum = master.solve(limits)?;
            master_solves += 1;
            limits.pivots -= optimum.pivots;
            let violations = master.price(&coarse, &optimum.dual, self.fiber_sizes.len());
            if violations.iter().all(Option::is_none) {
                let recovery = master.replay(&optimum, &coarse, fine, &mass)?;
                let (weights, payoffs) = master.decision_payoffs(fine.len(), &optimum);
                let witness = replay_recovery_witness(
                    &coarse,
                    fine,
                    &mass,
                    &recovery.kernel,
                    &weights,
                    &payoffs,
                )
                .map_err(FiberRecoveryError::Witness)?
                .witness;
                return Ok(PricedRecovery {
                    recovery,
                    witness,
                    master_solves,
                    recovery_columns: master.recovery.len(),
                    pivots: initial_pivots - limits.pivots,
                });
            }
            master.add_columns(&coarse, violations, limits)?;
        }
    }

    /// Verify a matching decision bound and recovery error on the supplied experiment.
    /// Recomputes both optimal Bayes scores without using an LP or its column history.
    pub fn verify_recovery_witness(
        &self,
        fine: &[Vec<BigInt>],
        kernel: &StochasticKernel,
        weights: &[BigInt],
        weighted_payoffs: &[Vec<BigInt>],
    ) -> Result<DecisionWitness, RecoveryWitnessError> {
        Ok(self
            .verify_recovery_prior(fine, kernel, weights, weighted_payoffs)?
            .witness)
    }

    /// Verify that the supplied prior is least favorable for unrestricted recovery.
    /// Each positively weighted row must attain the returned kernel's worst error.
    pub fn verify_recovery_prior(
        &self,
        fine: &[Vec<BigInt>],
        kernel: &StochasticKernel,
        weights: &[BigInt],
        weighted_payoffs: &[Vec<BigInt>],
    ) -> Result<RecoveryPriorCertificate, RecoveryWitnessError> {
        let (coarse, mass) = self
            .recovery_rows(fine)
            .map_err(RecoveryWitnessError::InvalidExperiment)?;
        replay_recovery_witness(&coarse, fine, &mass, kernel, weights, weighted_payoffs)
    }

    /// Replay the original optimum, then bound recovery on paired perturbed rows.
    /// Each experiment can use its own common positive mass scale.
    pub fn recovery_perturbation_bounds(
        &self,
        original: &[Vec<BigInt>],
        perturbed: &[Vec<BigInt>],
        kernel: &StochasticKernel,
        weights: &[BigInt],
        weighted_payoffs: &[Vec<BigInt>],
    ) -> Result<RecoveryPerturbationBounds, RecoveryWitnessError> {
        let (coarse, mass) = self
            .recovery_rows(original)
            .map_err(RecoveryWitnessError::InvalidExperiment)?;
        let (new_coarse, new_mass) = self
            .recovery_rows(perturbed)
            .map_err(RecoveryWitnessError::InvalidExperiment)?;
        if original.len() != perturbed.len() {
            return Err(RecoveryWitnessError::InvalidExperiment(
                CompressionError::InvalidExperiment(ProblemError::ParameterCountMismatch),
            ));
        }
        let prior =
            replay_recovery_witness(&coarse, original, &mass, kernel, weights, weighted_payoffs)?;
        let scale = &mass * &new_mass;
        let row_changes: Vec<_> = coarse
            .iter()
            .zip(&new_coarse)
            .zip(original.iter().zip(perturbed))
            .map(|((report, new_report), (fine, new_fine))| {
                let variation = |left: &[BigInt], right: &[BigInt]| {
                    BigRational::new(
                        scaled_positive_mass(left, right, &new_mass, &mass),
                        scale.clone(),
                    )
                };
                (variation(report, new_report), variation(fine, new_fine))
            })
            .collect();
        let combined = row_changes.iter().map(|(report, fine)| report + fine);
        let uniform_change = combined
            .clone()
            .max()
            .expect("validated nonempty experiment");
        let weighted_change = combined
            .zip(weights)
            .map(|(change, weight)| change * weight)
            .sum::<BigRational>()
            / &prior.witness.prior_denominator;
        let transported_lower = (&prior.deficiency - weighted_change).max(BigRational::ZERO);
        let transported_upper =
            (&prior.deficiency + uniform_change).min(BigRational::from_integer(1.into()));
        // Both signed changes use the product of the experiment mass scales.
        let report_change: Vec<Vec<_>> = coarse
            .iter()
            .zip(&new_coarse)
            .map(|(old, new)| {
                old.iter()
                    .zip(new)
                    .map(|(p, q)| q * &mass - p * &new_mass)
                    .collect()
            })
            .collect();
        let (_, report_increase) = optimal_rule(&report_change, weighted_payoffs);
        let fine_change: BigInt = original
            .iter()
            .zip(perturbed)
            .zip(weighted_payoffs)
            .map(|((old, new), payoffs)| {
                old.iter()
                    .zip(new)
                    .zip(&prior.witness.target_rule)
                    .map(|((p, q), &action)| (q * &mass - p * &new_mass) * &payoffs[action])
                    .sum::<BigInt>()
            })
            .sum();
        let directional_lower = (&prior.deficiency
            + BigRational::new(
                fine_change - report_increase,
                scale * &prior.witness.prior_denominator,
            ))
        .max(BigRational::ZERO);
        let (_, report_score) = optimal_rule(&new_coarse, weighted_payoffs);
        let (_, fine_score) = optimal_rule(perturbed, weighted_payoffs);
        let lower = BigRational::new(
            fine_score - report_score,
            &new_mass * &prior.witness.prior_denominator,
        );
        let (_, error) = recovery_worst_error(kernel, &new_coarse, perturbed)
            .map_err(|_| RecoveryWitnessError::InvalidKernelShape)?;
        let upper = BigRational::new(error, new_mass * kernel.denominator());
        Ok(RecoveryPerturbationBounds {
            row_changes,
            transported_lower,
            directional_lower,
            transported_upper,
            lower,
            upper,
        })
    }

    /// Verify a matching witness and compile constraints for checking other optimal kernels.
    pub fn recovery_optimality<'a>(
        &self,
        fine: &'a [Vec<BigInt>],
        kernel: &StochasticKernel,
        weights: &[BigInt],
        weighted_payoffs: &[Vec<BigInt>],
    ) -> Result<RecoveryOptimality<'a>, RecoveryWitnessError> {
        let (coarse, mass) = self
            .recovery_rows(fine)
            .map_err(RecoveryWitnessError::InvalidExperiment)?;
        let certified =
            replay_recovery_witness(&coarse, fine, &mass, kernel, weights, weighted_payoffs)?;
        let selected_payoffs: Vec<Vec<_>> = weighted_payoffs
            .iter()
            .map(|row| {
                certified
                    .witness
                    .target_rule
                    .iter()
                    .map(|&action| row[action].clone())
                    .collect()
            })
            .collect();
        let allowed_outputs = certified
            .witness
            .source_rule
            .iter()
            .enumerate()
            .map(|(report, &action)| {
                let best: BigInt = coarse
                    .iter()
                    .zip(weighted_payoffs)
                    .map(|(row, payoff)| &row[report] * &payoff[action])
                    .sum();
                (0..fine[0].len())
                    .map(|output| {
                        let score: BigInt = coarse
                            .iter()
                            .zip(&selected_payoffs)
                            .map(|(row, payoff)| &row[report] * &payoff[output])
                            .sum();
                        score == best
                    })
                    .collect()
            })
            .collect();
        Ok(RecoveryOptimality {
            fine,
            coarse,
            mass,
            bound: certified.deficiency,
            weights: certified.witness.weights,
            selected_payoffs,
            allowed_outputs,
        })
    }

    fn solve_fiber_recovery(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<FiberLpSolution, FiberRecoveryError> {
        let (coarse, mass) = self
            .recovery_rows(fine)
            .map_err(FiberRecoveryError::InvalidExperiment)?;
        let master = self.recovery_master(fine, &coarse, &mass, limits)?;
        let optimum = master.solve(limits)?;
        let recovery = master.replay(&optimum, &coarse, fine, &mass)?;
        let mut weights = optimum.dual[master.budget_start..].to_vec();
        let padding = &optimum.dual_denominator - weights.iter().sum::<BigInt>();
        if padding < BigInt::ZERO || weights.iter().any(|w| *w < BigInt::ZERO) {
            return Err(SolveError::TableauInvariant.into());
        }
        weights[0] += padding;
        let weighted = self
            .prior_fiber_recovery(fine, &weights)
            .map_err(FiberRecoveryError::InvalidExperiment)?;
        if weighted.error != recovery.bound {
            return Err(SolveError::TableauInvariant.into());
        }
        Ok(FiberLpSolution {
            restricted: MinimaxFiberRecovery { recovery, weights },
            master,
            coarse,
            mass,
            dual: optimum.dual,
            dual_denominator: optimum.dual_denominator,
        })
    }

    fn recovery_master(
        &self,
        fine: &[Vec<BigInt>],
        coarse: &[Vec<BigInt>],
        mass: &BigInt,
        limits: SolveLimits,
    ) -> Result<RecoveryMaster, SolveError> {
        let points = self.report.len();
        let labels = self.fiber_sizes.len();
        let active_count = fine
            .iter()
            .flatten()
            .filter(|p| **p != BigInt::ZERO)
            .count();
        let error_column = points;
        let columns = active_count
            .checked_mul(3)
            .and_then(|n| n.checked_add(points))
            .and_then(|n| n.checked_add(fine.len()))
            .and_then(|n| n.checked_add(1))
            .ok_or(SolveError::TableauSizeLimit)?;
        let row_count = active_count
            .checked_mul(2)
            .and_then(|n| n.checked_add(labels))
            .and_then(|n| n.checked_add(fine.len()))
            .ok_or(SolveError::TableauSizeLimit)?;
        check_tableau_size(columns, row_count, limits)?;

        let mut equalities: Vec<_> = (0..labels)
            .map(|_| Equality {
                entries: Vec::new(),
                rhs: 1.into(),
            })
            .collect();
        for (x, &label) in self.report.iter().enumerate() {
            equalities[label].entries.push((x, 1.into()));
        }
        let mut next = error_column + 1;
        let mut cap_rows = vec![Vec::new(); points];
        let mut budgets = Vec::with_capacity(fine.len());
        for (parameter, (target, reports)) in fine.iter().zip(coarse).enumerate() {
            let mut budget = vec![(error_column, 1.into())];
            for (x, p) in target
                .iter()
                .enumerate()
                .filter(|(_, p)| **p != BigInt::ZERO)
            {
                let overlap = next;
                cap_rows[x].push((parameter, equalities.len()));
                equalities.push(Equality {
                    entries: vec![
                        (overlap, 1.into()),
                        (x, -&reports[self.report[x]]),
                        (next + 1, 1.into()),
                    ],
                    rhs: BigInt::ZERO,
                });
                equalities.push(Equality {
                    entries: vec![(overlap, 1.into()), (next + 2, 1.into())],
                    rhs: p.clone(),
                });
                budget.push((overlap, 1.into()));
                next += 3;
            }
            budgets.push(budget);
        }
        let budget_start = equalities.len();
        for mut budget in budgets {
            budget.push((next, (-1).into()));
            equalities.push(Equality {
                entries: budget,
                rhs: mass.clone(),
            });
            next += 1;
        }
        let recovery = self
            .report
            .iter()
            .enumerate()
            .map(|(point, &label)| (label, point, point))
            .collect();
        Ok(RecoveryMaster {
            equalities,
            columns,
            error_column,
            budget_start,
            recovery,
            cap_rows,
        })
    }

    /// Solve fixed-prior recovery with each report confined to its fine fiber.
    pub fn prior_fiber_recovery(
        &self,
        fine: &[Vec<BigInt>],
        weights: &[BigInt],
    ) -> Result<PriorFiberRecovery, CompressionError> {
        let (coarse, mass) = self.recovery_rows(fine)?;
        let prior_mass =
            prior_total(weights, fine.len()).map_err(CompressionError::InvalidExperiment)?;
        let mut fibers = vec![Vec::new(); self.fiber_sizes.len()];
        for (point, label) in self.report.iter().copied().enumerate() {
            fibers[label].push(point);
        }
        let mut local_rows = Vec::with_capacity(fibers.len());
        let mut common_den = BigInt::from(1);
        let mut error = BigRational::ZERO;
        for (label, fiber) in fibers.iter().enumerate() {
            let active: Vec<_> = coarse
                .iter()
                .zip(weights)
                .enumerate()
                .filter(|(_, (row, weight))| row[label] != BigInt::ZERO && **weight != BigInt::ZERO)
                .map(|(t, (row, weight))| (t, &row[label], weight))
                .collect();
            if active.is_empty() {
                let mut row = vec![BigInt::ZERO; fiber.len()];
                row[0] = 1.into();
                local_rows.push((row, BigInt::from(1)));
                continue;
            }
            // Use a common numerator grid for the conditional rows on this fiber.
            let grid = active
                .iter()
                .fold(BigInt::from(1), |d, (_, mass, _)| d.lcm(mass));
            let entries: Vec<_> = active
                .iter()
                .map(|&(t, report_mass, weight)| (t, &grid / report_mass, report_mass * weight))
                .collect();
            let weighted_mass = entries.iter().map(|(_, _, w)| w).sum::<BigInt>();
            let (row, overlap) = allocate_overlap(fiber.len(), &grid, |i| {
                entries
                    .iter()
                    .map(|(t, scale, weight)| (&fine[*t][fiber[i]] * scale, weight.clone()))
                    .collect()
            });
            error += BigRational::new(&grid * weighted_mass - overlap, grid.clone());
            let factor = row.iter().fold(grid.clone(), |gcd, entry| gcd.gcd(entry));
            let denominator = &grid / &factor;
            common_den = common_den.lcm(&denominator);
            local_rows.push((
                row.into_iter().map(|entry| entry / &factor).collect(),
                denominator,
            ));
        }
        let rows = fibers
            .iter()
            .zip(local_rows)
            .map(|(fiber, (row, denominator))| {
                let scale = &common_den / denominator;
                let mut result = vec![BigInt::ZERO; self.report.len()];
                for (&i, entry) in fiber.iter().zip(row) {
                    result[i] = entry * &scale;
                }
                result
            })
            .collect();
        let kernel = StochasticKernel::new(rows, self.report.len(), common_den)
            .expect("each fiber allocation gives a stochastic row");
        Ok(PriorFiberRecovery {
            kernel,
            error: error / BigRational::from_integer(mass * prior_mass),
        })
    }

    /// Report labels are the dense indices 0 through reports - 1.
    pub fn new(report: Vec<usize>, reports: usize) -> Result<Self, CompressionError> {
        if report.is_empty() || reports == 0 {
            return Err(CompressionError::EmptyAlphabet);
        }
        let mut fiber_sizes = vec![0; reports];
        let mut rows = Vec::with_capacity(report.len());
        for (observation, label) in report.iter().copied().enumerate() {
            let size = fiber_sizes
                .get_mut(label)
                .ok_or(CompressionError::InvalidReport { observation })?;
            *size += 1;
            let mut row = vec![BigInt::ZERO; reports];
            row[label] = 1.into();
            rows.push(row);
        }
        if let Some(report) = fiber_sizes.iter().position(|size| *size == 0) {
            return Err(CompressionError::EmptyReport { report });
        }
        let kernel = StochasticKernel::new(rows, reports, 1.into())
            .expect("report rows contain exactly one unit entry");
        Ok(Self {
            report,
            kernel,
            fiber_sizes,
        })
    }

    /// Uniform within each fiber, which minimizes worst-case point recovery error.
    pub fn point_recovery(&self) -> PointRecovery {
        let largest_fiber = (0..self.fiber_sizes.len())
            .rev()
            .max_by_key(|label| self.fiber_sizes[*label])
            .expect("a validated report map has a nonempty codomain");
        let denominator = self
            .fiber_sizes
            .iter()
            .fold(BigInt::from(1), |scale, size| {
                scale.lcm(&BigInt::from(*size))
            });
        let shares = self
            .fiber_sizes
            .iter()
            .map(|size| &denominator / BigInt::from(*size))
            .collect::<Vec<_>>();
        let rows = shares
            .iter()
            .enumerate()
            .map(|(label, share)| {
                self.report
                    .iter()
                    .map(|observation_label| {
                        if *observation_label == label {
                            share.clone()
                        } else {
                            BigInt::ZERO
                        }
                    })
                    .collect()
            })
            .collect();
        let error_numerator = &denominator - &shares[largest_fiber];
        let kernel = StochasticKernel::new(rows, self.report.len(), denominator)
            .expect("all fiber sizes divide the common denominator");
        PointRecovery {
            kernel,
            error_numerator,
            largest_fiber,
        }
    }

    /// Return a maximum-prior point in each fiber, breaking ties by fine index.
    pub fn point_recovery_with_prior(
        &self,
        weights: &[BigInt],
    ) -> Result<PriorPointRecovery, ProblemError> {
        let prior_weight = prior_total(weights, self.report.len())?;
        let mut selected = vec![None::<usize>; self.fiber_sizes.len()];
        for (point, report) in self.report.iter().copied().enumerate() {
            let chosen = &mut selected[report];
            if chosen.is_none_or(|current| weights[point] > weights[current]) {
                *chosen = Some(point);
            }
        }
        let chosen_points = selected
            .into_iter()
            .map(|point| point.expect("all validated reports have a fiber"))
            .collect::<Vec<_>>();
        let captured: BigInt = chosen_points.iter().map(|point| &weights[*point]).sum();
        let rows = chosen_points
            .iter()
            .map(|point| {
                let mut row = vec![BigInt::ZERO; self.report.len()];
                row[*point] = 1.into();
                row
            })
            .collect();
        let kernel = StochasticKernel::new(rows, self.report.len(), 1.into())
            .expect("each selected point gives a deterministic row");
        Ok(PriorPointRecovery {
            chosen_points,
            kernel,
            error_weight: &prior_weight - captured,
            prior_weight,
        })
    }

    /// Recover the declared task by a report-indexed table if it is constant on each fiber.
    pub fn task_decoder<'a, A: PartialEq>(
        &self,
        answers: &'a [A],
    ) -> Result<HashMap<usize, &'a A>, CompressionError> {
        if answers.len() != self.report.len() {
            return Err(CompressionError::TaskLengthMismatch);
        }
        decoder(self.report.iter().copied().zip(answers)).ok_or(CompressionError::TaskCollision)
    }

    /// Pool the probability masses in each experiment row by the report map.
    pub fn garble(&self, fine: &[Vec<BigInt>]) -> Result<Vec<Vec<BigInt>>, CompressionError> {
        fine.iter()
            .enumerate()
            .map(|(parameter, row)| {
                self.kernel
                    .simulate(row)
                    .map_err(|error| CompressionError::Garbling { parameter, error })
            })
            .collect()
    }

    /// Recover the supplied family exactly when its within-report conditional laws agree.
    ///
    /// A report of zero mass under every parameter gets a point mass in its fiber.
    pub fn exact_recovery(
        &self,
        fine: &[Vec<BigInt>],
    ) -> Result<StochasticKernel, CompressionError> {
        let (coarse, _) = self.recovery_rows(fine)?;
        self.conditional_recovery(fine, &coarse, true)
    }

    /// Use the first positive-mass conditional at each report and replay its error.
    pub fn recovery_upper_bound(
        &self,
        fine: &[Vec<BigInt>],
    ) -> Result<RecoveryUpperBound, CompressionError> {
        let (coarse, mass) = self.recovery_rows(fine)?;
        let kernel = self.conditional_recovery(fine, &coarse, false)?;
        let (worst_parameter, worst_error) = recovery_worst_error(&kernel, &coarse, fine)?;
        let bound = BigRational::new(worst_error, kernel.denominator() * mass);
        Ok(RecoveryUpperBound {
            kernel,
            bound,
            worst_parameter,
        })
    }

    fn conditional_recovery(
        &self,
        fine: &[Vec<BigInt>],
        coarse: &[Vec<BigInt>],
        require_proportionality: bool,
    ) -> Result<StochasticKernel, CompressionError> {
        let mut fibers = vec![Vec::new(); self.fiber_sizes.len()];
        for (point, label) in self.report.iter().copied().enumerate() {
            fibers[label].push(point);
        }
        let mut rows = Vec::with_capacity(fibers.len());
        let mut scale = BigInt::from(1);
        for (label, fiber) in fibers.iter().enumerate() {
            let mut row = vec![BigInt::ZERO; self.report.len()];
            let Some(reference) = coarse.iter().position(|p| p[label] != BigInt::ZERO) else {
                row[fiber[0]] = 1.into();
                rows.push((row, BigInt::from(1)));
                continue;
            };
            let baseline_mass = &coarse[reference][label];
            let mut common_factor = baseline_mass.clone();
            for &point in fiber {
                let baseline_cell = &fine[reference][point];
                if require_proportionality {
                    for (parameter, p) in fine.iter().enumerate() {
                        if &p[point] * baseline_mass != baseline_cell * &coarse[parameter][label] {
                            return Err(CompressionError::ConditionalMismatch {
                                report: label,
                                reference,
                                parameter,
                                observation: point,
                            });
                        }
                    }
                }
                common_factor = common_factor.gcd(baseline_cell);
            }
            let denominator = baseline_mass / &common_factor;
            for &point in fiber {
                row[point] = &fine[reference][point] / &common_factor;
            }
            scale = scale.lcm(&denominator);
            rows.push((row, denominator));
        }
        let numerators = rows
            .into_iter()
            .map(|(mut row, denominator)| {
                let multiplier = &scale / denominator;
                for entry in &mut row {
                    *entry *= &multiplier;
                }
                row
            })
            .collect();
        Ok(StochasticKernel::new(numerators, self.report.len(), scale)
            .expect("conditional rows are normalized at a common multiple of their denominators"))
    }

    /// Use any two parameter rows and a report to bound the error of every
    /// recovery kernel, even kernels that send mass across report fibers.
    pub fn recovery_lower_bound(
        &self,
        fine: &[Vec<BigInt>],
        first: usize,
        second: usize,
        report: usize,
    ) -> Result<RecoveryLowerBound, CompressionError> {
        let (coarse, mass) = self.recovery_rows(fine)?;
        let [Some(p), Some(q)] = [fine.get(first), fine.get(second)] else {
            return Err(CompressionError::InvalidRecoveryWitness);
        };
        let [Some(b), Some(a)] = [coarse[first].get(report), coarse[second].get(report)] else {
            return Err(CompressionError::InvalidRecoveryWitness);
        };
        Ok(pair_recovery_bound(
            p,
            q,
            &coarse[first],
            &coarse[second],
            a,
            b,
            &mass,
        ))
    }

    /// Maximize the two-parameter cancellation bound over all nonnegative weights.
    /// Report-coordinate sign changes suffice. A family with no positive bound
    /// returns None.
    pub fn strongest_pair_recovery_bound(
        &self,
        fine: &[Vec<BigInt>],
    ) -> Result<Option<StrongestPairRecoveryBound>, CompressionError> {
        let (coarse, mass) = self.recovery_rows(fine)?;
        let mut best: Option<StrongestPairRecoveryBound> = None;
        for (first, (p, reported_p)) in fine.iter().zip(&coarse).enumerate() {
            for (second, (q, reported_q)) in fine.iter().zip(&coarse).enumerate().skip(first + 1) {
                for (report, (b, a)) in reported_p.iter().zip(reported_q).enumerate() {
                    if *a == BigInt::ZERO || *b == BigInt::ZERO {
                        continue;
                    }
                    let witness = pair_recovery_bound(p, q, reported_p, reported_q, a, b, &mass);
                    if witness.bound > BigRational::ZERO
                        && best
                            .as_ref()
                            .is_none_or(|current| witness.bound > current.witness.bound)
                    {
                        best = Some(StrongestPairRecoveryBound {
                            first,
                            second,
                            report,
                            witness,
                        });
                    }
                }
            }
        }
        Ok(best)
    }

    /// Exact directional deficiency for a deterministic report with two parameter rows.
    ///
    /// A positive value includes an attaining two-action testing witness.
    /// None represents an exact value of zero.
    pub fn binary_recovery_deficiency(
        &self,
        fine: &[Vec<BigInt>],
    ) -> Result<Option<StrongestPairRecoveryBound>, CompressionError> {
        if fine.len() != 2 {
            return Err(CompressionError::ExpectedTwoParameters);
        }
        self.strongest_pair_recovery_bound(fine)
    }

    /// Lower-bound directional deficiency by the loss in correct classification
    /// under the supplied prior. Prior weights are normalized by their sum.
    pub fn classification_recovery_bound(
        &self,
        fine: &[Vec<BigInt>],
        weights: &[BigInt],
    ) -> Result<ClassificationRecoveryBound, CompressionError> {
        let (reports, row_mass) = self.recovery_rows(fine)?;
        let total_weight =
            prior_total(weights, fine.len()).map_err(CompressionError::InvalidExperiment)?;
        let fine_correct_mass = classification_mass(fine, weights);
        let report_correct_mass = classification_mass(&reports, weights);
        let bound = BigRational::new(
            &fine_correct_mass - &report_correct_mass,
            row_mass * total_weight,
        );
        Ok(ClassificationRecoveryBound {
            fine_correct_mass,
            report_correct_mass,
            bound,
        })
    }

    /// Solve complete erasure of equal-size uniform supports when the supplied
    /// prior gives every fine coordinate the same inclusion weight.
    ///
    /// Returns None when the validated experiment and prior fail these conditions.
    /// The returned bound is exact for both uniform and prior-weighted deficiency.
    pub fn balanced_erasure_recovery(
        &self,
        fine: &[Vec<BigInt>],
        weights: &[BigInt],
    ) -> Result<Option<RecoveryUpperBound>, CompressionError> {
        self.recovery_rows(fine)?;
        prior_total(weights, fine.len()).map_err(CompressionError::InvalidExperiment)?;
        if self.fiber_sizes.len() != 1 {
            return Ok(None);
        }
        let width = self.report.len();
        let Some(support_size) = uniform_support_size(fine) else {
            return Ok(None);
        };
        let inclusion_weights = support_inclusion_weights(fine, weights);
        if inclusion_weights
            .iter()
            .skip(1)
            .any(|w| *w != inclusion_weights[0])
        {
            return Ok(None);
        }
        // The common positive cell mass and equal row totals imply equal support sizes.
        let uniform = self.point_recovery();
        Ok(Some(RecoveryUpperBound {
            kernel: uniform.kernel,
            bound: BigRational::new((width - support_size).into(), width.into()),
            worst_parameter: 0,
        }))
    }

    pub(super) fn recovery_rows(
        &self,
        fine: &[Vec<BigInt>],
    ) -> Result<(Vec<Vec<BigInt>>, BigInt), CompressionError> {
        let Some(first) = fine.first() else {
            return Err(CompressionError::InvalidExperiment(
                ProblemError::EmptyExperiment,
            ));
        };
        let coarse = self.garble(fine)?;
        let mass: BigInt = first.iter().sum();
        for (parameter, row) in coarse.iter().enumerate() {
            if mass == BigInt::ZERO || row.iter().sum::<BigInt>() != mass {
                return Err(CompressionError::InvalidExperiment(
                    ProblemError::InconsistentMass { parameter },
                ));
            }
        }
        Ok((coarse, mass))
    }

    /// Recover fine observations from a supplied compressed experiment.
    pub fn recovery_problem<'a>(
        &self,
        compressed: &'a [Vec<BigInt>],
        fine: &'a [Vec<BigInt>],
    ) -> Result<DeficiencyLp<'a>, CompressionError> {
        let expected = self.garble(fine)?;
        if compressed != expected {
            return Err(CompressionError::CompressionMismatch);
        }
        DeficiencyLp::new(compressed, fine).map_err(CompressionError::InvalidExperiment)
    }
}

// Validated rows have the same positive total, so a common positive cell
// mass gives the same support cardinality everywhere.
pub(super) fn uniform_support_size(fine: &[Vec<BigInt>]) -> Option<usize> {
    let positive_mass = fine[0].iter().find(|mass| **mass > BigInt::ZERO)?;
    fine.iter()
        .flatten()
        .all(|mass| *mass == BigInt::ZERO || mass == positive_mass)
        .then(|| fine[0].iter().filter(|mass| **mass != BigInt::ZERO).count())
}

fn replay_recovery_witness(
    coarse: &[Vec<BigInt>],
    fine: &[Vec<BigInt>],
    mass: &BigInt,
    kernel: &StochasticKernel,
    weights: &[BigInt],
    weighted_payoffs: &[Vec<BigInt>],
) -> Result<RecoveryPriorCertificate, RecoveryWitnessError> {
    let prior_denominator =
        prior_total(weights, fine.len()).map_err(|_| RecoveryWitnessError::InvalidPayoff)?;
    let actions = weighted_payoffs.first().map_or(0, Vec::len);
    if actions == 0
        || weighted_payoffs.len() != fine.len()
        || weighted_payoffs.iter().zip(weights).any(|(row, weight)| {
            row.len() != actions
                || row
                    .iter()
                    .any(|value| *value < BigInt::ZERO || value > weight)
        })
    {
        return Err(RecoveryWitnessError::InvalidPayoff);
    }
    let errors = coarse
        .iter()
        .zip(fine)
        .enumerate()
        .map(|(t, (reported, target))| recovery_row_error(kernel, t, reported, target))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| RecoveryWitnessError::InvalidKernelShape)?;
    let worst = errors.iter().max().expect("validated nonempty experiment");
    let (source_rule, source_score) = optimal_rule(coarse, weighted_payoffs);
    let (target_rule, target_score) = optimal_rule(fine, weighted_payoffs);
    let gap = (&target_score - &source_score) * kernel.denominator();
    let weighted_error: BigInt = errors
        .iter()
        .zip(weights)
        .map(|(error, weight)| error * weight)
        .sum();
    if gap != worst * &prior_denominator || gap != weighted_error {
        return Err(RecoveryWitnessError::GapMismatch);
    }
    let denominator = mass * kernel.denominator();
    let deficiency = BigRational::new(worst.clone(), denominator.clone());
    let row_errors = errors
        .into_iter()
        .map(|error| BigRational::new(error, denominator.clone()))
        .collect();
    let witness = DecisionWitness {
        weights: weights.to_vec(),
        weighted_payoffs: weighted_payoffs.to_vec(),
        score_denominator: mass * &prior_denominator,
        prior_denominator,
        source_rule,
        target_rule,
        source_score,
        target_score,
    };
    Ok(RecoveryPriorCertificate {
        witness,
        row_errors,
        deficiency,
    })
}

fn recovery_row_error(
    kernel: &StochasticKernel,
    parameter: usize,
    reported: &[BigInt],
    target: &[BigInt],
) -> Result<BigInt, CompressionError> {
    let recovered = kernel
        .simulate(reported)
        .map_err(|error| CompressionError::Garbling { parameter, error })?;
    if recovered.len() != target.len() {
        return Err(CompressionError::RecoveryOutputLengthMismatch);
    }
    Ok(scaled_positive_mass(
        &recovered,
        target,
        &1.into(),
        kernel.denominator(),
    ))
}

fn recovery_worst_error(
    kernel: &StochasticKernel,
    coarse: &[Vec<BigInt>],
    fine: &[Vec<BigInt>],
) -> Result<(usize, BigInt), CompressionError> {
    let mut worst_parameter = 0;
    let mut worst_error = BigInt::ZERO;
    for (parameter, (reported, target)) in coarse.iter().zip(fine).enumerate() {
        let error = recovery_row_error(kernel, parameter, reported, target)?;
        if error > worst_error {
            worst_parameter = parameter;
            worst_error = error;
        }
    }
    Ok((worst_parameter, worst_error))
}

pub(super) fn support_inclusion_weights(fine: &[Vec<BigInt>], weights: &[BigInt]) -> Vec<BigInt> {
    let mut inclusion_weights = vec![BigInt::ZERO; fine[0].len()];
    for (row, weight) in fine.iter().zip(weights) {
        for (mass, inclusion) in row.iter().zip(&mut inclusion_weights) {
            if *mass != BigInt::ZERO {
                *inclusion += weight;
            }
        }
    }
    inclusion_weights
}

fn classification_mass(rows: &[Vec<BigInt>], weights: &[BigInt]) -> BigInt {
    let mut best = vec![BigInt::ZERO; rows[0].len()];
    for (row, weight) in rows.iter().zip(weights) {
        for (maximum, mass) in best.iter_mut().zip(row) {
            let weighted = weight * mass;
            if weighted > *maximum {
                *maximum = weighted;
            }
        }
    }
    best.into_iter().sum()
}

fn pair_recovery_bound(
    p: &[BigInt],
    q: &[BigInt],
    reported_p: &[BigInt],
    reported_q: &[BigInt],
    a: &BigInt,
    b: &BigInt,
    mass: &BigInt,
) -> RecoveryLowerBound {
    let fine_positive_mass = scaled_positive_mass(p, q, a, b);
    let reported_positive_mass = scaled_positive_mass(reported_p, reported_q, a, b);
    let weight_sum = a + b;
    let bound = if weight_sum == BigInt::ZERO {
        BigRational::ZERO
    } else {
        BigRational::new(
            &fine_positive_mass - &reported_positive_mass,
            weight_sum * mass,
        )
    };
    RecoveryLowerBound {
        fine_positive_mass,
        reported_positive_mass,
        bound,
    }
}

fn scaled_positive_mass(p: &[BigInt], q: &[BigInt], a: &BigInt, b: &BigInt) -> BigInt {
    p.iter()
        .zip(q)
        .map(|(left, right)| left * a - right * b)
        .filter(|delta| *delta > BigInt::ZERO)
        .sum()
}
