use super::compression::{support_inclusion_weights, uniform_support_size};
use super::simplex::{check_tableau_size, scaled, solve_standard};
use super::{
    prior_total, verify_standard, Certificate, CompressionError, Equality, SolveError, SolveLimits,
};
use super::{RecoveryUpperBound, ReportCompression};
use crate::bounded_loss::StochasticKernel;
use crate::BigInt;
use num_rational::BigRational;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SupportErasureError {
    InvalidExperiment(CompressionError),
    Solve(SolveError),
}

impl From<SolveError> for SupportErasureError {
    fn from(error: SolveError) -> Self {
        Self::Solve(error)
    }
}

/// Exact fixed-prior solution for complete erasure of uniform support laws.
pub struct PriorSupportRecovery {
    /// Coordinates of the uniform recovered law, ordered by decreasing inclusion weight.
    pub chosen_points: Vec<usize>,
    pub kernel: StochasticKernel,
    /// Prior-weighted total variation, in probability units.
    pub error: BigRational,
}

/// Exact fixed-prior solution for a constant report and arbitrary fine rows.
pub struct PriorErasureRecovery {
    pub kernel: StochasticKernel,
    /// Prior-weighted total variation, in probability units.
    pub error: BigRational,
}

/// A minimizing law paired with a prior attaining the same recovery error.
pub struct CertifiedErasureRecovery {
    pub recovery: RecoveryUpperBound,
    /// Unnormalized prior weights in the original parameter order.
    pub weights: Vec<BigInt>,
}

struct MinimaxErasureSolution {
    recovery: RecoveryUpperBound,
    row_prices: Vec<BigInt>,
    price_denominator: BigInt,
}

struct ErasureLpSolution {
    primal: Vec<BigInt>,
    primal_denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
}

struct OverlapLayer {
    point: usize,
    width: BigInt,
    slope: BigInt,
}

struct MinimaxLayer<'a> {
    point: usize,
    width: BigInt,
    end: &'a BigInt,
}

impl ReportCompression {
    /// Solve worst-row variation after complete erasure using overlap layers.
    /// Returns None for a nonconstant report.
    pub fn minimax_erasure_recovery(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<Option<RecoveryUpperBound>, SupportErasureError> {
        Ok(self
            .minimax_erasure_solution(fine, limits)?
            .map(|solution| solution.recovery))
    }

    /// Extract a least-favorable prior from the verified layer LP and
    /// independently replay its value with the fixed-prior allocator.
    /// Returns None for a nonconstant report.
    pub fn certified_minimax_erasure_recovery(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<Option<CertifiedErasureRecovery>, SupportErasureError> {
        let Some(solution) = self.minimax_erasure_solution(fine, limits)? else {
            return Ok(None);
        };
        let mut weights = solution.row_prices;
        let padding = solution.price_denominator - weights.iter().sum::<BigInt>();
        if padding < BigInt::ZERO || weights.iter().any(|weight| *weight < BigInt::ZERO) {
            return Err(SolveError::TableauInvariant.into());
        }
        weights[0] += padding;
        let weighted = self
            .prior_erasure_recovery(fine, &weights)
            .map_err(SupportErasureError::InvalidExperiment)?
            .ok_or(SolveError::TableauInvariant)?;
        if weighted.error != solution.recovery.bound {
            return Err(SolveError::TableauInvariant.into());
        }
        Ok(Some(CertifiedErasureRecovery {
            recovery: solution.recovery,
            weights,
        }))
    }

    fn minimax_erasure_solution(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<Option<MinimaxErasureSolution>, SupportErasureError> {
        let (reports, mass) = self
            .recovery_rows(fine)
            .map_err(SupportErasureError::InvalidExperiment)?;
        if reports[0].len() != 1 {
            return Ok(None);
        }
        let points = fine[0].len();
        let mut layers = Vec::new();
        for point in 0..points {
            let mut ends: Vec<_> = fine
                .iter()
                .map(|row| &row[point])
                .filter(|end| **end != BigInt::ZERO)
                .collect();
            ends.sort_unstable();
            ends.dedup();
            let mut start = &BigInt::ZERO;
            for end in ends {
                layers.push(MinimaxLayer {
                    point,
                    width: end - start,
                    end,
                });
                start = end;
            }
        }
        let count = layers.len();
        let error_column = count.checked_mul(2).ok_or(SolveError::TableauSizeLimit)?;
        let slack_start = error_column
            .checked_add(1)
            .ok_or(SolveError::TableauSizeLimit)?;
        let columns = slack_start
            .checked_add(fine.len())
            .ok_or(SolveError::TableauSizeLimit)?;
        let rows_count = count
            .checked_add(fine.len())
            .and_then(|n| n.checked_add(1))
            .ok_or(SolveError::TableauSizeLimit)?;
        check_tableau_size(columns, rows_count, limits)?;
        let mut equalities = Vec::with_capacity(rows_count);
        for (index, layer) in layers.iter().enumerate() {
            equalities.push(Equality {
                entries: vec![(index, 1.into()), (count + index, 1.into())],
                rhs: layer.width.clone(),
            });
        }
        equalities.push(Equality {
            entries: (0..count).map(|i| (i, 1.into())).collect(),
            rhs: mass.clone(),
        });
        for (parameter, row) in fine.iter().enumerate() {
            let mut entries: Vec<_> = layers
                .iter()
                .enumerate()
                .filter(|(_, layer)| layer.end <= &row[layer.point])
                .map(|(index, _)| (index, 1.into()))
                .collect();
            entries.extend([
                (error_column, 1.into()),
                (slack_start + parameter, (-1).into()),
            ]);
            equalities.push(Equality {
                entries,
                rhs: mass.clone(),
            });
        }
        let solution = solve_erasure_lp(&equalities, columns, error_column, limits)?;
        let mut law = vec![BigInt::ZERO; points];
        for (layer, amount) in layers.iter().zip(&solution.primal) {
            law[layer.point] += amount;
        }
        let recovery = replay_erasure(
            fine,
            law,
            &solution.primal_denominator * &mass,
            &mass,
            &solution.primal[error_column],
        )?;
        Ok(Some(MinimaxErasureSolution {
            recovery,
            row_prices: solution.dual[count + 1..].to_vec(),
            price_denominator: solution.dual_denominator,
        }))
    }

    /// Allocate a single recovered law to maximize prior-weighted overlap.
    /// Returns None when the report is nonconstant.
    pub fn prior_erasure_recovery(
        &self,
        fine: &[Vec<BigInt>],
        weights: &[BigInt],
    ) -> Result<Option<PriorErasureRecovery>, CompressionError> {
        let (reports, mass) = self.recovery_rows(fine)?;
        let weight_sum =
            prior_total(weights, fine.len()).map_err(CompressionError::InvalidExperiment)?;
        if reports[0].len() != 1 {
            return Ok(None);
        }
        let points = fine[0].len();
        let (row, overlap) = allocate_overlap(points, &mass, |point| {
            fine.iter()
                .zip(weights)
                .map(|(row, weight)| (row[point].clone(), weight.clone()))
                .collect()
        });
        // The largest supported cells cover at least one positive-prior row.
        let kernel = StochasticKernel::new(vec![row], points, mass.clone())
            .expect("positive-prior cell maxima cover the recovered row mass");
        let scale = weight_sum * mass;
        let error = BigRational::new(&scale - overlap, scale);
        Ok(Some(PriorErasureRecovery { kernel, error }))
    }

    /// Recover uniformly on the k most heavily represented coordinates under
    /// the supplied prior, where every input row has support size k.
    /// Ties favor smaller indices. Returns None for valid inputs outside this family.
    pub fn prior_support_erasure(
        &self,
        fine: &[Vec<BigInt>],
        weights: &[BigInt],
    ) -> Result<Option<PriorSupportRecovery>, CompressionError> {
        let (reports, _) = self.recovery_rows(fine)?;
        let weight_sum =
            prior_total(weights, fine.len()).map_err(CompressionError::InvalidExperiment)?;
        if reports[0].len() != 1 {
            return Ok(None);
        }
        let Some(size) = uniform_support_size(fine) else {
            return Ok(None);
        };
        let inclusion = support_inclusion_weights(fine, weights);
        let mut chosen_points: Vec<_> = (0..inclusion.len()).collect();
        chosen_points.sort_unstable_by(|&i, &j| inclusion[j].cmp(&inclusion[i]).then(i.cmp(&j)));
        chosen_points.truncate(size);
        let mut row = vec![BigInt::ZERO; inclusion.len()];
        let mut captured = BigInt::ZERO;
        for &i in &chosen_points {
            row[i] = 1.into();
            captured += &inclusion[i];
        }
        let denominator = BigInt::from(size);
        let kernel = StochasticKernel::new(vec![row], inclusion.len(), denominator.clone())
            .expect("the selected support has exactly k coordinates");
        let scale = weight_sum * denominator;
        let error = BigRational::new(&scale - captured, scale);
        Ok(Some(PriorSupportRecovery {
            chosen_points,
            kernel,
            error,
        }))
    }

    /// Solve uniform report-to-fine deficiency for a constant report and rows
    /// uniform on equal-size supports. Returns None outside this family.
    pub fn uniform_support_erasure(
        &self,
        fine: &[Vec<BigInt>],
        limits: SolveLimits,
    ) -> Result<Option<RecoveryUpperBound>, SupportErasureError> {
        let (reports, row_mass) = self
            .recovery_rows(fine)
            .map_err(SupportErasureError::InvalidExperiment)?;
        if reports[0].len() != 1 {
            return Ok(None);
        }
        let Some(size) = uniform_support_size(fine) else {
            return Ok(None);
        };
        let width = fine[0].len();
        let parameters = fine.len();
        let size = BigInt::from(size);
        let error_column = width.checked_mul(2).ok_or(SolveError::TableauSizeLimit)?;
        let slack_start = error_column
            .checked_add(1)
            .ok_or(SolveError::TableauSizeLimit)?;
        let columns = slack_start
            .checked_add(parameters)
            .ok_or(SolveError::TableauSizeLimit)?;
        let rows_count = width
            .checked_add(parameters)
            .and_then(|n| n.checked_add(1))
            .ok_or(SolveError::TableauSizeLimit)?;
        check_tableau_size(columns, rows_count, limits)?;
        let mut equalities = Vec::with_capacity(rows_count);
        for i in 0..width {
            equalities.push(Equality {
                entries: vec![(i, 1.into()), (width + i, 1.into())],
                rhs: 1.into(),
            });
        }
        equalities.push(Equality {
            entries: (0..width).map(|i| (i, 1.into())).collect(),
            rhs: size.clone(),
        });
        for (t, row) in fine.iter().enumerate() {
            let mut entries: Vec<_> = row
                .iter()
                .enumerate()
                .filter_map(|(i, cell)| (*cell != BigInt::ZERO).then_some((i, BigInt::from(1))))
                .collect();
            entries.extend([(error_column, 1.into()), (slack_start + t, (-1).into())]);
            equalities.push(Equality {
                entries,
                rhs: size.clone(),
            });
        }
        let solution = solve_erasure_lp(&equalities, columns, error_column, limits)?;
        let denominator = &solution.primal_denominator * size;
        replay_erasure(
            fine,
            solution.primal[..width].to_vec(),
            denominator,
            &row_mass,
            &solution.primal[error_column],
        )
        .map(Some)
    }
}

/// Fill coordinate prefixes in decreasing marginal score order.
/// Callers supply a budget no larger than the sum of the active maxima.
pub(super) fn allocate_overlap(
    points: usize,
    budget: &BigInt,
    mut breakpoints: impl FnMut(usize) -> Vec<(BigInt, BigInt)>,
) -> (Vec<BigInt>, BigInt) {
    let mut layers = Vec::new();
    for point in 0..points {
        let mut ends = breakpoints(point);
        ends.retain(|(end, weight)| *end > BigInt::ZERO && *weight > BigInt::ZERO);
        ends.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        let mut slope: BigInt = ends.iter().map(|(_, weight)| weight).sum();
        let mut start = BigInt::ZERO;
        for (end, weight) in ends {
            if end > start {
                layers.push(OverlapLayer {
                    point,
                    width: &end - &start,
                    slope: slope.clone(),
                });
                start = end;
            }
            slope -= weight;
        }
    }
    // Successive layers at the same coordinate have strictly decreasing slopes.
    layers.sort_unstable_by(|left, right| {
        right
            .slope
            .cmp(&left.slope)
            .then(left.point.cmp(&right.point))
    });
    let mut remaining = budget.clone();
    let mut overlap = BigInt::ZERO;
    let mut row = vec![BigInt::ZERO; points];
    for layer in layers {
        if remaining == BigInt::ZERO {
            break;
        }
        let take = remaining.clone().min(layer.width);
        remaining -= &take;
        overlap += &take * layer.slope;
        row[layer.point] += take;
    }
    (row, overlap)
}

fn solve_erasure_lp(
    equalities: &[Equality],
    columns: usize,
    error_column: usize,
    limits: SolveLimits,
) -> Result<ErasureLpSolution, SolveError> {
    let solution = solve_standard(equalities, columns, error_column, limits)?;
    let (primal, primal_denominator) = scaled(&solution.primal);
    let (dual, dual_denominator) = scaled(&solution.dual);
    verify_standard(
        equalities,
        columns,
        error_column,
        &Certificate {
            primal: &primal,
            primal_denominator: &primal_denominator,
            dual: &dual,
            dual_denominator: &dual_denominator,
        },
    )
    .map_err(SolveError::Certificate)?;
    Ok(ErasureLpSolution {
        primal,
        primal_denominator,
        dual,
        dual_denominator,
    })
}

fn replay_erasure(
    fine: &[Vec<BigInt>],
    law: Vec<BigInt>,
    denominator: BigInt,
    row_mass: &BigInt,
    error_numerator: &BigInt,
) -> Result<RecoveryUpperBound, SupportErasureError> {
    let (worst_parameter, worst_mass) = fine
        .iter()
        .enumerate()
        .map(|(parameter, row)| {
            let mass = law
                .iter()
                .zip(row)
                .map(|(recovered, target)| {
                    (recovered * row_mass - target * &denominator).max(BigInt::ZERO)
                })
                .sum::<BigInt>();
            (parameter, mass)
        })
        .rev()
        .max_by(|first, second| first.1.cmp(&second.1))
        .ok_or(SolveError::TableauInvariant)?;
    if worst_mass != error_numerator * row_mass {
        return Err(SolveError::TableauInvariant.into());
    }
    let width = law.len();
    let kernel = StochasticKernel::new(vec![law], width, denominator.clone())
        .map_err(|error| SolveError::Certificate(super::CertificateError::InvalidKernel(error)))?;
    Ok(RecoveryUpperBound {
        kernel,
        bound: BigRational::new(error_numerator.clone(), denominator),
        worst_parameter,
    })
}
