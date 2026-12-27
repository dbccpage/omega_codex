//! Exact local-table repair on a certified running-intersection order.

use super::running_intersection::{project_table, projected_cell, JoinOrder};
use super::{
    check_tableau_size, probabilistic_join_forest, scaled, solve_standard, validate_contexts,
    validate_scope, verify_standard, Certificate, Equality, GluingContext, JoinLaw, JoinLawError,
    ProbabilisticGluingError, SolveError, SolveLimits,
};
use crate::BigInt;
use num_integer::Integer;
use num_rational::BigRational;

#[derive(Debug, Eq, PartialEq)]
pub enum ForestRepairError {
    Order(JoinLawError),
    WeightCount {
        expected: usize,
        actual: usize,
    },
    NegativeWeight(usize),
    AssignmentCount {
        expected: usize,
        actual: usize,
    },
    UnknownBag {
        target: usize,
        bag: usize,
    },
    TargetOutsideBag {
        target: usize,
        bag: usize,
        measurement: usize,
    },
    Solver(SolveError),
    CostMismatch,
}

#[derive(Debug)]
pub struct CertifiedForestRepair {
    pub joint: JoinLaw,
    /// Repaired tables in the original context and cell order.
    pub marginals: Vec<GluingContext>,
    pub weighted_l1: BigRational,
}

pub struct SolvedForestRepair {
    primal: Vec<BigInt>,
    primal_denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
    pub optimum: CertifiedForestRepair,
    pub pivots: usize,
}

impl SolvedForestRepair {
    pub fn certificate(&self) -> Certificate<'_> {
        Certificate {
            primal: &self.primal,
            primal_denominator: &self.primal_denominator,
            dual: &self.dual,
            dual_denominator: &self.dual_denominator,
        }
    }
}

pub struct ForestRepairLp<'a> {
    measurements: usize,
    outcomes: usize,
    contexts: &'a [GluingContext],
    parents: &'a [Option<usize>],
    weights: &'a [BigRational],
    bags: Vec<(&'a [usize], usize)>,
    projections: Vec<AssignedProjection>,
    rows: Vec<Equality>,
    cells: usize,
    columns: usize,
    cost_scale: BigInt,
}

/// A supplied running-intersection decomposition of the observed scopes.
pub struct BagDecomposition<'a> {
    pub scopes: Vec<&'a [usize]>,
    pub parents: &'a [Option<usize>],
    /// One containing bag for each observed context, in observation order.
    pub assigned_bags: Vec<usize>,
}

struct AssignedProjection {
    bag: usize,
    strides: Vec<usize>,
}

const SIZE_LIMIT: ForestRepairError = ForestRepairError::Solver(SolveError::TableauSizeLimit);

impl<'a> ForestRepairLp<'a> {
    /// Each context is normalized and every parent edge enforces separator equality.
    /// The objective uses a nonnegative weight for each context's entrywise L1 cost.
    /// The table sizes depend on local words and separator words.
    pub fn new(
        measurements: usize,
        outcomes: usize,
        contexts: &'a [GluingContext],
        parents: &'a [Option<usize>],
        weights: &'a [BigRational],
        limits: SolveLimits,
    ) -> Result<Self, ForestRepairError> {
        Self::with_bags(
            measurements,
            outcomes,
            contexts,
            weights,
            BagDecomposition {
                scopes: contexts
                    .iter()
                    .map(|local| local.measurements.as_slice())
                    .collect(),
                parents,
                assigned_bags: (0..contexts.len()).collect(),
            },
            limits,
        )
    }

    /// Optimize over bag distributions and score each target on its assigned
    /// sub-scope. Only the bags need to satisfy running intersection.
    pub fn with_bags(
        measurements: usize,
        outcomes: usize,
        contexts: &'a [GluingContext],
        weights: &'a [BigRational],
        decomposition: BagDecomposition<'a>,
        limits: SolveLimits,
    ) -> Result<Self, ForestRepairError> {
        let BagDecomposition {
            scopes,
            parents,
            assigned_bags,
        } = decomposition;
        if outcomes == 0 {
            return Err(ForestRepairError::Order(JoinLawError::InvalidTable(
                ProbabilisticGluingError::EmptyAlphabet,
            )));
        }
        let observed_cells = validate_contexts(measurements, outcomes, contexts)
            .map_err(|error| ForestRepairError::Order(JoinLawError::InvalidTable(error)))?;
        if weights.len() != contexts.len() {
            return Err(ForestRepairError::WeightCount {
                expected: contexts.len(),
                actual: weights.len(),
            });
        }
        if let Some(i) = weights
            .iter()
            .position(|weight| *weight < BigRational::ZERO)
        {
            return Err(ForestRepairError::NegativeWeight(i));
        }
        if assigned_bags.len() != contexts.len() {
            return Err(ForestRepairError::AssignmentCount {
                expected: contexts.len(),
                actual: assigned_bags.len(),
            });
        }
        for (bag, scope) in scopes.iter().enumerate() {
            validate_scope(measurements, scope, bag)
                .map_err(|error| ForestRepairError::Order(JoinLawError::InvalidTable(error)))?;
        }
        let mut order =
            JoinOrder::new(outcomes, scopes.clone(), parents).map_err(ForestRepairError::Order)?;
        let edges = (0..scopes.len())
            .map(|i| order.edge(i))
            .collect::<Result<Vec<_>, _>>()
            .map_err(ForestRepairError::Order)?;
        let separator_rows = edges.iter().flatten().try_fold(0_usize, |total, edge| {
            total.checked_add(edge.cells - 1).ok_or(SIZE_LIMIT)
        })?;
        let projections = contexts
            .iter()
            .zip(assigned_bags)
            .enumerate()
            .map(|(target, (local, bag))| {
                if bag >= scopes.len() {
                    return Err(ForestRepairError::UnknownBag { target, bag });
                }
                let strides =
                    order
                        .projection(bag, &local.measurements)
                        .map_err(|measurement| ForestRepairError::TargetOutsideBag {
                            target,
                            bag,
                            measurement,
                        })?;
                Ok(AssignedProjection { bag, strides })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let cells = order.sizes.iter().try_fold(0_usize, |total, &size| {
            total.checked_add(size).ok_or(SIZE_LIMIT)
        })?;
        let columns = observed_cells
            .checked_mul(3)
            .and_then(|n| n.checked_add(cells))
            .and_then(|n| n.checked_add(1))
            .ok_or(SIZE_LIMIT)?;
        let equations = observed_cells
            .checked_mul(2)
            .and_then(|n| n.checked_add(scopes.len()))
            .and_then(|n| n.checked_add(separator_rows))
            .and_then(|n| n.checked_add(1))
            .ok_or(SIZE_LIMIT)?;
        check_tableau_size(columns, equations, limits).map_err(ForestRepairError::Solver)?;

        let mass_scale = contexts
            .iter()
            .flat_map(|ctx| &ctx.probabilities)
            .fold(BigInt::from(1), |scale, p| scale.lcm(p.denom()));
        let (weight_numerators, weight_denominator) = scaled(weights);
        let mut rows = Vec::with_capacity(equations);
        let mut offsets = Vec::with_capacity(scopes.len());
        let mut total = vec![(cells, (-1).into())];
        let mut offset = 0;
        for &size in &order.sizes {
            offsets.push(offset);
            rows.push(Equality {
                entries: (offset..offset + size)
                    .map(|column| (column, 1.into()))
                    .collect(),
                rhs: 1.into(),
            });
            offset += size;
        }
        let mut cell = 0;
        for ((local, projection), weight) in
            contexts.iter().zip(&projections).zip(weight_numerators)
        {
            let bag = projection.bag;
            let mut groups = vec![Vec::new(); local.probabilities.len()];
            for word in 0..order.sizes[bag] {
                let index = projected_cell(word, &projection.strides, outcomes);
                groups[index].push(offsets[bag] + word);
            }
            for (p, contributors) in local.probabilities.iter().zip(groups) {
                let slack = cells + 1 + 3 * cell;
                let rhs = p.numer() * (&mass_scale / p.denom());
                let mut upper: Vec<_> = contributors
                    .iter()
                    .map(|&col| (col, mass_scale.clone()))
                    .collect();
                let mut lower: Vec<_> = contributors
                    .into_iter()
                    .map(|col| (col, -&mass_scale))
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
                if weight != BigInt::ZERO {
                    total.push((slack, weight.clone()));
                }
                cell += 1;
            }
        }
        for (child, edge) in edges.into_iter().enumerate() {
            let Some(edge) = edge else { continue };
            // Normalization enforces the last separator cell when the others agree.
            let mut shared = (1..edge.cells)
                .map(|_| Equality {
                    entries: Vec::new(),
                    rhs: BigInt::ZERO,
                })
                .collect::<Vec<_>>();
            for (context, strides, sign) in [
                (edge.parent, &edge.parent_strides, 1),
                (child, &edge.child_strides, -1),
            ] {
                for cell in 0..order.sizes[context] {
                    let index = projected_cell(cell, strides, outcomes);
                    if let Some(row) = shared.get_mut(index) {
                        row.entries.push((offsets[context] + cell, sign.into()));
                    }
                }
            }
            rows.extend(shared);
        }
        rows.push(Equality {
            entries: total,
            rhs: BigInt::ZERO,
        });
        Ok(Self {
            measurements,
            outcomes,
            contexts,
            parents,
            weights,
            bags: scopes.into_iter().zip(order.sizes).collect(),
            projections,
            rows,
            cells,
            columns,
            cost_scale: mass_scale * weight_denominator,
        })
    }

    /// Replay primal feasibility, the dual bound and zero gap, then reconstruct
    /// a factored law and recompute the weighted cost in probability units.
    pub fn verify(
        &self,
        certificate: Certificate<'_>,
    ) -> Result<CertifiedForestRepair, ForestRepairError> {
        verify_standard(&self.rows, self.columns, self.cells, &certificate)
            .map_err(|error| ForestRepairError::Solver(SolveError::Certificate(error)))?;
        let mut primal = certificate.primal[..self.cells].iter();
        let bags: Vec<_> = self
            .bags
            .iter()
            .map(|&(scope, size)| GluingContext {
                measurements: scope.to_vec(),
                probabilities: primal
                    .by_ref()
                    .take(size)
                    .map(|p| BigRational::new(p.clone(), certificate.primal_denominator.clone()))
                    .collect(),
            })
            .collect();
        let marginals: Vec<_> = self
            .contexts
            .iter()
            .zip(&self.projections)
            .map(|(local, projection)| GluingContext {
                measurements: local.measurements.clone(),
                probabilities: project_table(
                    &bags[projection.bag].probabilities,
                    &projection.strides,
                    self.outcomes,
                    local.probabilities.len(),
                ),
            })
            .collect();
        let weighted_l1: BigRational = marginals
            .iter()
            .zip(self.contexts)
            .zip(self.weights)
            .map(|((repaired, observed), weight)| {
                let residual: BigRational = repaired
                    .probabilities
                    .iter()
                    .zip(&observed.probabilities)
                    .map(|(a, b)| a.max(b) - a.min(b))
                    .sum();
                residual * weight
            })
            .sum();
        let claimed = BigRational::new(
            certificate.primal[self.cells].clone(),
            certificate.primal_denominator * &self.cost_scale,
        );
        if weighted_l1 != claimed {
            return Err(ForestRepairError::CostMismatch);
        }
        let joint =
            probabilistic_join_forest(self.measurements, self.outcomes, &bags, self.parents)
                .map_err(ForestRepairError::Order)?;
        Ok(CertifiedForestRepair {
            joint,
            marginals,
            weighted_l1,
        })
    }

    pub fn solve(&self, limits: SolveLimits) -> Result<SolvedForestRepair, ForestRepairError> {
        let solution = solve_standard(&self.rows, self.columns, self.cells, limits)
            .map_err(ForestRepairError::Solver)?;
        let (primal, primal_denominator) = scaled(&solution.primal);
        let (dual, dual_denominator) = scaled(&solution.dual);
        let optimum = self.verify(Certificate {
            primal: &primal,
            primal_denominator: &primal_denominator,
            dual: &dual,
            dual_denominator: &dual_denominator,
        })?;
        Ok(SolvedForestRepair {
            primal,
            primal_denominator,
            dual,
            dual_denominator,
            optimum,
            pivots: solution.pivots,
        })
    }
}
