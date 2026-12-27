//! Exact joint laws on running-intersection covers.

use super::{power, validate_contexts, GluingContext, ProbabilisticGluingError};
use num_rational::BigRational;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Eq, PartialEq)]
pub enum JoinLawError {
    InvalidTable(ProbabilisticGluingError),
    ParentCount {
        expected: usize,
        actual: usize,
    },
    ParentNotEarlier {
        context: usize,
        parent: usize,
    },
    UncoveredOverlap {
        context: usize,
        measurement: usize,
    },
    SeparatorMismatch {
        context: usize,
        parent: usize,
        /// Lexicographic index in the child's order of separator measurements.
        cell: usize,
    },
}

#[derive(Debug)]
pub(super) struct Factor {
    pub(super) measurements: Vec<usize>,
    pub(super) weights: Vec<BigRational>,
}

/// A normalized rational joint law stored as root laws and conditional factors.
#[derive(Debug)]
pub struct JoinLaw {
    measurements: usize,
    outcomes: usize,
    covered: HashSet<usize>,
    factors: Vec<Factor>,
}

impl JoinLaw {
    pub(super) fn from_factors(measurements: usize, outcomes: usize, factors: Vec<Factor>) -> Self {
        let covered = factors
            .iter()
            .flat_map(|f| f.measurements.iter().copied())
            .collect();
        Self {
            measurements,
            outcomes,
            covered,
            factors,
        }
    }

    /// Return the mass of a full outcome word, or None for a malformed word.
    /// Measurements absent from all contexts are fixed to outcome zero.
    pub fn probability(&self, word: &[usize]) -> Option<BigRational> {
        if word.len() != self.measurements || word.iter().any(|&outcome| outcome >= self.outcomes) {
            return None;
        }
        if word
            .iter()
            .enumerate()
            .any(|(m, &outcome)| outcome != 0 && !self.covered.contains(&m))
        {
            return Some(BigRational::ZERO);
        }
        Some(
            self.factors
                .iter()
                .map(|factor| {
                    let index = factor
                        .measurements
                        .iter()
                        .fold(0, |cell, &m| cell * self.outcomes + word[m]);
                    &factor.weights[index]
                })
                .product(),
        )
    }
}

pub(super) fn projected_cell(cell: usize, strides: &[usize], outcomes: usize) -> usize {
    strides.iter().fold(0, |index, stride| {
        index * outcomes + (cell / stride) % outcomes
    })
}

pub(super) struct JoinEdge {
    pub(super) parent: usize,
    pub(super) child_strides: Vec<usize>,
    pub(super) parent_strides: Vec<usize>,
    pub(super) cells: usize,
}

pub(super) struct JoinOrder<'a> {
    outcomes: usize,
    scopes: Vec<&'a [usize]>,
    parents: &'a [Option<usize>],
    strides: Vec<HashMap<usize, usize>>,
    pub(super) sizes: Vec<usize>,
    covered: HashSet<usize>,
}

impl<'a> JoinOrder<'a> {
    pub(super) fn new(
        outcomes: usize,
        scopes: Vec<&'a [usize]>,
        parents: &'a [Option<usize>],
    ) -> Result<Self, JoinLawError> {
        if parents.len() != scopes.len() {
            return Err(JoinLawError::ParentCount {
                expected: scopes.len(),
                actual: parents.len(),
            });
        }
        let sizes = scopes
            .iter()
            .map(|scope| power(outcomes, scope.len()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(JoinLawError::InvalidTable)?;
        let strides = scopes
            .iter()
            .zip(&sizes)
            .map(|(&scope, &size)| {
                let mut stride = size;
                scope
                    .iter()
                    .map(|&measurement| {
                        stride /= outcomes;
                        (measurement, stride)
                    })
                    .collect()
            })
            .collect();
        Ok(Self {
            outcomes,
            scopes,
            parents,
            strides,
            sizes,
            covered: HashSet::new(),
        })
    }

    pub(super) fn projection(&self, bag: usize, scope: &[usize]) -> Result<Vec<usize>, usize> {
        scope
            .iter()
            .map(|&m| self.strides[bag].get(&m).copied().ok_or(m))
            .collect()
    }

    /// Validate the next scope in order and return its separator layout.
    pub(super) fn edge(&mut self, context: usize) -> Result<Option<JoinEdge>, JoinLawError> {
        let scope = self.scopes[context];
        let parent = self.parents[context];
        if let Some(parent) = parent {
            if parent >= context {
                return Err(JoinLawError::ParentNotEarlier { context, parent });
            }
        }
        let mut child_strides = Vec::new();
        let mut parent_strides = Vec::new();
        for &measurement in scope {
            if self.covered.contains(&measurement) {
                let parent_stride = parent
                    .and_then(|p| self.strides[p].get(&measurement))
                    .ok_or(JoinLawError::UncoveredOverlap {
                        context,
                        measurement,
                    })?;
                parent_strides.push(*parent_stride);
                child_strides.push(self.strides[context][&measurement]);
            }
        }
        self.covered.extend(scope.iter().copied());
        parent
            .map(|parent| {
                let cells = power(self.outcomes, child_strides.len())
                    .map_err(JoinLawError::InvalidTable)?;
                Ok(JoinEdge {
                    parent,
                    child_strides,
                    parent_strides,
                    cells,
                })
            })
            .transpose()
    }
}

pub(super) fn project_table(
    table: &[BigRational],
    strides: &[usize],
    outcomes: usize,
    cells: usize,
) -> Vec<BigRational> {
    let mut marginal = vec![BigRational::ZERO; cells];
    for (cell, mass) in table.iter().enumerate() {
        marginal[projected_cell(cell, strides, outcomes)] += mass;
    }
    marginal
}

pub(super) fn measurement_strides(local: &GluingContext, outcomes: usize) -> HashMap<usize, usize> {
    let mut stride = local.probabilities.len();
    local
        .measurements
        .iter()
        .map(|&measurement| {
            stride /= outcomes;
            (measurement, stride)
        })
        .collect()
}

pub(super) struct SeparatorTables {
    right_strides: Vec<usize>,
    left: Vec<BigRational>,
    right: Vec<BigRational>,
}

impl SeparatorTables {
    pub(super) fn distance(&self) -> BigRational {
        self.left
            .iter()
            .zip(&self.right)
            .map(|(a, b)| a.max(b) - a.min(b))
            .sum()
    }
}

pub(super) fn separator_tables(
    left: &GluingContext,
    right: &GluingContext,
    left_strides: &HashMap<usize, usize>,
    right_strides: &HashMap<usize, usize>,
    outcomes: usize,
) -> Result<SeparatorTables, ProbabilisticGluingError> {
    let (left_shared, right_shared): (Vec<_>, Vec<_>) = right
        .measurements
        .iter()
        .filter_map(|m| {
            left_strides
                .get(m)
                .map(|&stride| (stride, right_strides[m]))
        })
        .unzip();
    let cells = power(outcomes, right_shared.len())?;
    Ok(SeparatorTables {
        left: project_table(&left.probabilities, &left_shared, outcomes, cells),
        right: project_table(&right.probabilities, &right_shared, outcomes, cells),
        right_strides: right_shared,
    })
}

/// Normalize each fiber, choosing the first compatible cell on a zero fiber.
pub(super) fn conditional_table(
    probabilities: &[BigRational],
    separator_strides: &[usize],
    outcomes: usize,
    marginal: &[BigRational],
) -> Vec<BigRational> {
    let one = BigRational::from_integer(1.into());
    let mut represented = vec![false; marginal.len()];
    probabilities
        .iter()
        .enumerate()
        .map(|(cell, mass)| {
            let shared = projected_cell(cell, separator_strides, outcomes);
            if marginal[shared] != BigRational::ZERO {
                mass / &marginal[shared]
            } else if std::mem::replace(&mut represented[shared], true) {
                BigRational::ZERO
            } else {
                one.clone()
            }
        })
        .collect()
}

#[derive(Debug)]
pub struct PairGluingRepair {
    /// A factored joint law whose left marginal is the original left input table.
    pub joint: JoinLaw,
    /// The repaired right marginal in its original measurement order.
    pub right_marginal: Vec<BigRational>,
    /// The minimum total entrywise L1 repair, equal to the separator discrepancy.
    pub unweighted_l1: BigRational,
}

/// Find an exact minimum-cost joint repair of two normalized local laws.
///
/// Positive right fibers retain their conditional law. For a zero right fiber
/// the conditional mass is assigned to the first compatible cell, with all
/// right-only coordinates zero. This uses local and separator tables.
pub fn repair_probabilistic_pair(
    measurements: usize,
    outcomes: usize,
    contexts: &[GluingContext; 2],
) -> Result<PairGluingRepair, ProbabilisticGluingError> {
    if outcomes == 0 {
        return Err(ProbabilisticGluingError::EmptyAlphabet);
    }
    validate_contexts(measurements, outcomes, contexts)?;
    let [left, right] = contexts;
    let left_strides = measurement_strides(left, outcomes);
    let right_strides = measurement_strides(right, outcomes);
    let separator = separator_tables(left, right, &left_strides, &right_strides, outcomes)?;
    let unweighted_l1 = separator.distance();

    let weights = conditional_table(
        &right.probabilities,
        &separator.right_strides,
        outcomes,
        &separator.right,
    );
    let right_marginal = weights
        .iter()
        .enumerate()
        .map(|(cell, weight)| {
            &separator.left[projected_cell(cell, &separator.right_strides, outcomes)] * weight
        })
        .collect();
    let joint = JoinLaw::from_factors(
        measurements,
        outcomes,
        vec![
            Factor {
                measurements: left.measurements.clone(),
                weights: left.probabilities.clone(),
            },
            Factor {
                measurements: right.measurements.clone(),
                weights,
            },
        ],
    );
    Ok(PairGluingRepair {
        joint,
        right_marginal,
        unweighted_l1,
    })
}

/// Construct a joint law from normalized local tables on a certified forest.
///
/// Parents precede their children and contain the child's entire intersection
/// with earlier scopes. Roots introduce disjoint scopes. At every parent edge
/// the two exact marginals on the intersection must agree. A disagreement there
/// excludes a joint law, while a malformed forest establishes no feasibility
/// result. Construction allocates only tables on local scopes and separators.
pub fn probabilistic_join_forest(
    measurements: usize,
    outcomes: usize,
    contexts: &[GluingContext],
    parents: &[Option<usize>],
) -> Result<JoinLaw, JoinLawError> {
    if outcomes == 0 {
        return Err(JoinLawError::InvalidTable(
            ProbabilisticGluingError::EmptyAlphabet,
        ));
    }
    validate_contexts(measurements, outcomes, contexts).map_err(JoinLawError::InvalidTable)?;
    let scopes = contexts
        .iter()
        .map(|local| local.measurements.as_slice())
        .collect();
    let mut order = JoinOrder::new(outcomes, scopes, parents)?;
    let mut factors = Vec::with_capacity(contexts.len());
    for (context, local) in contexts.iter().enumerate() {
        let weights = if let Some(JoinEdge {
            parent,
            child_strides,
            parent_strides,
            cells,
        }) = order.edge(context)?
        {
            let local_marginal =
                project_table(&local.probabilities, &child_strides, outcomes, cells);
            let parent_marginal = project_table(
                &contexts[parent].probabilities,
                &parent_strides,
                outcomes,
                cells,
            );
            if let Some(cell) = local_marginal
                .iter()
                .zip(&parent_marginal)
                .position(|(child, parent)| child != parent)
            {
                return Err(JoinLawError::SeparatorMismatch {
                    context,
                    parent,
                    cell,
                });
            }
            local
                .probabilities
                .iter()
                .enumerate()
                .map(|(cell, mass)| {
                    let overlap = &local_marginal[projected_cell(cell, &child_strides, outcomes)];
                    if *overlap == BigRational::ZERO {
                        BigRational::ZERO
                    } else {
                        mass / overlap
                    }
                })
                .collect()
        } else {
            local.probabilities.clone()
        };
        factors.push(Factor {
            measurements: local.measurements.clone(),
            weights,
        });
    }
    Ok(JoinLaw {
        measurements,
        outcomes,
        covered: order.covered,
        factors,
    })
}
