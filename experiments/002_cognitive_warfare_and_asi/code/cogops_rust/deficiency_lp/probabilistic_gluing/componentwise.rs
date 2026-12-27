//! Exact probabilistic repair by connected components of the cover.

use super::{
    validate_contexts, GluingContext, ProbabilisticGluingError, ProbabilisticGluingLp, SolveLimits,
    SolvedProbabilisticGluing,
};
use num_rational::BigRational;
use std::collections::{HashMap, HashSet};

pub struct GluingComponentSolution {
    /// Sorted original measurement indices. Their positions are the component's local indices.
    pub measurements: Vec<usize>,
    /// Original context indices in the order used by the component LP.
    pub contexts: Vec<usize>,
    pub solution: SolvedProbabilisticGluing,
}

pub struct FactoredProbabilisticGluing {
    measurements: usize,
    outcomes: usize,
    covered: HashSet<usize>,
    components: Vec<GluingComponentSolution>,
    /// Repaired entries in the original context and cell order.
    pub marginals: Vec<BigRational>,
    pub unweighted_l1: BigRational,
    pub pivots: usize,
}

impl FactoredProbabilisticGluing {
    /// The individually certified component solutions.
    pub fn components(&self) -> &[GluingComponentSolution] {
        &self.components
    }

    /// The exact probability of a full word, or None if the word is malformed.
    /// Measurements absent from the cover are fixed to outcome zero.
    pub fn probability(&self, word: &[usize]) -> Option<BigRational> {
        if word.len() != self.measurements || word.iter().any(|&x| x >= self.outcomes) {
            return None;
        }
        if word
            .iter()
            .enumerate()
            .any(|(i, &x)| x != 0 && !self.covered.contains(&i))
        {
            return Some(BigRational::ZERO);
        }
        Some(
            self.components
                .iter()
                .map(|block| {
                    let index = block
                        .measurements
                        .iter()
                        .fold(0, |cell, &m| cell * self.outcomes + word[m]);
                    &block.solution.optimum.joint[index]
                })
                .product(),
        )
    }
}

/// Solve the same entrywise L1 repair as the full LP, one cover component at a time.
///
/// The tableau limit applies to each component's LP. The pivot limit is shared
/// over all components. Empty contexts contribute their fixed unit marginal.
/// No table indexed by the Cartesian product of components is allocated.
pub fn solve_componentwise_gluing(
    measurements: usize,
    outcomes: usize,
    contexts: &[GluingContext],
    mut limits: SolveLimits,
) -> Result<FactoredProbabilisticGluing, ProbabilisticGluingError> {
    if outcomes == 0 {
        return Err(ProbabilisticGluingError::EmptyAlphabet);
    }
    let cells = validate_contexts(measurements, outcomes, contexts)?;
    let one = BigRational::from_integer(1.into());
    let mut marginals = vec![BigRational::ZERO; cells];
    let mut incidents: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut offsets = Vec::with_capacity(contexts.len());
    let mut offset = 0;
    for (index, ctx) in contexts.iter().enumerate() {
        offsets.push(offset);
        if ctx.measurements.is_empty() {
            marginals[offset] = one.clone();
        }
        offset += ctx.probabilities.len();
        for &m in &ctx.measurements {
            incidents.entry(m).or_default().push(index);
        }
    }
    let covered = incidents.keys().copied().collect();
    let mut visited = vec![false; contexts.len()];
    let mut components = Vec::new();
    let mut cost = BigRational::ZERO;
    let initial_pivots = limits.pivots;
    for (start, context) in contexts.iter().enumerate() {
        if visited[start] || context.measurements.is_empty() {
            continue;
        }
        let mut pending = vec![start];
        visited[start] = true;
        let mut context_indices = Vec::new();
        let mut variables = Vec::new();
        while let Some(index) = pending.pop() {
            context_indices.push(index);
            for &m in &contexts[index].measurements {
                if let Some(neighbors) = incidents.remove(&m) {
                    variables.push(m);
                    for neighbor in neighbors {
                        if !visited[neighbor] {
                            visited[neighbor] = true;
                            pending.push(neighbor);
                        }
                    }
                }
            }
        }
        variables.sort_unstable();
        context_indices.sort_unstable();
        let local: Vec<_> = context_indices
            .iter()
            .map(|&index| {
                let ctx = &contexts[index];
                GluingContext {
                    measurements: ctx
                        .measurements
                        .iter()
                        .map(|m| {
                            variables
                                .binary_search(m)
                                .expect("component includes every incident measurement")
                        })
                        .collect(),
                    probabilities: ctx.probabilities.clone(),
                }
            })
            .collect();
        let solution =
            ProbabilisticGluingLp::new(variables.len(), outcomes, &local, limits)?.solve(limits)?;
        limits.pivots -= solution.pivots;
        cost += &solution.optimum.unweighted_l1;
        let mut at = 0;
        for (&index, ctx) in context_indices.iter().zip(&local) {
            let count = ctx.probabilities.len();
            let offset = offsets[index];
            marginals[offset..offset + count]
                .clone_from_slice(&solution.optimum.marginals[at..at + count]);
            at += count;
        }
        components.push(GluingComponentSolution {
            measurements: variables,
            contexts: context_indices,
            solution,
        });
    }
    Ok(FactoredProbabilisticGluing {
        measurements,
        outcomes,
        covered,
        components,
        marginals,
        unweighted_l1: cost,
        pivots: initial_pivots - limits.pivots,
    })
}
