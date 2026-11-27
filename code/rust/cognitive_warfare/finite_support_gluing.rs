//! Exact overlap defect for finite families of supported local sections.

use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SupportedContext {
    pub measurements: Vec<usize>,
    /// Outcomes in the same order as `measurements`, with one row per supported section.
    pub sections: Vec<Vec<usize>>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum SupportGluingError {
    DuplicateMeasurement {
        context: usize,
        measurement: usize,
    },
    SectionLength {
        context: usize,
        section: usize,
        expected: usize,
        actual: usize,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub enum JoinGluingError {
    InvalidSupport(SupportGluingError),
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
    EmptyRoot {
        context: usize,
    },
    MissingTransfer {
        context: usize,
        parent_section: usize,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct GluingOptimum {
    /// Indices of the chosen sections, one per context.
    pub choices: Vec<usize>,
    /// Number of disagreed measurement occurrences across unordered context pairs.
    pub mismatch_count: u128,
    /// The common assignment on the covered measurements when the minimum is zero.
    pub global: Option<BTreeMap<usize, usize>>,
}

#[derive(Clone, Copy)]
struct Comparison {
    previous_context: usize,
    previous_slot: usize,
    current_slot: usize,
}

fn validate_contexts(contexts: &[SupportedContext]) -> Result<(), SupportGluingError> {
    for (context, local) in contexts.iter().enumerate() {
        let mut seen = HashSet::with_capacity(local.measurements.len());
        for &measurement in &local.measurements {
            if !seen.insert(measurement) {
                return Err(SupportGluingError::DuplicateMeasurement {
                    context,
                    measurement,
                });
            }
        }
        for (section, values) in local.sections.iter().enumerate() {
            if values.len() != local.measurements.len() {
                return Err(SupportGluingError::SectionLength {
                    context,
                    section,
                    expected: local.measurements.len(),
                    actual: values.len(),
                });
            }
        }
    }
    Ok(())
}

fn comparisons(contexts: &[SupportedContext]) -> Vec<Vec<Comparison>> {
    let mut overlaps = vec![Vec::new(); contexts.len()];
    let mut locations: HashMap<usize, Vec<(usize, usize)>> = HashMap::new();
    for (context, local) in contexts.iter().enumerate() {
        for (slot, &measurement) in local.measurements.iter().enumerate() {
            let previous = locations.entry(measurement).or_default();
            overlaps[context].extend(previous.iter().map(|&(seen, offset)| Comparison {
                previous_context: seen,
                previous_slot: offset,
                current_slot: slot,
            }));
            previous.push((context, slot));
        }
    }
    overlaps
}

/// Check whether every context can extend the assigned values on its intersection.
pub fn partial_support_is_locally_admitted(
    contexts: &[SupportedContext],
    partial: &BTreeMap<usize, usize>,
) -> Result<bool, SupportGluingError> {
    validate_contexts(contexts)?;
    Ok(contexts.iter().all(|context| {
        context.sections.iter().any(|section| {
            context
                .measurements
                .iter()
                .zip(section)
                .all(|(measurement, outcome)| {
                    partial
                        .get(measurement)
                        .is_none_or(|proposed| proposed == outcome)
                })
        })
    }))
}

/// Validate a running-intersection forest and assemble a zero-defect assignment.
///
/// Parents must precede their children. A root must be disjoint from earlier
/// scopes and have a supported row. Every measurement shared with earlier scopes
/// must occur in the designated parent, and every parent row must project to a
/// supported child row on that overlap. A failed certificate leaves global
/// feasibility undecided. No product of local supports is enumerated.
pub fn glue_join_forest(
    contexts: &[SupportedContext],
    parents: &[Option<usize>],
) -> Result<GluingOptimum, JoinGluingError> {
    validate_contexts(contexts).map_err(JoinGluingError::InvalidSupport)?;
    if parents.len() != contexts.len() {
        return Err(JoinGluingError::ParentCount {
            expected: contexts.len(),
            actual: parents.len(),
        });
    }

    let mut global = BTreeMap::new();
    let mut choices = Vec::with_capacity(contexts.len());
    for (context, (local, &parent)) in contexts.iter().zip(parents).enumerate() {
        let mut parent_slots = HashMap::new();
        if let Some(parent) = parent {
            if parent >= context {
                return Err(JoinGluingError::ParentNotEarlier { context, parent });
            }
            parent_slots.extend(contexts[parent].measurements.iter().copied().zip(0..));
        }
        let mut shared_slots = Vec::new();
        for (child_slot, &measurement) in local.measurements.iter().enumerate() {
            if global.contains_key(&measurement) {
                let &parent_slot =
                    parent_slots
                        .get(&measurement)
                        .ok_or(JoinGluingError::UncoveredOverlap {
                            context,
                            measurement,
                        })?;
                shared_slots.push((child_slot, parent_slot));
            }
        }

        let choice = if let Some(parent) = parent {
            let mut child_projections = HashMap::new();
            for (index, row) in local.sections.iter().enumerate() {
                let key: Vec<_> = shared_slots.iter().map(|&(slot, _)| row[slot]).collect();
                child_projections.entry(key).or_insert(index);
            }
            let child_index = |index: usize| {
                let row = &contexts[parent].sections[index];
                let key: Vec<_> = shared_slots.iter().map(|&(_, slot)| row[slot]).collect();
                child_projections
                    .get(&key)
                    .copied()
                    .ok_or(JoinGluingError::MissingTransfer {
                        context,
                        parent_section: index,
                    })
            };
            for index in 0..contexts[parent].sections.len() {
                child_index(index)?;
            }
            child_index(choices[parent])?
        } else {
            if local.sections.is_empty() {
                return Err(JoinGluingError::EmptyRoot { context });
            }
            0
        };
        choices.push(choice);
        global.extend(
            local
                .measurements
                .iter()
                .copied()
                .zip(local.sections[choice].iter().copied()),
        );
    }

    Ok(GluingOptimum {
        choices,
        mismatch_count: 0,
        global: Some(global),
    })
}

/// Minimize pairwise overlap mismatches over one supported choice per context.
///
/// An empty support makes the product infeasible and yields `Ok(None)`. An
/// empty cover has one empty choice and a zero defect. The search can take
/// exponential time in the number of supported section choices.
pub fn minimum_support_gluing(
    contexts: &[SupportedContext],
) -> Result<Option<GluingOptimum>, SupportGluingError> {
    validate_contexts(contexts)?;
    if contexts.iter().any(|context| context.sections.is_empty()) {
        return Ok(None);
    }
    let overlaps = comparisons(contexts);

    let mut choices: Vec<usize> = Vec::with_capacity(contexts.len());
    let mut prefix_cost = vec![0_u128];
    let mut next_choice = vec![0; contexts.len()];
    let mut best_choices = Vec::new();
    let mut best_cost = u128::MAX;
    loop {
        let depth = choices.len();
        if depth == contexts.len() {
            best_choices.clone_from(&choices);
            best_cost = prefix_cost[depth];
            if best_cost == 0 {
                break;
            }
        } else if next_choice[depth] < contexts[depth].sections.len() {
            let candidate = next_choice[depth];
            next_choice[depth] += 1;
            let values = &contexts[depth].sections[candidate];
            let added = overlaps[depth]
                .iter()
                .filter(|comparison| {
                    let earlier = comparison.previous_context;
                    let previous = &contexts[earlier].sections[choices[earlier]];
                    previous[comparison.previous_slot] != values[comparison.current_slot]
                })
                .count() as u128;
            let cost = prefix_cost[depth] + added;
            if cost < best_cost {
                choices.push(candidate);
                prefix_cost.push(cost);
                if depth + 1 < contexts.len() {
                    next_choice[depth + 1] = 0;
                }
            }
            continue;
        }
        if choices.pop().is_none() {
            break;
        }
        prefix_cost.pop();
    }

    let global = (best_cost == 0).then(|| {
        contexts
            .iter()
            .zip(&best_choices)
            .flat_map(|(context, &choice)| {
                context
                    .measurements
                    .iter()
                    .copied()
                    .zip(context.sections[choice].iter().copied())
            })
            .collect()
    });
    Ok(Some(GluingOptimum {
        choices: best_choices,
        mismatch_count: best_cost,
        global,
    }))
}
