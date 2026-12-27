//! Exact one-click overlap counts and matching certificates on finite graphs.

use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OneClickError {
    UnknownContext { ray: usize, context: usize },
    RepeatedContext { ray: usize },
    ChoiceCount { expected: usize, actual: usize },
    SupportCount { expected: usize, actual: usize },
    UnknownRay { ray: usize },
    RayOutsideContext { context: usize, ray: usize },
    OverlappingMatching { context: usize, ray: usize },
    IsolatedContext { context: usize },
}

#[derive(Debug, Eq, PartialEq)]
pub struct OneClickDefect {
    pub mutual_rays: Vec<usize>,
    pub mismatched_rays: Vec<usize>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct OneClickOptimum {
    pub choices: Vec<usize>,
    pub defect: OneClickDefect,
}

fn check_incidence(contexts: usize, rays: &[(usize, usize)]) -> Result<(), OneClickError> {
    for (ray, &(left, right)) in rays.iter().enumerate() {
        for context in [left, right] {
            if context >= contexts {
                return Err(OneClickError::UnknownContext { ray, context });
            }
        }
        if left == right {
            return Err(OneClickError::RepeatedContext { ray });
        }
    }
    Ok(())
}

/// Count mutual selections and mismatches. Ray endpoints and context choices
/// use zero-based indices. Exactly one incident ray is chosen per context.
pub fn one_click_defect(
    contexts: usize,
    rays: &[(usize, usize)],
    choices: &[usize],
) -> Result<OneClickDefect, OneClickError> {
    check_incidence(contexts, rays)?;
    if choices.len() != contexts {
        return Err(OneClickError::ChoiceCount {
            expected: contexts,
            actual: choices.len(),
        });
    }
    for (context, &ray) in choices.iter().enumerate() {
        let &(left, right) = rays.get(ray).ok_or(OneClickError::UnknownRay { ray })?;
        if context != left && context != right {
            return Err(OneClickError::RayOutsideContext { context, ray });
        }
    }
    let mut defect = OneClickDefect {
        mutual_rays: Vec::new(),
        mismatched_rays: Vec::new(),
    };
    for (ray, &(left, right)) in rays.iter().enumerate() {
        match (choices[left] == ray, choices[right] == ray) {
            (true, true) => defect.mutual_rays.push(ray),
            (true, false) | (false, true) => defect.mismatched_rays.push(ray),
            (false, false) => (),
        }
    }
    Ok(defect)
}

/// Choose every ray in a supplied matching at both endpoints. At an
/// unmatched context, choose the first incident ray. Isolated contexts have
/// no legal selection. A near-perfect matching gives at most one mismatch.
pub fn choose_from_matching(
    contexts: usize,
    rays: &[(usize, usize)],
    matching: &[usize],
) -> Result<Vec<usize>, OneClickError> {
    check_incidence(contexts, rays)?;
    let mut selected = vec![None; contexts];
    for &ray in matching {
        let &(left, right) = rays.get(ray).ok_or(OneClickError::UnknownRay { ray })?;
        for context in [left, right] {
            if selected[context].replace(ray).is_some() {
                return Err(OneClickError::OverlappingMatching { context, ray });
            }
        }
    }
    for (ray, &(left, right)) in rays.iter().enumerate() {
        selected[left].get_or_insert(ray);
        selected[right].get_or_insert(ray);
    }
    selected
        .into_iter()
        .enumerate()
        .map(|(context, choice)| choice.ok_or(OneClickError::IsolatedContext { context }))
        .collect()
}

#[derive(Clone, Copy, Default)]
struct MatchDecision {
    size: usize,
    edge: Option<usize>,
}

fn matching_size(
    active: &mut [bool],
    neighbors: &[Vec<(usize, usize)>],
    memo: &mut HashMap<Vec<bool>, MatchDecision>,
) -> usize {
    let Some(vertex) = active.iter().position(|&free| free) else {
        return 0;
    };
    if let Some(known) = memo.get(active) {
        return known.size;
    }
    let cap = active.iter().filter(|&&free| free).count() / 2;
    let mut best = MatchDecision::default();
    active[vertex] = false;
    for &(partner, edge) in &neighbors[vertex] {
        if active[partner] {
            active[partner] = false;
            let size = 1 + matching_size(active, neighbors, memo);
            active[partner] = true;
            if size > best.size {
                best = MatchDecision {
                    size,
                    edge: Some(edge),
                };
            }
            if best.size == cap {
                break;
            }
        }
    }
    if best.size < cap {
        let size = matching_size(active, neighbors, memo);
        if size > best.size {
            best = MatchDecision { size, edge: None };
        }
    }
    active[vertex] = true;
    memo.insert(active.to_vec(), best);
    best.size
}

/// Minimize the number of rays chosen at just one endpoint.
///
/// Each support pair permits the corresponding left and right incidences.
/// Matching uses only rays permitted at both ends. A context with no
/// permitted choice is infeasible. The search may take exponential time
/// and space in the number of contexts that have a mutually permitted ray.
pub fn minimum_supported_one_click_defect(
    contexts: usize,
    rays: &[(usize, usize)],
    support: &[(bool, bool)],
) -> Result<OneClickOptimum, OneClickError> {
    check_incidence(contexts, rays)?;
    if support.len() != rays.len() {
        return Err(OneClickError::SupportCount {
            expected: rays.len(),
            actual: support.len(),
        });
    }
    let mut fallback = vec![None; contexts];
    let mut neighbors = vec![Vec::new(); contexts];
    for (ray, (&(left, right), &(allow_left, allow_right))) in rays.iter().zip(support).enumerate()
    {
        if allow_left {
            fallback[left].get_or_insert(ray);
        }
        if allow_right {
            fallback[right].get_or_insert(ray);
        }
        if allow_left && allow_right {
            neighbors[left].push((right, ray));
            neighbors[right].push((left, ray));
        }
    }
    let mut choices = fallback
        .into_iter()
        .enumerate()
        .map(|(context, choice)| choice.ok_or(OneClickError::IsolatedContext { context }))
        .collect::<Result<Vec<_>, _>>()?;

    let mut active: Vec<_> = neighbors.iter().map(|list| !list.is_empty()).collect();
    let mut memo = HashMap::new();
    matching_size(&mut active, &neighbors, &mut memo);
    while let Some(vertex) = active.iter().position(|&free| free) {
        let decision = memo[&active];
        active[vertex] = false;
        if let Some(ray) = decision.edge {
            let (left, right) = rays[ray];
            active[left] = false;
            active[right] = false;
            choices[left] = ray;
            choices[right] = ray;
        }
    }
    let defect = one_click_defect(contexts, rays, &choices)?;
    Ok(OneClickOptimum { choices, defect })
}
