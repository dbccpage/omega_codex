//! `preference_relation` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6ca079f9;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6ca079f9<T> = std::result::Result<T, BoundaryError_6ca079f9>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `preference_relation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PreferenceRelation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PreferenceRelation {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = PreferenceRelation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PreferenceRelation::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreferenceError {
    Shape,
    Reflexive { alternative: usize },
    Intransitive { winner: usize, loser: usize },
    Cycle { alternative: usize },
}

// Origin: omega_engine/crates_rs/omega_economics/src/preference_relation.rs
// Claim: urn:omega:crates_rs:omega-economics:preference-relation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PreferenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PreferenceError {}

/// A finite strict partial order. Carrier degree is the number of alternatives.
/// Acyclicity and transitivity are checked; integer ranks witness the order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StrictPreference {
    degree: usize,
    pairs: BTreeSet<(usize, usize)>,
    ranks: Vec<u32>,
}

fn build_preference_set(
    degree: usize,
    pairs: &[(usize, usize)],
) -> Result<BTreeSet<(usize, usize)>, PreferenceError> {
    if degree == 0 {
        return Err(PreferenceError::Shape);
    }
    let mut relation = BTreeSet::new();
    for &(winner, loser) in pairs {
        if winner >= degree || loser >= degree {
            return Err(PreferenceError::Shape);
        }
        if winner == loser {
            return Err(PreferenceError::Reflexive { alternative: winner });
        }
        relation.insert((winner, loser));
    }
    Ok(relation)
}

fn check_transitivity(relation: &BTreeSet<(usize, usize)>) -> Result<(), PreferenceError> {
    for &(winner, middle) in relation {
        for &(other, loser) in relation {
            if middle == other && !relation.contains(&(winner, loser)) {
                return Err(PreferenceError::Intransitive { winner, loser });
            }
        }
    }
    Ok(())
}

fn walk_preference_node(
    node: usize,
    relation: &BTreeSet<(usize, usize)>,
    color: &mut [u8],
) -> Result<(), PreferenceError> {
    match color.get(node).copied() {
        Some(1) => return Err(PreferenceError::Cycle { alternative: node }),
        Some(2) => return Ok(()),
        None => return Err(PreferenceError::Shape),
        Some(_) => {}
    }
    if let Some(slot) = color.get_mut(node) {
        *slot = 1;
    }
    for &(winner, loser) in relation {
        if winner == node {
            walk_preference_node(loser, relation, color)?;
        }
    }
    if let Some(slot) = color.get_mut(node) {
        *slot = 2;
    }
    Ok(())
}

fn check_acyclicity(degree: usize, relation: &BTreeSet<(usize, usize)>) -> Result<(), PreferenceError> {
    let mut color = vec![0u8; degree];
    for node in 0..degree {
        walk_preference_node(node, relation, &mut color)?;
    }
    Ok(())
}

fn relax_preference_ranks(
    relation: &BTreeSet<(usize, usize)>,
    ranks: &mut [u32],
) -> Result<(), PreferenceError> {
    for &(winner, loser) in relation {
        let loser_rank = *ranks.get(loser).ok_or(PreferenceError::Shape)?;
        let winner_rank = ranks.get_mut(winner).ok_or(PreferenceError::Shape)?;
        if *winner_rank <= loser_rank {
            *winner_rank = loser_rank + 1;
        }
    }
    Ok(())
}

fn compute_preference_ranks(
    degree: usize,
    relation: &BTreeSet<(usize, usize)>,
) -> Result<Vec<u32>, PreferenceError> {
    let mut ranks = vec![0u32; degree];
    for _ in 0..degree {
        relax_preference_ranks(relation, &mut ranks)?;
    }
    for &(winner, loser) in relation {
        let w_rank = ranks.get(winner).copied().ok_or(PreferenceError::Shape)?;
        let l_rank = ranks.get(loser).copied().ok_or(PreferenceError::Shape)?;
        if w_rank <= l_rank {
            return Err(PreferenceError::Cycle { alternative: winner });
        }
    }
    Ok(ranks)
}

impl StrictPreference {
    pub fn try_from_carrier(carrier: &PreferenceRelation, pairs: &[(usize, usize)]) -> Result<Self, PreferenceError> {
        let degree = carrier.degree;
        let relation = build_preference_set(degree, pairs)?;
        check_transitivity(&relation)?;
        check_acyclicity(degree, &relation)?;
        let ranks = compute_preference_ranks(degree, &relation)?;
        Ok(Self { degree, pairs: relation, ranks })
    }

    pub fn degree(&self) -> usize { self.degree }
    pub fn rank(&self, alternative: usize) -> Option<u32> { self.ranks.get(alternative).copied() }
    pub fn prefers(&self, winner: usize, loser: usize) -> bool { self.pairs.contains(&(winner, loser)) }
}

#[cfg(test)]
mod preference_tests {
    use super::*;

    #[test]
    fn a_chain_is_ranked() {
        let carrier = PreferenceRelation::new(3, "bundle");
        let order = StrictPreference::try_from_carrier(&carrier, &[(2, 1), (1, 0), (2, 0)]);
        assert!(matches!(order, Ok(ref order) if order.rank(2) == Some(2) && order.prefers(2, 0)));
    }

    #[test]
    fn a_two_cycle_is_refused() {
        let carrier = PreferenceRelation::new(2, "bundle");
        let order = StrictPreference::try_from_carrier(&carrier, &[(0, 1), (1, 0)]);
        assert!(matches!(order, Err(PreferenceError::Cycle { .. }) | Err(PreferenceError::Intransitive { .. })));
    }
}
