//! `developmental_biology` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_92948e99;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_92948e99<T> = std::result::Result<T, BoundaryError_92948e99>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `developmental_biology` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DevelopmentalBiology {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DevelopmentalBiology {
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
        let x = DevelopmentalBiology::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DevelopmentalBiology::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FateConservationError {
    Shape,
    ZeroCount { node: usize },
    Index { index: usize, degree: usize },
    NotOneRoot,
    CycleOrSkip { node: usize },
    Conservation { node: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/developmental_biology.rs
// Claim: urn:omega:crates_rs:omega-biology:developmental-biology:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FateConservationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FateConservationError {}

/// Cell-count conservation for a fate tree whose node count is the carrier degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FateConservation {
    degree: usize,
    counts: Vec<u64>,
    parent_of: Vec<Option<usize>>,
}

fn validate_parent_indices(
    degree: usize,
    parent_of: &[Option<usize>],
) -> Result<(), FateConservationError> {
    let roots = parent_of.iter().filter(|parent| parent.is_none()).count();
    if roots != 1 {
        return Err(FateConservationError::NotOneRoot);
    }
    for (node, parent) in parent_of.iter().enumerate() {
        if let Some(parent) = parent {
            if *parent >= degree || *parent == node {
                return Err(FateConservationError::Index { index: *parent, degree });
            }
        }
    }
    Ok(())
}

fn validate_acyclic_parents(
    degree: usize,
    parent_of: &[Option<usize>],
) -> Result<(), FateConservationError> {
    for node in 0..degree {
        let mut cursor = node;
        for _ in 0..=degree {
            match parent_of.get(cursor).copied().ok_or(FateConservationError::Shape)? {
                None => {
                    cursor = usize::MAX;
                    break;
                }
                Some(parent) => cursor = parent,
            }
        }
        if cursor != usize::MAX {
            return Err(FateConservationError::CycleOrSkip { node });
        }
    }
    Ok(())
}

fn validate_node_conservation(
    node: usize,
    counts: &[u64],
    parent_of: &[Option<usize>],
) -> Result<(), FateConservationError> {
    let mut child_sum = 0u64;
    let mut children = 0usize;
    for (child, parent) in parent_of.iter().enumerate() {
        if *parent == Some(node) {
            children += 1;
            let child_count = counts.get(child).copied().ok_or(FateConservationError::Shape)?;
            child_sum = child_sum.checked_add(child_count).ok_or(FateConservationError::Overflow)?;
        }
    }
    let node_count = counts.get(node).copied().ok_or(FateConservationError::Shape)?;
    if children > 0 && child_sum != node_count {
        return Err(FateConservationError::Conservation { node });
    }
    Ok(())
}

impl FateConservation {
    pub fn try_from_carrier(
        carrier: &DevelopmentalBiology,
        counts: Vec<u64>,
        parent_of: Vec<Option<usize>>,
    ) -> Result<Self, FateConservationError> {
        let degree = carrier.degree;
        if degree == 0 || counts.len() != degree || parent_of.len() != degree {
            return Err(FateConservationError::Shape);
        }
        for (node, count) in counts.iter().copied().enumerate() {
            if count == 0 {
                return Err(FateConservationError::ZeroCount { node });
            }
        }
        validate_parent_indices(degree, &parent_of)?;
        validate_acyclic_parents(degree, &parent_of)?;
        for node in 0..degree {
            validate_node_conservation(node, &counts, &parent_of)?;
        }
        Ok(Self { degree, counts, parent_of })
    }

    pub fn degree(&self) -> usize { self.degree }
    pub fn count(&self, node: usize) -> Option<u64> { self.counts.get(node).copied() }
    pub fn root(&self) -> Option<usize> { self.parent_of.iter().position(|parent| parent.is_none()) }
}

#[cfg(test)]
mod fate_conservation_tests {
    use super::*;

    #[test]
    fn split_conserves_counts() {
        let carrier = DevelopmentalBiology::new(3, "fate");
        let witness = FateConservation::try_from_carrier(&carrier, vec![4, 1, 3], vec![None, Some(0), Some(0)]);
        assert!(matches!(witness, Ok(ref w) if w.root() == Some(0) && w.count(0) == Some(4)));
    }

    #[test]
    fn split_rejects_leaking_counts() {
        let carrier = DevelopmentalBiology::new(3, "fate");
        let witness = FateConservation::try_from_carrier(&carrier, vec![4, 1, 1], vec![None, Some(0), Some(0)]);
        assert!(matches!(witness, Err(FateConservationError::Conservation { node: 0 })));
    }
}
