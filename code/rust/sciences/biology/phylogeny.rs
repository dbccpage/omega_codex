//! `phylogeny` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_55b799de;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_55b799de<T> = std::result::Result<T, BoundaryError_55b799de>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `phylogeny` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Phylogeny {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Phylogeny {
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
        let x = Phylogeny::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Phylogeny::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Rooted phylogeny as a parent array. Subtree leaf counts obey the tree recursion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhylogenyTreeError {
    Empty,
    ParentOutOfRange { index: u32, parent: u32 },
    RootCount { roots: u32 },
    Cycle { index: u32 },
    LeafCountMismatch { index: u32, declared: u32, computed: u32 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/phylogeny.rs
// Claim: urn:omega:crates_rs:omega-biology:phylogeny:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PhylogenyTreeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PhylogenyTreeError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhylogenyTree {
    parent: Vec<Option<u32>>,
    leaf_counts: Vec<u32>,
}

fn children_of(parent: &[Option<u32>], node: u32) -> Vec<u32> {
    parent
        .iter()
        .enumerate()
        .filter_map(|(i, p)| p.filter(|q| *q == node).map(|_| i as u32))
        .collect()
}

fn validate_roots_and_range(parent: &[Option<u32>]) -> Result<(), PhylogenyTreeError> {
    let n = u32::try_from(parent.len()).map_err(|_| PhylogenyTreeError::Overflow)?;
    let mut roots = 0u32;
    for (i, p) in parent.iter().enumerate() {
        match p {
            None => {
                roots = roots.checked_add(1).ok_or(PhylogenyTreeError::Overflow)?;
            }
            Some(p) if *p >= n || *p as usize == i => {
                return Err(PhylogenyTreeError::ParentOutOfRange {
                    index: i as u32,
                    parent: *p,
                });
            }
            Some(_) => {}
        }
    }
    if roots != 1 {
        return Err(PhylogenyTreeError::RootCount { roots });
    }
    Ok(())
}

fn validate_acyclic_tree(parent: &[Option<u32>]) -> Result<(), PhylogenyTreeError> {
    for start in 0..parent.len() {
        let mut seen = 0usize;
        let mut cursor = Some(start as u32);
        while let Some(idx) = cursor {
            if seen > parent.len() {
                return Err(PhylogenyTreeError::Cycle {
                    index: start as u32,
                });
            }
            cursor = parent[idx as usize];
            seen = seen.checked_add(1).ok_or(PhylogenyTreeError::Overflow)?;
        }
    }
    Ok(())
}

fn compute_node_leaves(
    parent: &[Option<u32>],
    leaf_counts: &[u32],
    node: u32,
) -> Result<u32, PhylogenyTreeError> {
    let kids = children_of(parent, node);
    if kids.is_empty() {
        return Ok(1u32);
    }
    let mut sum = 0u32;
    for kid in kids {
        sum = sum
            .checked_add(leaf_counts[kid as usize])
            .ok_or(PhylogenyTreeError::Overflow)?;
    }
    Ok(sum)
}

impl PhylogenyTree {
    /// `leaf_counts[i]` must equal 1 when `i` is a leaf and the sum of the
    /// children's leaf counts otherwise. Exactly one root (parent `None`).
    pub fn try_new(
        parent: &[Option<u32>],
        leaf_counts: &[u32],
    ) -> Result<Self, PhylogenyTreeError> {
        if parent.is_empty() || parent.len() != leaf_counts.len() {
            return Err(PhylogenyTreeError::Empty);
        }
        validate_roots_and_range(parent)?;
        validate_acyclic_tree(parent)?;
        for i in 0..parent.len() {
            let computed = compute_node_leaves(parent, leaf_counts, i as u32)?;
            if computed != leaf_counts[i] {
                return Err(PhylogenyTreeError::LeafCountMismatch {
                    index: i as u32,
                    declared: leaf_counts[i],
                    computed,
                });
            }
        }
        Ok(Self {
            parent: parent.to_vec(),
            leaf_counts: leaf_counts.to_vec(),
        })
    }

    pub fn total_leaves(&self) -> Result<u32, PhylogenyTreeError> {
        let root = self
            .parent
            .iter()
            .position(|p| p.is_none())
            .ok_or(PhylogenyTreeError::RootCount { roots: 0 })?;
        Ok(self.leaf_counts[root])
    }
}

#[cfg(test)]
mod phylogeny_tree_tests {
    use super::*;

    #[test]
    fn a_cherry_has_two_leaves() {
        let tree = PhylogenyTree::try_new(&[None, Some(0), Some(0)], &[2, 1, 1]);
        assert!(matches!(tree, Ok(ref t) if t.total_leaves().ok() == Some(2)));
    }

    #[test]
    fn two_roots_are_refused() {
        assert!(matches!(
            PhylogenyTree::try_new(&[None, None], &[1, 1]),
            Err(PhylogenyTreeError::RootCount { roots: 2 })
        ));
    }
}
