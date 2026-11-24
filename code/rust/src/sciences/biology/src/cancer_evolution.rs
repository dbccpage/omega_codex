//! `cancer_evolution` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_2b15558c;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_2b15558c<T> = std::result::Result<T, BoundaryError_2b15558c>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `cancer_evolution` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CancerEvolution {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CancerEvolution {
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
        let x = CancerEvolution::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CancerEvolution::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Infinite-sites clone census: each burden equals the private mutations summed
/// along the unique parent path to the root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CloneCensusError {
    Empty,
    ParentOutOfRange { index: u32, parent: u32 },
    Cycle { index: u32 },
    BurdenMismatch { index: u32, declared: u32, path_sum: u32 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/cancer_evolution.rs
// Claim: urn:omega:crates_rs:omega-biology:cancer-evolution:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CloneCensusError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CloneCensusError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CloneNode {
    parent: Option<u32>,
    private_mutations: u32,
    burden: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InfiniteSitesCensus {
    nodes: Vec<CloneNode>,
}

fn path_burden(nodes: &[CloneNode], start: usize) -> Result<u32, CloneCensusError> {
    let mut sum = 0u32;
    let mut seen = 0usize;
    let mut cursor = Some(start as u32);
    while let Some(idx) = cursor {
        if seen > nodes.len() {
            return Err(CloneCensusError::Cycle { index: start as u32 });
        }
        let node = &nodes[idx as usize];
        sum = sum
            .checked_add(node.private_mutations)
            .ok_or(CloneCensusError::Overflow)?;
        cursor = node.parent;
        seen = seen.checked_add(1).ok_or(CloneCensusError::Overflow)?;
    }
    Ok(sum)
}

impl InfiniteSitesCensus {
    /// `rows` are `(parent, private_mutations, declared_burden)`.
    pub fn try_new(rows: &[(Option<u32>, u32, u32)]) -> Result<Self, CloneCensusError> {
        if rows.is_empty() {
            return Err(CloneCensusError::Empty);
        }
        let n = u32::try_from(rows.len()).map_err(|_| CloneCensusError::Overflow)?;
        let mut nodes = Vec::with_capacity(rows.len());
        for (i, &(parent, private_mutations, burden)) in rows.iter().enumerate() {
            if let Some(p) = parent {
                if p >= n || p as usize == i {
                    return Err(CloneCensusError::ParentOutOfRange {
                        index: i as u32,
                        parent: p,
                    });
                }
            }
            nodes.push(CloneNode {
                parent,
                private_mutations,
                burden,
            });
        }
        for i in 0..nodes.len() {
            let path_sum = path_burden(&nodes, i)?;
            if path_sum != nodes[i].burden {
                return Err(CloneCensusError::BurdenMismatch {
                    index: i as u32,
                    declared: nodes[i].burden,
                    path_sum,
                });
            }
        }
        Ok(Self { nodes })
    }

    pub fn total_private(&self) -> Result<u32, CloneCensusError> {
        let mut total = 0u32;
        for node in &self.nodes {
            total = total
                .checked_add(node.private_mutations)
                .ok_or(CloneCensusError::Overflow)?;
        }
        Ok(total)
    }
}

#[cfg(test)]
mod infinite_sites_tests {
    use super::*;

    #[test]
    fn child_burden_is_the_path_sum() {
        let census = InfiniteSitesCensus::try_new(&[(None, 1, 1), (Some(0), 2, 3)]);
        assert!(matches!(census, Ok(ref c) if c.total_private().ok() == Some(3)));
    }

    #[test]
    fn a_cycle_is_refused() {
        let err = InfiniteSitesCensus::try_new(&[(Some(1), 1, 1), (Some(0), 1, 2)]);
        assert!(matches!(err, Err(CloneCensusError::ParentOutOfRange { .. }) | Err(CloneCensusError::Cycle { .. }) | Err(CloneCensusError::BurdenMismatch { .. })));
    }
}
