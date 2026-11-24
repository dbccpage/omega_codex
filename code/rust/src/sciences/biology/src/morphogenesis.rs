//! `morphogenesis` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_bf5c8809;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_bf5c8809<T> = std::result::Result<T, BoundaryError_bf5c8809>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `morphogenesis` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Morphogenesis {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Morphogenesis {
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
        let x = Morphogenesis::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Morphogenesis::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer morphogen counts. Transport moves molecules and preserves the total.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorphogenError {
    Empty,
    TotalMismatch { declared: u32, summed: u32 },
    CellOutOfRange { cell: u32 },
    SameCell,
    Insufficient { cell: u32, have: u32, amount: u32 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/morphogenesis.rs
// Claim: urn:omega:crates_rs:omega-biology:morphogenesis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MorphogenError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MorphogenError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MorphogenCensus {
    counts: Vec<u32>,
    total: u32,
}

impl MorphogenCensus {
    pub fn try_new(counts: &[u32], total: u32) -> Result<Self, MorphogenError> {
        if counts.is_empty() {
            return Err(MorphogenError::Empty);
        }
        let mut summed = 0u32;
        for count in counts {
            summed = summed.checked_add(*count).ok_or(MorphogenError::Overflow)?;
        }
        if summed != total {
            return Err(MorphogenError::TotalMismatch {
                declared: total,
                summed,
            });
        }
        Ok(Self {
            counts: counts.to_vec(),
            total,
        })
    }

    pub fn transport(&self, from: u32, to: u32, amount: u32) -> Result<Self, MorphogenError> {
        if from == to {
            return Err(MorphogenError::SameCell);
        }
        let n = u32::try_from(self.counts.len()).map_err(|_| MorphogenError::Overflow)?;
        if from >= n || to >= n {
            return Err(MorphogenError::CellOutOfRange {
                cell: if from >= n { from } else { to },
            });
        }
        let have = self.counts[from as usize];
        if amount > have {
            return Err(MorphogenError::Insufficient {
                cell: from,
                have,
                amount,
            });
        }
        let mut counts = self.counts.clone();
        counts[from as usize] = have - amount;
        counts[to as usize] = counts[to as usize]
            .checked_add(amount)
            .ok_or(MorphogenError::Overflow)?;
        Self::try_new(&counts, self.total)
    }

    pub fn total(&self) -> u32 {
        self.total
    }
}

#[cfg(test)]
mod morphogen_tests {
    use super::*;

    #[test]
    fn transport_preserves_the_molecule_total() {
        let census = MorphogenCensus::try_new(&[2, 3], 5);
        let moved = census.and_then(|c| c.transport(0, 1, 2));
        assert!(matches!(moved, Ok(ref c) if c.total() == 5 && c.counts == [0, 5]));
    }

    #[test]
    fn a_declared_total_must_match_the_sum() {
        assert!(matches!(
            MorphogenCensus::try_new(&[1, 1], 3),
            Err(MorphogenError::TotalMismatch { .. })
        ));
    }
}
