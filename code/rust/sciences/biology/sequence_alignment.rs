//! `sequence_alignment` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_ba3de0a2;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_ba3de0a2<T> = std::result::Result<T, BoundaryError_ba3de0a2>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `sequence_alignment` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SequenceAlignment {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SequenceAlignment {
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
        let x = SequenceAlignment::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SequenceAlignment::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AlignmentCertificate {
    matches: u64,
    mismatches: u64,
    gaps_in_a: u64,
    gaps_in_b: u64,
    score: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AlignmentError {
    RanOut,
    NotEqual,
    NotDifferent,
    UnknownOp,
    Length,
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/sequence_alignment.rs
// Claim: urn:omega:crates_rs:omega-biology:sequence-alignment:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AlignmentError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AlignmentError {}

fn step_match_or_sub(
    op: u8,
    xa: u8,
    xb: u8,
    match_score: i64,
    mismatch_score: i64,
    matches: &mut u64,
    mismatches: &mut u64,
    score: &mut i64,
) -> Result<(), AlignmentError> {
    if op == b'M' {
        if xa != xb {
            return Err(AlignmentError::NotEqual);
        }
        *matches = matches.checked_add(1).ok_or(AlignmentError::Overflow)?;
        *score = score.checked_add(match_score).ok_or(AlignmentError::Overflow)?;
    } else {
        if xa == xb {
            return Err(AlignmentError::NotDifferent);
        }
        *mismatches = mismatches.checked_add(1).ok_or(AlignmentError::Overflow)?;
        *score = score.checked_add(mismatch_score).ok_or(AlignmentError::Overflow)?;
    }
    Ok(())
}

fn verify_used_lengths(
    i: usize,
    j: usize,
    a_len: usize,
    b_len: usize,
    matches: u64,
    mismatches: u64,
    gaps_in_a: u64,
    gaps_in_b: u64,
) -> Result<(), AlignmentError> {
    if i != a_len || j != b_len {
        return Err(AlignmentError::Length);
    }
    let aligned = matches.checked_add(mismatches).ok_or(AlignmentError::Overflow)?;
    let used_a = aligned.checked_add(gaps_in_b).ok_or(AlignmentError::Overflow)?;
    let used_b = aligned.checked_add(gaps_in_a).ok_or(AlignmentError::Overflow)?;
    if used_a != a_len as u64 || used_b != b_len as u64 {
        return Err(AlignmentError::Length);
    }
    Ok(())
}

impl AlignmentCertificate {
    /// `M` equal column, `X` substitution, `I` consumes only `b`, `D` consumes only `a`.
    pub fn certify(
        a: &[u8],
        b: &[u8],
        ops: &[u8],
        match_score: i64,
        mismatch_score: i64,
        gap_score: i64,
    ) -> Result<Self, AlignmentError> {
        let mut i = 0usize;
        let mut j = 0usize;
        let mut matches = 0u64;
        let mut mismatches = 0u64;
        let mut gaps_in_a = 0u64;
        let mut gaps_in_b = 0u64;
        let mut score = 0i64;
        for op in ops {
            match op {
                b'M' | b'X' => {
                    let xa = *a.get(i).ok_or(AlignmentError::RanOut)?;
                    let xb = *b.get(j).ok_or(AlignmentError::RanOut)?;
                    i = i.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    j = j.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    step_match_or_sub(
                        *op,
                        xa,
                        xb,
                        match_score,
                        mismatch_score,
                        &mut matches,
                        &mut mismatches,
                        &mut score,
                    )?;
                }
                b'D' => {
                    if a.get(i).is_none() {
                        return Err(AlignmentError::RanOut);
                    }
                    i = i.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    gaps_in_b = gaps_in_b.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    score = score.checked_add(gap_score).ok_or(AlignmentError::Overflow)?;
                }
                b'I' => {
                    if b.get(j).is_none() {
                        return Err(AlignmentError::RanOut);
                    }
                    j = j.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    gaps_in_a = gaps_in_a.checked_add(1).ok_or(AlignmentError::Overflow)?;
                    score = score.checked_add(gap_score).ok_or(AlignmentError::Overflow)?;
                }
                _ => return Err(AlignmentError::UnknownOp),
            }
        }
        verify_used_lengths(i, j, a.len(), b.len(), matches, mismatches, gaps_in_a, gaps_in_b)?;
        Ok(Self { matches, mismatches, gaps_in_a, gaps_in_b, score })
    }

    pub fn score(&self) -> i64 { self.score }
    pub fn matches(&self) -> u64 { self.matches }
}

#[cfg(test)]
mod alignment_certificate_checks {
    use super::*;

    #[test]
    fn match_then_deletion_scores_the_column_sum() {
        let cert = AlignmentCertificate::certify(b"AT", b"A", b"MD", 2, -1, -2);
        assert!(matches!(cert, Ok(c) if c.matches() == 1 && c.score() == 0));
    }

    #[test]
    fn false_match_is_refused() {
        assert!(matches!(
            AlignmentCertificate::certify(b"A", b"T", b"M", 1, -1, -1),
            Err(AlignmentError::NotEqual)
        ));
    }
}
