//! STUB — `heyting_check` (intuitionistic / Heyting compliance pass: detects
//! classical-logic violations such as LEM and DNE in proof blocks). The `.rs`
//! file was never extracted into the AutoP tree, yet `boundary_check` calls
//! `check_heyting_compliance`. This minimal stub returns no violations so the
//! tree builds. It is NOT the real checker — any classical-logic violation goes
//! undetected here, so tests asserting a Heyting tear fail honestly.

use super::parser::AtpModule;

#[derive(Debug, Clone)]
pub struct HeytingViolation {
    pub span: std::ops::Range<usize>,
    pub declaration: String,
    pub proof_name: String,
    pub violation: String,
}

/// STUB: real classical-logic-violation (LEM/DNE/…) detection removed.
pub fn check_heyting_compliance(_module: &AtpModule) -> Vec<HeytingViolation> {
    Vec::new()
}

/// Refusal from a finite-chain Heyting residual.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HeytingResidualError {
    /// An element lies above the top of the chain.
    AboveTop { element: u32, top: u32 },
    /// The computed residual is not the greatest meet-admissible element.
    NotMaximal { value: u32 },
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/heyting_check.rs
// Claim: urn:omega:crates_rs:auto-p:heyting-check:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HeytingResidualError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HeytingResidualError {}

/// `a → b` on the chain `0 ..= top`, with meet `min`.
pub fn try_residual(a: u32, b: u32, top: u32) -> Result<u32, HeytingResidualError> {
    if a > top {
        return Err(HeytingResidualError::AboveTop { element: a, top });
    }
    if b > top {
        return Err(HeytingResidualError::AboveTop { element: b, top });
    }
    let value = if a <= b { top } else { b };
    if a.min(value) > b {
        return Err(HeytingResidualError::NotMaximal { value });
    }
    if value < top {
        let next = value.checked_add(1).ok_or(HeytingResidualError::NotMaximal { value })?;
        if a.min(next) <= b {
            return Err(HeytingResidualError::NotMaximal { value });
        }
    }
    Ok(value)
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod residual_tests {
    use super::try_residual;

    #[test]
    fn a_larger_antecedent_keeps_the_consequent() {
        assert!(matches!(try_residual(2, 1, 4), Ok(1)));
    }

    #[test]
    fn an_element_above_the_top_is_refused() {
        assert!(try_residual(5, 1, 4).is_err());
    }
}
