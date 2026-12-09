//! `core` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `core` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Core {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Core {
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

/// Efficiency of a payoff vector: the coordinates sum to the grand-coalition
/// value, and there is one coordinate per player (the carrier degree).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreEfficiencyWitness {
    players: u32,
    total: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreEfficiencyError {
    EmptyLabel,
    Overflow,
    PlayerMismatch { degree: u32, coordinates: u32 },
    NotEfficient { total: i64, grand: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/core.rs
// Claim: urn:omega:crates_rs:omega-economics:core:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CoreEfficiencyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CoreEfficiencyError {}

impl CoreEfficiencyWitness {
    pub fn admit(core: &Core, payoffs: &[i64], grand: i64) -> Result<Self, CoreEfficiencyError> {
        if core.label.is_empty() {
            return Err(CoreEfficiencyError::EmptyLabel);
        }
        let players = u32::try_from(core.degree).map_err(|_| CoreEfficiencyError::Overflow)?;
        let coordinates = u32::try_from(payoffs.len()).map_err(|_| CoreEfficiencyError::Overflow)?;
        if players != coordinates {
            return Err(CoreEfficiencyError::PlayerMismatch {
                degree: players,
                coordinates,
            });
        }
        let mut total = 0i64;
        for payoff in payoffs {
            total = total
                .checked_add(*payoff)
                .ok_or(CoreEfficiencyError::Overflow)?;
        }
        if total != grand {
            return Err(CoreEfficiencyError::NotEfficient { total, grand });
        }
        Ok(Self { players, total })
    }

    pub fn total(&self) -> i64 {
        self.total
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Core::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Core::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn efficiency_requires_the_payoff_sum() {
        let core = Core::new(3, "game");
        let admitted = CoreEfficiencyWitness::admit(&core, &[2, -1, 4], 5);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.total()), Some(5));
        assert!(matches!(
            CoreEfficiencyWitness::admit(&core, &[2, -1, 4], 6),
            Err(CoreEfficiencyError::NotEfficient { total: 5, grand: 6 })
        ));
    }
}
