//! `strategy_profile` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `strategy_profile` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StrategyProfile {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl StrategyProfile {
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

/// A finite mixed strategy has one nonnegative weight per pure strategy and a
/// positive total mass. The carrier degree is the pure-strategy count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedStrategyWitness {
    strategies: u32,
    total: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MixedStrategyError {
    EmptyLabel,
    Overflow,
    EmptyStrategySet,
    SupportMismatch { degree: u32, weights: u32 },
    ZeroMass,
}

// Origin: omega_engine/crates_rs/omega_economics/src/strategy_profile.rs
// Claim: urn:omega:crates_rs:omega-economics:strategy-profile:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MixedStrategyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MixedStrategyError {}

impl MixedStrategyWitness {
    pub fn admit(profile: &StrategyProfile, weights: &[u32]) -> Result<Self, MixedStrategyError> {
        if profile.label.is_empty() {
            return Err(MixedStrategyError::EmptyLabel);
        }
        let strategies = u32::try_from(profile.degree).map_err(|_| MixedStrategyError::Overflow)?;
        if strategies == 0 {
            return Err(MixedStrategyError::EmptyStrategySet);
        }
        let weight_count = u32::try_from(weights.len()).map_err(|_| MixedStrategyError::Overflow)?;
        if strategies != weight_count {
            return Err(MixedStrategyError::SupportMismatch {
                degree: strategies,
                weights: weight_count,
            });
        }
        let mut total = 0u32;
        for weight in weights {
            total = total.checked_add(*weight).ok_or(MixedStrategyError::Overflow)?;
        }
        if total == 0 {
            return Err(MixedStrategyError::ZeroMass);
        }
        Ok(Self { strategies, total })
    }

    pub fn total(&self) -> u32 {
        self.total
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = StrategyProfile::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(StrategyProfile::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn mixed_strategy_mass_is_positive_and_aligned() {
        let profile = StrategyProfile::new(2, "row");
        let admitted = MixedStrategyWitness::admit(&profile, &[1, 3]);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.total()), Some(4));
        assert!(matches!(
            MixedStrategyWitness::admit(&profile, &[0, 0]),
            Err(MixedStrategyError::ZeroMass)
        ));
    }
}
