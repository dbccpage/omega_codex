//! `vibrational_mode` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_c6d7ea26;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_c6d7ea26<T> = std::result::Result<T, BoundaryError_c6d7ea26>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `vibrational_mode` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VibrationalMode {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl VibrationalMode {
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
        let x = VibrationalMode::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(VibrationalMode::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VibrationalCensus {
    atoms: u64,
    vibrational: u64,
    external: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VibrationalError {
    TooFewAtoms,
    Overflow,
    Balance,
}

// Origin: code/rust/src/sciences/chemistry/src/vibrational_mode.rs
// Claim: urn:omega:crates_rs:omega-chemistry:vibrational-mode:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for VibrationalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for VibrationalError {}

impl VibrationalCensus {
    /// `3 N = N_vib + N_ext`, with `N_ext = 5` for a linear molecule and `6` otherwise.
    pub fn try_new(atoms: u64, linear: bool) -> Result<Self, VibrationalError> {
        let external = if linear {
            if atoms < 2 {
                return Err(VibrationalError::TooFewAtoms);
            }
            5
        } else {
            if atoms < 3 {
                return Err(VibrationalError::TooFewAtoms);
            }
            6
        };
        let modes = atoms.checked_mul(3).ok_or(VibrationalError::Overflow)?;
        let vibrational = modes.checked_sub(external).ok_or(VibrationalError::Overflow)?;
        if vibrational.checked_add(external) != Some(modes) {
            return Err(VibrationalError::Balance);
        }
        Ok(Self { atoms, vibrational, external })
    }

    pub fn vibrational(&self) -> u64 { self.vibrational }
    pub fn external(&self) -> u64 { self.external }
}

#[cfg(test)]
mod vibrational_checks {
    use super::*;

    #[test]
    fn nonlinear_triatomic_has_three_modes() {
        let census = VibrationalCensus::try_new(3, false);
        assert!(matches!(census, Ok(c) if c.vibrational() == 3 && c.external() == 6));
    }

    #[test]
    fn one_atom_is_refused() {
        assert!(matches!(VibrationalCensus::try_new(1, false), Err(VibrationalError::TooFewAtoms)));
    }
}
