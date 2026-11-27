//! `orbital` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8faf11ff;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8faf11ff<T> = std::result::Result<T, BoundaryError_8faf11ff>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `orbital` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Orbital {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Orbital {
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
        let x = Orbital::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Orbital::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrbitalQuantumNumbers {
    n: u32,
    l: u32,
    m: i32,
    electrons: u32,
    shell_capacity: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrbitalError {
    Principal,
    Angular,
    Magnetic,
    Occupancy,
    Overflow,
    Capacity,
}

// Origin: code/rust/src/sciences/chemistry/src/orbital.rs
// Claim: urn:omega:crates_rs:omega-chemistry:orbital:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for OrbitalError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for OrbitalError {}

impl OrbitalQuantumNumbers {
    /// `n >= 1`, `l < n`, `|m| <= l`, at most two electrons, shell capacity `2 n^2`.
    pub fn try_new(n: u32, l: u32, m: i32, electrons: u32) -> Result<Self, OrbitalError> {
        if n == 0 {
            return Err(OrbitalError::Principal);
        }
        if l >= n {
            return Err(OrbitalError::Angular);
        }
        let abs_m = u32::try_from(m.unsigned_abs()).map_err(|_| OrbitalError::Magnetic)?;
        if abs_m > l {
            return Err(OrbitalError::Magnetic);
        }
        if electrons > 2 {
            return Err(OrbitalError::Occupancy);
        }
        let shell_capacity = n.checked_mul(n).ok_or(OrbitalError::Overflow)?.checked_mul(2).ok_or(OrbitalError::Overflow)?;
        if electrons > shell_capacity {
            return Err(OrbitalError::Capacity);
        }
        Ok(Self { n, l, m, electrons, shell_capacity })
    }

    pub fn shell_capacity(&self) -> u32 { self.shell_capacity }
}

#[cfg(test)]
mod orbital_checks {
    use super::*;

    #[test]
    fn two_p_electron_sits_in_an_eight_shell() {
        let orbital = OrbitalQuantumNumbers::try_new(2, 1, -1, 2);
        assert!(matches!(orbital, Ok(o) if o.shell_capacity() == 8));
    }

    #[test]
    fn angular_momentum_past_n_is_refused() {
        assert!(matches!(OrbitalQuantumNumbers::try_new(2, 2, 0, 1), Err(OrbitalError::Angular)));
    }
}
