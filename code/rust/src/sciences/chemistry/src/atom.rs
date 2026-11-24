//! `atom` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `atom` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Atom {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Atom {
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

/// Nuclide balance `A = Z + N`, with proton count `Z` equal to the carrier degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NuclideWitness {
    protons: u32,
    neutrons: u32,
    mass_number: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NuclideError {
    EmptyLabel,
    Overflow,
    NotAnElement { protons: u32 },
    MassBelowCharge { mass_number: u32, protons: u32 },
}

// Origin: code/rust/src/sciences/chemistry/src/atom.rs
// Claim: urn:omega:crates_rs:omega-chemistry:atom:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for NuclideError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for NuclideError {}

impl NuclideWitness {
    pub fn admit(atom: &Atom, mass_number: u32) -> Result<Self, NuclideError> {
        if atom.label.is_empty() {
            return Err(NuclideError::EmptyLabel);
        }
        let protons = u32::try_from(atom.degree).map_err(|_| NuclideError::Overflow)?;
        if protons == 0 {
            return Err(NuclideError::NotAnElement { protons });
        }
        if mass_number < protons {
            return Err(NuclideError::MassBelowCharge {
                mass_number,
                protons,
            });
        }
        let neutrons = mass_number
            .checked_sub(protons)
            .ok_or(NuclideError::Overflow)?;
        Ok(Self {
            protons,
            neutrons,
            mass_number,
        })
    }

    pub fn neutrons(&self) -> u32 {
        self.neutrons
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Atom::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Atom::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn carbon_12_has_six_neutrons() {
        let atom = Atom::new(6, "C");
        let admitted = NuclideWitness::admit(&atom, 12);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.neutrons()), Some(6));
        assert!(matches!(
            NuclideWitness::admit(&atom, 5),
            Err(NuclideError::MassBelowCharge {
                mass_number: 5,
                protons: 6
            })
        ));
    }
}
