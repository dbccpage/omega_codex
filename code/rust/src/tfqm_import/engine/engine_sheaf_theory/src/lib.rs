//! `engine_sheaf_theory` — Sheaf theory, Alexandrov poset topology, Čech cohomology, Grothendieck sites, and stacks.
//!
//! **Domain:** Mathematics / Sheaf Theory / Categorical Topology.
//! **AuthorityEffect:** None. Not PROVED; not GlobalGreen.
//!
//! Implements:
//! - 12 Governance Contracts under `code/rust/src/engine/engine_contracts/corpus/.../sheaf_theory/`
//! - 25 Sheaf Theory Primitives (SH-01 through SH-25)


#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_95871b88;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_95871b88<T> = std::result::Result<T, BoundaryError_95871b88>;
pub mod cech;
pub mod empirical_presheaf;
pub mod epistemic_observer;
pub mod exact_sequence;
pub mod finite_report_gluing;
pub mod functors;
pub mod open_set;
pub mod presheaf;
pub mod sheaf;
pub mod sheafification;
pub mod site;
pub mod stack;
pub mod stalk;
pub mod structure_sheaf;
pub mod torsor;

pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; finite simplicial sheaf theory.";

pub use cech::{
    cech_coboundary_rational, compute_cech_h0, compute_cech_h1_obstruction, CechCochain,
    CechH1Result,
};
pub use exact_sequence::{
    connecting_homomorphism_delta_star, is_flasque_sheaf, ConnectingHomomorphismResult,
    LocalToGlobalSpectralSequencePage, PartitionOfUnity,
};
pub use functors::{pullback_presheaf, pushforward_sheaf};
pub use open_set::{Cover, OpenSet, PosetTopology};
pub use presheaf::{presheaf_kernel, Presheaf, PresheafError, PresheafMorphism};
pub use sheaf::{
    check_separated, check_sheaf_condition, compute_equalizer_kernel,
    compute_equalizer_kernel_including_empty_overlaps, SheafConditionResult,
};
pub use sheafification::{
    make_constant_presheaf, make_skyscraper_sheaf, plus_construction, sheafify,
};
pub use site::{validate_sheaf_on_site, GrothendieckSite};
pub use stack::{
    CharacterStack, DerivedScheme, DerivedStack, HigherStack, Hypercover, Stack, StackyGroupoid,
};
pub use stalk::{compute_stalk, Germ};
pub use structure_sheaf::StructureSheaf;
pub use torsor::PrincipalBundleZ2;

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_authority_fence() {
        assert!(AUTHORITY_FENCE.contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TriangleCechSquare { defect: i64 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CechSquareError { Overflow, Square }

// Origin: code/rust/src/engine/engine_sheaf_theory/src/lib.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CechSquareError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CechSquareError {}

impl TriangleCechSquare {
    /// On a 3-set, `(delta a)(012) = a12 - a02 + a01` vanishes for `a = delta s`.
    pub fn try_from_vertices(s0: i64, s1: i64, s2: i64) -> Result<Self, CechSquareError> {
        let a01 = s1.checked_sub(s0).ok_or(CechSquareError::Overflow)?;
        let a02 = s2.checked_sub(s0).ok_or(CechSquareError::Overflow)?;
        let a12 = s2.checked_sub(s1).ok_or(CechSquareError::Overflow)?;
        let defect = a12.checked_sub(a02).ok_or(CechSquareError::Overflow)?.checked_add(a01).ok_or(CechSquareError::Overflow)?;
        if defect != 0 {
            return Err(CechSquareError::Square);
        }
        Ok(Self { defect })
    }

    pub fn defect(&self) -> i64 { self.defect }
}

#[cfg(test)]
mod cech_square_checks {
    use super::*;

    #[test]
    fn vertex_values_one_four_nine_have_defect_zero() {
        let square = TriangleCechSquare::try_from_vertices(1, 4, 9);
        assert!(matches!(square, Ok(s) if s.defect() == 0));
    }

    #[test]
    fn subtraction_overflow_is_refused() {
        assert!(matches!(TriangleCechSquare::try_from_vertices(i64::MAX, i64::MIN, 0), Err(CechSquareError::Overflow)));
    }
}
