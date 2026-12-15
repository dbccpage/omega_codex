//! Research algebra boundary.
//!
//! These structures are experimental and NOT part of the canonical descent system.
//! They MUST NOT influence:
//! - Φ₁
//! - Ξ
//! - candidate acceptance
//! - search ranking

pub trait ResearchAlgebra {}

/// Marker for structures that are not validated by law_checker.
pub trait UnverifiedStructure {}

/// Marker for future integration candidates.
pub trait CandidateForIntegration {}
