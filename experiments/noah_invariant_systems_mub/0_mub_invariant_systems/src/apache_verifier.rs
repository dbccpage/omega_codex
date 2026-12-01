//! Apache-derived verifier lane.
//!
//! This lane contains the Rust verifier surfaces that are derived from the
//! Apache-2.0 MUB(6) artifact bundle. Omega-native carrier declarations live in
//! the separate `omega_mub` crate (`omega_mub::omega_native`) and must not depend
//! on construction internals from this lane.

pub const LANE_NAME: &str = "apache-derived-mub6-verifier";
pub const PROVENANCE: &str =
    "Derived from the Apache-2.0 public-export MUB(6) verifier bundle; Q/PSD artifacts are loaded, never rebuilt.";
pub const SCOPE_BOUNDARY: &str =
    "Pinned canonical d=6 wall only; not a full MUB(6), MUB(10), or general MUB(n) theorem.";

pub use crate::wall::attainment::{verify_attainment, Attainment};
pub use crate::wall::certificate::{verify_global_certificate, Verdict};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ApacheVerifierLane;

impl ApacheVerifierLane {
    pub fn name() -> &'static str {
        LANE_NAME
    }

    pub fn provenance() -> &'static str {
        PROVENANCE
    }

    pub fn scope_boundary() -> &'static str {
        SCOPE_BOUNDARY
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lane_boundary_is_pinned_not_general() {
        assert!(ApacheVerifierLane::scope_boundary().contains("Pinned canonical d=6"));
        assert!(ApacheVerifierLane::scope_boundary().contains("not a full MUB(6)"));
    }
}
