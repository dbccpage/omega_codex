//! Topological diagnostics on state space — canonical Tower address.
//!
//! ```text
//! l021: Topology
//!   ├── commutator_frobenius  — ‖[ρ,σ]‖_F (non-classicality)
//!   ├── collapse detection    — discontinuities in paths on D(H)
//!   └── path continuity       — topological properties of trajectories
//! ```
//!
//! Whether two successive states commute, whether a path is
//! continuous, whether a collapse occurred — these are **topological**
//! questions about the space of density matrices.

pub use crate::ascent::lambdas::l097::sbe::trajectory::{ReasoningTrajectory, TrajectoryAnalysis};
