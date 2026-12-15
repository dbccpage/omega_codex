//! --- yaml
//! title: vol_iv_t3_logic_computation
//! file_name: vol_iv_t3_logic_computation/mod.rs
//! invariance_level: Tier 6
//! logic_system: Logic & Computation (Vol IV) -- Tier 3 Bounty Problems
//! substrate: Rust
//! status: Coal
//! version: 2
//! ---
//!
//! # Volume IV -- Logic & Computation (T3 Bounty Morphisms)
//!
//! ## Canonical delegates:
//! - **Monadicity** -> `l247::monadicity` (Beck's theorem)
//! - **Coherence** -> `l101::coherence_verifier` (Mac Lane pentagon)
//! - **Homological algebra** -> `l028::coboundary` (chain complexes)
//! - **Topos** -> `l071::topos` (Omega, subobject classifier)
//!
//! ## Submodules:
//! - `incompleteness` - Godel I/II, Lob's theorem, GL axioms
//! - `category` - Adjunctions, monads, Yoneda lemma
//! - `homology` - Surface homology, de Rham, LES
//! - `homotopy` - Hopf fibration, identity types, HITs, path induction
//! - `computation` - Cook-Levin, PH, QBF, minimax, Shor, constructor theory
//! - `neuroscience` - BDNF, autonomic, circadian, memory (Bounties 197-210)
//! - `applied` - Hash, fluid, QEC, AGI, BFT (Bounties 239-247)

pub mod applied;
pub mod category;
pub mod computation;
pub mod homology;
pub mod homotopy;
pub mod incompleteness;
pub mod neuroscience;

// Re-export all public items for backward compatibility
pub use applied::*;
pub use category::*;
pub use computation::*;
pub use homology::*;
pub use homotopy::*;
pub use incompleteness::*;
pub use neuroscience::*;
