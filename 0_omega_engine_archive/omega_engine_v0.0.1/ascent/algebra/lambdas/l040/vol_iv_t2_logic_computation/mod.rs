//! --- yaml
//! title: vol_iv_t2_logic_computation
//! file_name: vol_iv_t2_logic_computation/mod.rs
//! invariance_level: Tier 5
//! logic_system: Logic & Computation (Vol IV) -- Tier 2 Bounty Problems
//! substrate: Rust
//! status: Coal
//! version: 2
//! ---
//!
//! # Volume IV -- Logic & Computation (T2 Bounty Morphisms)
//!
//! ## Canonical delegates (DO NOT REIMPLEMENT):
//! - **P-IV-031 Landauer** -> `vol_iii_information_physics::landauer_bound` (canonical)
//! - **P-IV-054 Products/Coproducts** -> `l020::coproduct` (canonical)
//! - **P-IV-063 Euler characteristic** -> `l425_euler_stratum_invariance` (canonical)
//! - **P-IV-003 Godel numbering** -> already in `vol_iv_logic_computation` (T1 file)
//! - **P-IV-100 Grover** -> already in `vol_iv_logic_computation` (T1 file)
//!
//! ## Submodules:
//! - `recursion` - Primitive recursion, diagonal lemma, Tarski undefinability
//! - `decidability` - Halting, Rice, UTM, Y combinator, consistency hierarchy
//! - `reductions` - 3-SAT to CLIQUE, many-one reducibility
//! - `game_theory` - Nash equilibrium, ESS Hawk-Dove, Dijkstra, Master theorem
//! - `types_hott` - Curry-Howard, dependent types, h-levels, transport, fiber bundles
//! - `automata` - Rule 110, Wolfram hypergraph, quantum teleportation

pub mod automata;
pub mod decidability;
pub mod game_theory;
pub mod recursion;
pub mod reductions;
pub mod types_hott;

// Re-export all public items for backward compatibility
pub use automata::*;
pub use decidability::*;
pub use game_theory::*;
pub use recursion::*;
pub use reductions::*;
pub use types_hott::*;
