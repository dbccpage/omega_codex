//! --- yaml
//! title: l451_cell_cycle_dynamics
//! lambda: L451
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Cell Cycle Dynamics
//! substrate: Rust
//! ---
//!
//! # L451 - Cell Cycle Dynamics & Checkpoint Logic
//!
//! ## Overview
//!
//! The cell cycle is a sequence of phases (G1 -> S -> G2 -> M) governed by
//! cyclin-CDK oscillators and guarded by bistable checkpoint switches.
//! This lambda models:
//!
//! 1. **Checkpoints as bistable switches** - Irreversible transitions modeled
//!    as saddle-node bifurcations with hysteresis
//! 2. **Cyclin-CDK oscillators** - Limit cycle dynamics with delayed negative
//!    feedback through APC/C-mediated cyclin destruction
//! 3. **Division regulation** - Growth control, contact inhibition, oncogenic
//!    transformation, and the Hayflick limit
//!
//! ## Categorical Structure
//!
//! The cell cycle forms a cyclic category C with:
//! - Objects: G1, S, G2, M (and G0 as terminal object)
//! - Morphisms: phase transitions f_{i->j} requiring checkpoint satisfaction
//! - Composition: f_{G2->M} . f_{S->G2} . f_{G1->S} = identity after division
//!
//! The checkpoint functor Check: C -> Bool is a presheaf assigning to each
//! phase the logical AND of its checkpoint conditions.
//!
//! ## Bounty Coverage
//!
//! | Concept | Categorical Object |
//! |---------|-------------------|
//! | Checkpoint satisfaction | Section of checkpoint presheaf |
//! | Cyclin oscillation | Limit cycle in phase space |
//! | Bistable switch | Hysteresis functor with threshold |
//! | Division decision | Terminal morphism to G0 or reset to G1 |
//! | Cancer | Checkpoint override = presheaf with trivial restriction |
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L082 (Sheaf Theory: cell state as sheaf section)
//! down -> L039 (Dynamical Systems: oscillators, bistable switches)
//! down -> L028 (Homological Algebra: chain complex of cycle phases)
//! peer -> L461 (Biological Cobordisms: division = cobordism)
//! peer -> L459 (Waddington: fate after division)
//! peer -> L450 (Metabolic Networks: metabolic checkpoints)
//! up   -> L113 (Neuroscience: neural cell cycle exit)
//! ```

pub mod checkpoint_logic;
pub mod cyclin_oscillations;
pub mod division_regulation;

pub use checkpoint_logic::*;
pub use cyclin_oscillations::*;
pub use division_regulation::*;
