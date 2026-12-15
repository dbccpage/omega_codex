//! Substrate Architecture: Auto-Poietic Computational Self-Transcendence
//!
//! This module enables the Anomalon system to recognize when its current
//! computational substrate (Rust) is insufficient for expressing required
//! mathematical structures, and to design extensions or new substrates.
//!
//! # Module Structure
//!
//! - `type_system`: Type/Kind/Universe primitives for DSL design
//! - `effect_system`: Effect tracking infrastructure (IO, State, Sign)
//! - `graded_modal`: Quantitative type theory for resource tracking
//! - `expressibility`: Structure → Verdict analysis
//!
//! # The Auto-Poietic Loop
//!
//! ```text
//! Detect Limit → Design Extension → Implement → Expanded Substrate
//!      ^                                              │
//!      └──────────────────────────────────────────────┘
//! ```
//!
//! # Integration
//!
//! The substrate-architect agent uses these primitives to evaluate
//! mathematical structures and propose computational extensions.

pub mod type_system;
pub mod effect_system;
pub mod graded_modal;
pub mod expressibility;

pub use type_system::{Kind, TypeExpr, Universe};
pub use effect_system::{Effect, EffectRow};
pub use graded_modal::{Grade, GradedType, Parity};
pub use expressibility::{ExpressibilityVerdict, MathStructure, SubstrateProposal};
