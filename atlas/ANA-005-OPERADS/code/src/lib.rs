//! Canonical Moscow Operads consolidation crate (`omega_moscow_operads`).
//!
//! Bridges the three operad strata in live World B Rust:
//! - Stratum 1: `omega_operad_canon` (`C_10`, `DdcOp`, `SUBCOLOUR_SCHEMAS`, `TermsFacet`)
//! - Stratum 2: `engine_operad_theory`, `omega_operads`, `omega_obstruction_transfer`
//! - Stratum 3: `pfp_operads`, `engine_symbol_host_runtime::{operad, operand}`
//! - `subcolours`: re-exported from `ana054_operads::subcolours` (`OP-18` `PortColour`,
//!   erasure, refinement, and 5-axis `LifecycleFacets`)
//! - `woland_swarm_operad`: 5-seat blind handoff, 7-stage/8-letter DDC trace,
//!   `SwarmSpecialization`, `SkillOperandV1`, `ImmuneScreenPort`, `BudgetLedgerState`,
//!   and `WolandOperadReceipt` (`AuthorityEffect: "None"`, `authorized_by: None`).
//! - `parity`: zero-float parity verification helpers against `parity_vectors.json`.

#![forbid(unsafe_code)]

pub mod parity;
pub mod woland_swarm_operad;

pub use ana054_operads;
pub use ana054_operads::subcolours;
pub use engine_operad_theory;
pub use engine_symbol_host_runtime;
pub use engine_symbol_host_runtime::{operad, operand};
pub use engine_types;
pub use engine_types::ddc_op::DdcOp;
pub use omega_obstruction_transfer;
pub use omega_operad_canon;
pub use omega_operads;
pub use pfp_operads;

pub use engine_operad_theory::{
    admit_colour, ColourCatalogRefusal, OEASWorkflowOperad, PlanarColoredOperad,
    SymmetricColoredOperad,
};
pub use engine_symbol_host_runtime::operad::{
    ColouredOperadPrompt, CongruenceIdeal, OperadTree, PromptColour,
};
pub use engine_symbol_host_runtime::operand::{
    select_operands_for_injection_checked, OperandFilterRefusal, OperandStatus, SkillOperandV1,
};
pub use omega_operad_canon::{OperadColour, TermsFacet, OPERAD_COLOURS, SUBCOLOUR_SCHEMAS};
pub use omega_operads::{OperationalWorkflowQuotient, WorkflowStageSpec};
pub use pfp_operads::families::immune_port::{
    ImmuneScreenDisposition, ImmuneScreenPort, ImmuneScreenRefusalV1, ImmuneScreenRequestV1,
    ImmuneScreenVerdictV1, LocalImmuneScreenPort,
};

pub use ana054_operads::subcolours::{
    check_exact_subcolour, check_facet_names, check_port_refines_base, check_tree_refines_coarse,
    erase, parse_port, parse_subcolour, refines, DeclarationFacet, ExecutorBindingFacet,
    LifecycleFacets, PortColour, SchemaBindingFacet, SubcolourError, SubcolourRefusalCode,
    ValidationFacet, FACET_NAMES, SETTLED_SUBCOLOURS,
};
pub use woland_swarm_operad::{
    BudgetLedgerState, ImmuneScreenAdapterVerdict, SeatId, SeatOutcome, SwarmSpecialization,
    SwarmStage, SwarmWing, WolandOperadReceipt, WolandSwarmError, WolandSwarmOperad,
    AUTHORITY_EFFECT_NONE, CANONICAL_DDC_LETTERS, SWARM_SEATS, SWARM_STAGES,
};
