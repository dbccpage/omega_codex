//! Kernel test target for spine rung module `src/spine/information/`: compiles each mirror file again
//! inside this test crate so its unit tests run as the [[test]] target `spine_information`, which
//! DAG nodes can name in `artifacts.rust_checks`. Finite checks on bounded instances, not proofs;
//! each file's own header states its DAG ids, Lean statements and bounds.

#![allow(dead_code, unused_imports)]

// Crate-root names that some mirror files reach through `crate::`.
pub use omega_codex_kernels::{gcd_u128, ExactRat};
pub use omega_codex_kernels::spine;

#[path = "../../src/spine/information"]
mod information {
pub mod probe_acquisition;
pub mod binary_coding;
pub mod circuit_counting;
pub mod side_record_minimum;
pub mod discrete_fisher;
pub mod counting_account;
pub mod recovery_two_moves;
pub mod pair_scalars;
pub mod source_coding;
pub mod decoder_minimax;
pub mod adaptive_query_budget;
pub mod phase_multiplicity;
pub mod representative_calibration;
pub mod report_grounded_improvement;
pub mod family_knowledge;
pub mod observer_coverage;
pub mod adjoint_probing;
pub mod change_cost;
pub mod triangle_blindness;
pub mod record_and_fill_cost;
pub mod functional_classification;
/// DER-52 reuses the spine::information::local_observation mirror.
pub mod local_observation;
pub mod action_and_path_cost;
pub mod accountability;
pub mod detector_and_determination;
pub mod window_capacity;
pub mod lggr_five_trace;
}

#[path = "../../src/spine/information/lggr_kernel_composition.rs"]
mod lggr_kernel_composition;

#[path = "../../src/spine/information/lggr_evaluator_residual.rs"]
mod lggr_evaluator_residual;

#[path = "../../src/spine/information/lggr_full_residual.rs"]
mod lggr_full_residual;

#[path = "../../src/spine/information/lggr_cancellation.rs"]
mod lggr_cancellation;

#[path = "../../src/spine/information/lggr_metric_definitions.rs"]
mod lggr_metric_definitions;

#[path = "../../src/spine/information/lggr_count_gap.rs"]
mod lggr_count_gap;

#[path = "../../src/spine/information/lggr_local_dashboard.rs"]
mod lggr_local_dashboard;

#[path = "../../src/spine/information/lggr_local_quotient.rs"]
mod lggr_local_quotient;

#[path = "../../src/spine/information/lggr_normal_forms.rs"]
mod lggr_normal_forms;

#[path = "../../src/spine/information/lggr_zero_gate.rs"]
mod lggr_zero_gate;

#[path = "../../src/spine/information/lggr_decomposition.rs"]
mod lggr_decomposition;

#[path = "../../src/spine/information/lggr_signed_balance.rs"]
mod lggr_signed_balance;

#[path = "../../src/spine/information/lggr_two_rate_dashboard.rs"]
mod lggr_two_rate_dashboard;

#[path = "../../src/spine/information/lggr_defect_moments.rs"]
mod lggr_defect_moments;

#[path = "../../src/spine/information/lggr_ngd_exposure.rs"]
mod lggr_ngd_exposure;

#[path = "../../src/spine/information/lggr_diagnostic_quotient.rs"]
mod lggr_diagnostic_quotient;

#[path = "../../src/spine/information/lggr_packet_insufficiency.rs"]
mod lggr_packet_insufficiency;

#[path = "../../src/spine/information/lggr_one_bit_reconstruction.rs"]
mod lggr_one_bit_reconstruction;

#[path = "../../src/spine/information/lggr_defect_kind.rs"]
mod lggr_defect_kind;

#[path = "../../src/spine/information/lggr_bool_key.rs"]
mod lggr_bool_key;

#[path = "../../src/spine/information/lggr_carrier_kernel.rs"]
mod lggr_carrier_kernel;

#[path = "../../src/spine/information/lggr_global_failure.rs"]
mod lggr_global_failure;

#[path = "../../src/spine/information/ordered_field_calculus.rs"]
mod ordered_field_calculus;

#[path = "../../src/spine/information/cech_to_holonomy_bridge.rs"]
mod cech_to_holonomy_bridge;

#[path = "../../src/spine/information/dyadic_encounter_handover.rs"]
mod dyadic_encounter_handover;

#[path = "../../src/spine/information/regge_renormalization_gate.rs"]
mod regge_renormalization_gate;

mod universal_retention;
