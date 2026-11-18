//! Repository checks ported from the root Python scripts (group 07).
//!
//! One module per former `scripts/<name>.py`; the binary of the same name calls the
//! module's `main`. `pyjson` writes JSON in the layout the Python scripts printed.

pub mod pyjson;

#[cfg(feature = "grp_a")]
pub mod check_cayley_menger_volume;
#[cfg(feature = "grp_a")]
pub mod check_environment_axiom_census;
#[cfg(feature = "grp_a")]
pub mod check_identification_undo_census;
#[cfg(feature = "grp_a")]
pub mod check_probe_acquisition_census;

#[cfg(feature = "grp_b")]
pub mod check_certificate_refusal;
#[cfg(feature = "grp_b")]
pub mod check_complexity_small_instances;
#[cfg(feature = "grp_b")]
pub mod check_fixed_basis_fit;
#[cfg(feature = "grp_b")]
pub mod check_leibnizian_graph;
#[cfg(feature = "grp_b")]
pub mod check_record_reading_lift;
#[cfg(feature = "grp_b")]
pub mod check_spanning_forest_phi1;

#[cfg(feature = "grp_c")]
pub mod check_admission_replay;
#[cfg(feature = "grp_c")]
pub mod check_discrete_fisher;
#[cfg(feature = "grp_c")]
pub mod run_maps_test;
#[cfg(feature = "grp_c")]
pub mod check_minimum_hitting_set_retraction;
#[cfg(feature = "grp_c")]
pub mod check_orbit_periodicity_census;
#[cfg(feature = "grp_c")]
pub mod check_pointing_floor;
#[cfg(feature = "grp_c")]
pub mod check_source_coding;
#[cfg(feature = "grp_c")]
pub mod check_succession_naturals;

#[cfg(feature = "grp_d")]
pub mod lean_mutation;

#[cfg(feature = "grp_e")]
pub mod gated_execution;
#[cfg(feature = "grp_e")]
pub mod select_checks;

pub mod lggr_collision;
