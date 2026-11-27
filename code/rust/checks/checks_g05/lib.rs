//! Repository checks ported from the root Python scripts (group 05).
//!
//! Each former `scripts/<name>.py` is a module here with a `main(args) -> i32`
//! entry point and a thin binary `src/bin/<name>.rs`. The statements checked are
//! the ones each module's own doc comment lists; nothing more is claimed.

pub mod cycle_balance_phi1;
pub mod jsonw;
pub mod jsonx;

#[cfg(feature = "grp_a")]
pub mod snf_certificates;
#[cfg(feature = "grp_a")]
pub mod tsirelson_sos;

#[cfg(feature = "grp_b")]
pub mod car_jordan_wigner;
#[cfg(feature = "grp_b")]
pub mod drop_one_imports;
#[cfg(feature = "grp_b")]
pub mod no_cloning_storage;

#[cfg(feature = "grp_c")]
pub mod l1_cochain_classifier;
#[cfg(feature = "grp_c")]
pub mod relative_holonomy_bridge;
#[cfg(feature = "grp_c")]
pub mod relative_phase_witness;
#[cfg(feature = "grp_c")]
pub mod sharp_observer_census;

#[cfg(feature = "grp_d")]
pub mod audit_wdp_derivation_papers;
#[cfg(feature = "grp_d")]
pub mod claim_scope_receipts;
#[cfg(feature = "grp_d")]
pub mod test_gap_catalog;

/// Command-line arguments after the program name.
pub fn cli_args() -> Vec<String> {
    std::env::args().skip(1).collect()
}
