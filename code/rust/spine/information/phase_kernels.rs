//! Milestone 5, Dynamics (DER-11500..11508). Phase kernels on `Z/N`: `K(x, y) = z^(c(y - x))`
//! with `z` of exact order `M`, decided exactly in `Z[z]` (characteristic zero). Integers only.
//!
//! Lean modules mirrored (`lean4/PhaseKernels/`): `QuadraticMassKeeping` (DER-11500),
//! `GaussNorm` (DER-11501), `QuadraticCycle` (DER-11502), `RootOrderForced` (DER-11503),
//! `HbarTurnQuantum` (DER-11504), `PlaceCostP5` (DER-11505), `SiteCost` (DER-11506),
//! `CayleyStep` (DER-11507, over `Z[i]`), `TransferSums` (DER-11508, integer matrices).
//!
//! Legacy source: the phase-kernels swarm of 2026-11-17 (PR #293, evidence formerly under
//! `dag/derivations/10_finite_qm_core/phase_kernels_swarm/`): the standalone test files were
//! split into these decision procedures and the checks in `checks_g07/tests/`, with the same
//! cases and expected values.
//!
//! Each submodule holds the finite decision procedures for one node. The Lean module proves
//! the statement for all sizes on its terms; these procedures replay it on the sizes named in
//! the tests (`checks_g07/tests/test_<module>.rs`) and run the negative controls.

pub mod ring;

pub mod quadratic_mass_keeping;

pub mod gauss_norm;

pub mod finite_field_gauss_norm;

pub mod quadratic_cycle;

pub mod root_order_forced;

pub mod hbar_turn_quantum;

pub mod place_cost_p5;
pub mod place_orbits;

pub mod site_cost;

pub mod cayley_step;

pub mod transfer_sums;

pub mod root_order_all_moduli;

pub mod place_quadratic_calculus;

pub mod destination_cost;

pub mod qi_matrix_cayley;

pub mod classical_branch_residual;
