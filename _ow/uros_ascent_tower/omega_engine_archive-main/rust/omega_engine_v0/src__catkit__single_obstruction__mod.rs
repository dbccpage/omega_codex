//! --- yaml
//! title: Single Obstruction Theory
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/single_obstruction/mod.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Implementation of the Single Obstruction Theory.
//!
//! Provides the data structures representing nonlinear projection boundaries and
//! calculates the uniquely rigid $\ell^1$ coboundary norm defining the obstruction density.

pub mod norm;
pub mod density_scaling;
pub mod projection;
#[path = "universal_coefficient.rs"]
pub mod universal_coefficient;
#[path = "dsa_theorem.rs"]
pub mod dsa_theorem;
#[path = "grothendieck_pullback.rs"]
pub mod grothendieck_pullback;
#[path = "discrete_dynamics.rs"]
pub mod discrete_dynamics;
#[path = "4e_spectral.rs"]
pub mod spectral_4e;
