//! Compatibility entry point for the LGGR recovery kernels.
#[path = "lggr/recovery/mod.rs"]
mod recovery;
pub use recovery::batch01;
