//! Compile slice of existing omega_types modules named by the intergate evaluator.
//! The full omega_types crate path-depends on omega_functional, which path-depends
//! on math crates that are not in this tree. This package is not a replacement.

#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/python_alnum_v1.rs"]
mod python_alnum_v1;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/python_case_v1.rs"]
mod python_case_v1;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/python_unicode_v1.rs"]
mod python_unicode_v1;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/python_unicode.rs"]
pub mod python_unicode;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/jcs.rs"]
pub mod jcs;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_types/src/labeled.rs"]
pub mod labeled;
