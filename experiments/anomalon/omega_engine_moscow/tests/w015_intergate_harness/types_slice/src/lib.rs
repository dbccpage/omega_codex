//! Compile slice of existing omega_types modules named by the intergate evaluator.
//! The full omega_types crate path-depends on omega_functional, which path-depends
//! on math crates that are not in this tree. This package is not a replacement.

#[path = "../../../../../../../src/omega_engine/type/python_alnum_v1.rs"]
mod python_alnum_v1;
#[path = "../../../../../../../src/omega_engine/type/python_case_v1.rs"]
mod python_case_v1;
#[path = "../../../../../../../src/omega_engine/type/python_unicode_v1.rs"]
mod python_unicode_v1;
#[path = "../../../../../../../src/omega_engine/type/python_unicode.rs"]
pub mod python_unicode;
#[path = "../../../../../../../src/omega_engine/type/jcs.rs"]
pub mod jcs;
#[path = "../../../../../../../src/omega_engine/type/labeled.rs"]
pub mod labeled;
