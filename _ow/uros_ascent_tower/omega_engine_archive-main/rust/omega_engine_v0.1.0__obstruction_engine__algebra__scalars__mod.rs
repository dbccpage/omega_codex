//! Layer 1: Scalar Algebra
//!
//! Semiring → Ring → Field, finite fields, boolean algebra,
//! polynomials, parity, and sign tracking.
pub mod complex;
pub mod gf2_arithmetic;
pub mod group;
pub mod parity;
pub mod polynomial;
pub mod primitive_bool;
pub mod primitive_f64;
pub mod primitive_i64;
pub mod primitive_zn;
pub mod ring;
pub mod sat_logic;
pub mod sign_accumulator;
pub mod type_level_sign;
