//! # Transform Operators
//!
//! A Transform is a pure 1-op, structure-transforming morphism.
//! It MUST satisfy:
//! - `dim(t(x)) = dim(x)` — dimension preservation (bijective on indices)
//! - Invertible (or has adjoint) in `DaggerCategory`
//!
//! These are automorphisms or isomorphisms in the Category of Obstructions.

use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::types::nemotron_problem::NemotronValue;

/// A Transform operator: structure-transforming, dimension-preserving.
///
/// ## Algebraic contract
///
/// - Preserves dimension: `dim(t(x)) = dim(x)`
/// - Has well-defined inverse or adjoint in `DaggerCategory`
/// - Does NOT change Φ — only reindexes/permutes the structure
pub trait TransformOp: Send + Sync {
    /// Human-readable name of this transform.
    fn name(&self) -> &'static str;

    /// Apply the transform to an input value.
    fn apply(&self, input: &NemotronValue) -> Result<NemotronValue, TransformFailure>;

    /// Law witness: is this transform invertible?
    /// Default returns true — concrete impls should override.
    fn is_invertible(&self) -> bool { true }

    /// Law witness: does this transform preserve dimension?
    /// Default returns true — concrete impls should override.
    fn preserves_dimension(&self) -> bool { true }
}

pub mod transform_helpers;
pub mod transform_complex_numbers;
pub mod transform_xor_mask;
pub mod transform_rotate_left;
pub mod transform_rotate_right;
pub mod transform_shift_left;
pub mod transform_shift_right;
pub mod transform_not;
pub mod transform_reverse;
pub mod transform_caesar;
pub mod transform_caesar_reverse;
pub mod transform_atbash;
pub mod transform_base2_to10;
pub mod transform_roman_to_int;
pub mod transform_op_remap_plus_is_mult;
pub mod transform_op_remap_mult_is_pow;
pub mod transform_affine;
pub mod transform_series_shift;
