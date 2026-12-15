//! Canonical macro + compile-time shape examples.
//!
//! This file validates:
//! 1. Macro expansion — each `define_*!` macro compiles cleanly.
//! 2. Compile-time shape enforcement — `require_*_shape` gates prove
//!    the macro wires the correct Kind + operator trait bounds.
//!
//! It does NOT validate runtime YAML schema binding.  The macros
//! auto-generate `__contract_test` modules that call
//! `assert_contract_binding!` at runtime, but those tests only pass
//! when the contract IDs (`L001`, `R001`, etc.) exist in the
//! generated YAML registry.
//!
//! If you need a semantically meaningful operator, do NOT copy the
//! identity bodies below.  These are shape-level smoke tests only.

use crate::{define_lambda, define_reducer, define_transform, define_meta};
use crate::obstruction_engine::contracts::base_contracts::binding::{
    require_lambda_shape,
    require_transform_shape,
    require_reducer_shape,
    require_meta_shape,
};
use crate::obstruction_engine::types::Obstruction;

// ─── Lambda: shape smoke ─────────────────────────────────────
// Identity is a valid Lambda only if L001 declares phi=NonIncreasing.
// This example tests macro expansion + trait shape, not semantic law.

define_lambda!(
    type = LambdaShapeExample,
    contract_id = "L001",
    domain = Obstruction,
    codomain = Obstruction,
    body = |input| input.clone()
);

#[cfg(test)]
mod lambda_shape_tests {
    use super::*;

    #[test]
    fn lambda_shape_ok() {
        require_lambda_shape::<LambdaShapeExample, Obstruction, Obstruction>();
    }
}

// ─── Reducer: shape smoke ────────────────────────────────────
// Identity is idempotent but does NOT reduce structure.
// Named honestly: this is a macro shape smoke test, not a
// semantic exemplar of reduction.

define_reducer!(
    type = ReducerShapeExample,
    contract_id = "R001",
    domain = Obstruction,
    body = |input| input.clone()
);

#[cfg(test)]
mod reducer_shape_tests {
    use super::*;

    #[test]
    fn reducer_shape_ok() {
        require_reducer_shape::<ReducerShapeExample, Obstruction>();
    }
}

// ─── Transform: shape smoke ──────────────────────────────────

define_transform!(
    type = TransformShapeExample,
    contract_id = "T001",
    domain = Obstruction,
    body = |input| input.clone()
);

#[cfg(test)]
mod transform_shape_tests {
    use super::*;

    #[test]
    fn transform_shape_ok() {
        require_transform_shape::<TransformShapeExample, Obstruction>();
    }
}

// ─── Meta: shape smoke ───────────────────────────────────────

define_meta!(
    type = MetaShapeExample,
    contract_id = "M001",
    subject = Obstruction,
    output = bool,
    evaluate = |_self, _input| true
);

#[cfg(test)]
mod meta_shape_tests {
    use super::*;

    #[test]
    fn meta_shape_ok() {
        require_meta_shape::<MetaShapeExample, Obstruction, bool>();
    }
}
