//! Codex spine kernels, rung by rung (docs/codex_spine.md).
//!
//! Each submodule mirrors, as finite exact checks, the Lean theorems of the
//! DAG nodes placed on that rung. A passing check is evidence on the finite
//! cases enumerated, not a proof for arbitrary carriers; the Lean module named
//! in each item's doc comment is the proof.

pub mod floor;
pub mod distinction;
pub mod supply;

pub mod identity;

pub mod own_language;
