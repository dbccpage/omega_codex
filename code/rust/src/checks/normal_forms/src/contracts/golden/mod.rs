//! Golden normal-form schemas and definitions.
//!
//! Ports `normal_forms/_golden_nfs/__init__.py` (a lazy re-export of the three
//! schema modules) and the three pydantic schema modules:
//! [`contract_schema`], [`definitions`] and [`standard_schema`].
//! Validation follows pydantic v2 lax mode (see [`lax`]).
//!
//! AuthorityEffect: None.

use std::fmt;
use std::path::Path;

pub mod contract_schema;
pub mod definitions;
pub mod lax;
pub mod standard_schema;

pub use contract_schema::{NormalFormContract, NormalFormContractMetaSchema};
pub use definitions::{NormalFormDefinitions, QuadrilateralCriterion};
pub use lax::{SchemaIssue, SchemaIssues};
pub use standard_schema::NormalFormStandard;

use super::model::load_json;
use super::pyvalue::PyValue;
use super::ContractError;

/// `CANONICAL_TERMINALS`, as declared in both schema modules.
pub const CANONICAL_TERMINALS: [&str; 16] = super::model::CANONICAL_TERMINALS_DEFAULT;

/// Failure to load or validate a golden document.
#[derive(Clone, Debug, PartialEq)]
pub enum GoldenError {
    /// The file could not be read or decoded.
    Load(ContractError),
    /// The document does not satisfy the schema.
    Invalid(SchemaIssues),
}

impl fmt::Display for GoldenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GoldenError::Load(e) => write!(f, "{e}"),
            GoldenError::Invalid(i) => write!(f, "{i}"),
        }
    }
}

impl std::error::Error for GoldenError {}

pub(crate) fn load_file(path: &Path) -> Result<PyValue, GoldenError> {
    load_json(path).map_err(GoldenError::Load)
}

pub(crate) fn finish<T>(got: Option<T>, issues: lax::Issues) -> Result<T, SchemaIssues> {
    match got {
        Some(model) if issues.is_empty() => Ok(model),
        _ => Err(SchemaIssues(issues.0)),
    }
}
