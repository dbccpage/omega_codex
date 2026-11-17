//! Normal-form contracts: paths, loading, the contract model, validators,
//! golden schemas, schema totality and the legacy normal-forms evaluator.
//!
//! Ports these files of `simplex-normal-forms/normal_forms/` (commit 17a9adf):
//!
//! | Python | Rust |
//! |---|---|
//! | `contract_paths.py` | [`paths`] |
//! | `contract_model.py` | [`model`] (with [`pyvalue`] for Python value semantics) |
//! | `validate_v0.py` | [`validate_v0`] |
//! | `validate_v1.py` | [`validate_v1`] |
//! | `catalog.py` (loading, listing, validation) | [`catalog`] |
//! | `nf_contract_parser.py` | [`parser`] |
//! | `_golden_nfs/__init__.py` and its three schema files | [`golden`] |
//! | `schema_totality.py` | [`schema_totality`] |
//! | `nf_evaluator.py` | [`evaluator`] |
//!
//! Contracts are read from the JSON copies under [`crate::contracts_json_dir`]
//! with key order kept (see [`PyValue`]).
//!
//! AuthorityEffect: None.

use std::fmt;

pub mod catalog;
pub mod evaluator;
pub mod golden;
pub mod json;
pub mod model;
pub mod parser;
pub mod paths;
pub mod pyvalue;
pub mod schema_totality;
pub mod validate_v0;
pub mod validate_v1;

pub use catalog::{
    check_catalog, check_document, contract_path, contract_paths, default_standard, list_contracts,
    load_contract, load_contract_path, validate_contract,
};
pub use evaluator::{
    evaluate_sn_state_transition, BqnfRepairReport, NormalFormsEvaluator, ProjectJoinWitness,
    SnOutcome,
};
pub use golden::{
    NormalFormContract, NormalFormContractMetaSchema, NormalFormDefinitions,
    NormalFormStandard, QuadrilateralCriterion, SchemaIssue, SchemaIssues,
};
pub use model::{
    as_text, declared_routes, document_label, load_json, lookup, quadrilateral_of,
    resolve_schema_ref, route_image, Finding, FindingSink, ALLOWED_TOP_LEVEL_KEYS,
    CANONICAL_TERMINALS_DEFAULT,
};
pub use parser::migrate_v0_to_v1;
pub use pyvalue::{py_eq, py_repr, py_str, PyDict, PyValue};
pub use schema_totality::{install_totality_fences, quote, total_columns, ColumnInfo, SchemaContractError};
pub use validate_v0::validate_contract_v0;
pub use validate_v1::validate_contract_v1;

/// Errors raised where the Python code raises an exception.
#[derive(Clone, Debug, PartialEq)]
pub enum ContractError {
    /// A file could not be read.
    Io { path: String, message: String },
    /// A JSON copy could not be decoded.
    Json { path: String, message: String },
    /// Python `FileNotFoundError`.
    FileNotFound(String),
    /// Python `TypeError` or `AttributeError` on a value of the wrong type.
    Type(String),
    /// Python `KeyError`.
    Key(String),
    /// Python `IndexError`.
    Index(String),
    /// Python `ValueError`.
    Value(String),
}

impl fmt::Display for ContractError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ContractError::Io { path, message } => write!(f, "{path}: {message}"),
            ContractError::Json { path, message } => write!(f, "{path}: {message}"),
            ContractError::FileNotFound(m)
            | ContractError::Type(m)
            | ContractError::Key(m)
            | ContractError::Index(m)
            | ContractError::Value(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for ContractError {}
