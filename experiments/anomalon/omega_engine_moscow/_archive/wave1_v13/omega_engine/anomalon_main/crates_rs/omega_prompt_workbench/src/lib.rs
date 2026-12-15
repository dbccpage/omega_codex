//! Anomalon PFP Prompt Workbench core.
//!
//! Pure functions over data the caller passes in: no clock, no environment, no
//! network, no provider. The engine owns routing, accounts, the run store, the
//! provider call, time and randomness. This crate owns task-family choice and
//! fact extraction, the operator catalogue, apply-to-a-copy, prompt composition
//! and binding, reply checking, the receipt and the deterministic ZIP.
//! Nothing here grants authority: every body carries `authority_effect: "None"`.
//! AuthorityEffect: None. See `api.md`.

pub mod apply;
pub mod check;
pub mod extract;
pub mod tiered;
pub mod ops;
pub mod package;
pub mod prepare;
pub mod prompts;
pub mod quantum;
pub mod restart;
pub mod receipt;
pub mod revision;
pub mod topology;
pub mod trajectory;
pub mod util;
pub mod zip;

pub use apply::{apply_healthy, residual_delta, Applied, Diff};
pub use check::{
    check, parse_check_request, Check, CheckReport, CheckRequest, EvaluatorKind, Origin, Verdict,
};
pub use extract::{choose_family, Fact, FamilyChoice, FamilyDecision, Span};
pub use ops::{ops_catalogue, HealthyRef, OpsCatalog, WorkbenchOp};
pub use package::{package, Package};
pub use prepare::{
    parse_prepare_request, prepare, Analyzer, FundingRecord, Mode, ParentRef, PrepareEnv,
    PrepareRequest, Run, Usage, LANE_BYOK, LANE_OFFLINE, LANE_SPONSOR_FREE, LANE_WORK_ANTHROPIC,
};
pub use receipt::receipt;

pub use omega_symbol_game_runtime::refusal::Refusal;
use serde_json::{json, Value};

pub const RUN_SCHEMA: &str = "omega.pfp.workbench-run.v1";
pub const PACKAGE_SCHEMA: &str = "omega.pfp.workbench-package.v1";
pub const OPS_SCHEMA: &str = "omega.pfp.workbench-ops.v1";
pub const GENERIC_FAMILY: &str = "generic.v1";
pub const PROCUREMENT_FAMILY: &str = "procurement_compare.v1";
/// Largest seed the workbench prepares.
pub const MAX_SEED_BYTES: usize = 16 * 1024;
/// Largest reply the checker reads.
pub const MAX_REPLY_BYTES: usize = 64 * 1024;

/// Build a refusal. Messages are plain sentences for the user.
pub fn refuse(code: &str, message: impl Into<String>) -> Refusal {
    Refusal::new(code, message)
}

/// The wire shape of a refusal: `{schema_version, status:"REFUSED", refusal:{code,message}}`.
pub fn refusal_body(r: &Refusal) -> Value {
    json!({
        "schema_version": RUN_SCHEMA,
        "status": "REFUSED",
        "refusal": {"code": r.code, "message": r.message},
        "authority_effect": "None",
    })
}

/// A supplied run, receipt or manifest whose schema is not v1 is refused.
/// Looks at `schema_version`, then `schema`; one of them must name a schema
/// this crate writes.
pub fn check_schema_version(v: &Value) -> Result<(), Refusal> {
    let found = v
        .get("schema_version")
        .or_else(|| v.get("schema"))
        .and_then(Value::as_str);
    match found {
        Some(s) if s == RUN_SCHEMA || s == PACKAGE_SCHEMA => Ok(()),
        Some(s) => Err(refuse(
            "SCHEMA_VERSION_MISMATCH",
            format!(
                "this record has schema {}, but this workbench reads only {RUN_SCHEMA} and {PACKAGE_SCHEMA}; it was not used",
                s.chars().take(80).collect::<String>()
            ),
        )),
        None => Err(refuse(
            "SCHEMA_VERSION_MISMATCH",
            format!("this record names no schema; this workbench reads only {RUN_SCHEMA} and {PACKAGE_SCHEMA}"),
        )),
    }
}
