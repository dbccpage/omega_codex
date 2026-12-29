//! PFP mathematics actions moved out of Python. AuthorityEffect: None.
//!
//! - `ast_dependency_complex_build`: the exact dependency complex of a parsed
//!   Python source set (`functional::ast_dependency_complex`).
//! - `cohomology_certificate_check`: `{case, result}` to the C011..C020
//!   certificate verdict (`solver::cert_cohomology_c011`).
//! - `cohomology_scope_violations`: `{case}` to `{"ok": defects}` or, for a
//!   malformed case, `{"error": message}`; a malformed case is a decided
//!   answer, not a transport failure.

use super::*;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    let payload = &req.payload;
    match action {
        "ast_dependency_complex_build" => {
            let request: functional::ast_dependency_complex::AstDependencyRequestV1 =
                match serde_json::from_value(payload.clone()) {
                    Ok(r) => r,
                    Err(e) => return outcome_err(action, format!("AST_REQUEST_INVALID: {e}")),
                };
            match functional::ast_dependency_complex::build(&request) {
                Ok(built) => match serde_json::to_value(built) {
                    Ok(v) => outcome_ok(action, v),
                    Err(e) => outcome_err(action, format!("AST_COMPLEX_ENCODING: {e}")),
                },
                Err(e) => outcome_err(action, e),
            }
        }
        "cohomology_certificate_check" => {
            let (Some(case), Some(result)) = (payload.get("case"), payload.get("result")) else {
                return outcome_err(
                    action,
                    "COHOMOLOGY_REQUEST_INVALID: payload needs case and result",
                );
            };
            outcome_ok(
                action,
                solver::cert_cohomology_c011::check_certificate(case, result),
            )
        }
        "cohomology_scope_violations" => {
            let Some(case) = payload.get("case") else {
                return outcome_err(action, "COHOMOLOGY_REQUEST_INVALID: payload needs case");
            };
            let answer = match solver::cert_cohomology_c011::scope_violations(case) {
                Ok(defects) => serde_json::json!({ "ok": defects }),
                Err(message) => serde_json::json!({ "error": message }),
            };
            outcome_ok(action, answer)
        }
        _ => outcome_err(action, format!("unsupported runtime action: {action}")),
    }
}
