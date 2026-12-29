//! PFP MSS-N tower actions through the runtime seam. AuthorityEffect: None.
//!
//! - `pfp_tower_parse` takes `{"text", "profile": "grammar"|"wire", "level"?}` and
//!   answers `{"ok": true, "packet", "wire", "active"?}` or `{"ok": false, "error"}`.
//!   A grammar refusal is a decided answer, not a transport failure.
//! - `pfp_tower_stages` takes `{}` and answers the pinned 101-row stage table.
//! - `pfp_sn_stage_checks` takes `{"separation"?: [u, v]}` and answers the seven
//!   `demo_sn_000` checks, the S(0) inertia check and, when asked, S(3) separation.

use super::*;
use crate::mssn_sn_stages as sn;
use crate::mssn_tower::{self as tower, Profile};
use serde_json::json;

pub(super) fn dispatch(req: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    let action = req.action.as_str();
    match action {
        "pfp_tower_parse" => parse(action, &req.payload),
        "pfp_tower_stages" => match tower::stages_json() {
            Ok(value) => outcome_ok(action, value),
            Err(error) => outcome_err(action, error),
        },
        "pfp_sn_stage_checks" => sn_checks(action, &req.payload),
        _ => outcome_err(action, format!("unsupported runtime action: {action}")),
    }
}

fn parse(action: &str, payload: &Value) -> RuntimeOutcomeV1 {
    let Some(text) = payload.get("text").and_then(Value::as_str) else {
        return outcome_err(action, "PFP_TOWER_REQUEST: payload.text must be a string");
    };
    let profile = match payload.get("profile").and_then(Value::as_str) {
        Some(name) => match Profile::from_name(name) {
            Some(profile) => profile,
            None => return outcome_err(action, "PFP_TOWER_REQUEST: unknown profile"),
        },
        None => return outcome_err(action, "PFP_TOWER_REQUEST: payload.profile is required"),
    };
    let packet = match tower::parse(text, profile) {
        Ok(packet) => packet,
        Err(error) => {
            return outcome_ok(
                action,
                json!({"schema": "omega.pfp.tower_parse.v1", "ok": false, "error": error.to_json()}),
            )
        }
    };
    let mut answer = json!({
        "schema": "omega.pfp.tower_parse.v1",
        "ok": true,
        "packet": tower::to_json(&packet),
        "wire": tower::serialize(&packet),
    });
    match payload.get("level") {
        None | Some(Value::Null) => {}
        Some(Value::Number(number)) => {
            let result = match number.as_i64() {
                Some(level) => tower::is_active_at_level(&packet, level),
                None => Err(tower::undeclared_level(&number.to_string())),
            };
            match result {
                Ok(flag) => answer["active"] = json!(flag),
                Err(error) => answer["level_error"] = json!(error),
            }
        }
        Some(_) => {
            return outcome_err(
                action,
                "PFP_TOWER_REQUEST: payload.level must be an integer",
            )
        }
    }
    outcome_ok(action, answer)
}

fn sn_checks(action: &str, payload: &Value) -> RuntimeOutcomeV1 {
    let separation = match payload.get("separation") {
        None | Some(Value::Null) => Value::Null,
        Some(Value::Array(pair)) if pair.len() == 2 => match (pair[0].as_str(), pair[1].as_str()) {
            (Some(u), Some(v)) => json!(sn::separation(u, v)),
            _ => return outcome_err(action, "PFP_SN_REQUEST: separation must be two strings"),
        },
        Some(_) => return outcome_err(action, "PFP_SN_REQUEST: separation must be two strings"),
    };
    outcome_ok(
        action,
        json!({
            "schema": "omega.pfp.sn_stage_checks.v1",
            "checks": sn::demo_checks(),
            "ground_inertia": sn::ground_inertia(),
            "separation": separation,
        }),
    )
}
