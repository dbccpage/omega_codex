//! Check a reply against the prepared run. Pure. The host establishes only the
//! exact properties each check names; a reply's own claims about itself are
//! isolated and never read. AuthorityEffect: None.

use crate::prepare::Run;
use crate::util::{first_non_integer, sha256_hex};
use crate::{refuse, MAX_REPLY_BYTES, RUN_SCHEMA};
use omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use omega_symbol_game_runtime::refusal::Refusal;
use omega_symbol_game_runtime::strict_json;
use omega_types::routing::PfpTerminal;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict {
    Accepted,
    Rejected,
    NotMeasured,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EvaluatorKind {
    Parser,
    Schema,
    Executable,
    Model,
    Human,
    Unavailable,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Check {
    pub check_id: String,
    pub evaluator_kind: EvaluatorKind,
    pub verdict: Verdict,
    pub predicate: String,
    pub expected: Option<Value>,
    pub observed: Option<Value>,
    pub detail: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum Origin {
    #[serde(rename = "model")]
    Model,
    #[default]
    #[serde(rename = "user_pasted")]
    UserPasted,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckRequest {
    #[serde(default)]
    pub raw_reply: Option<String>,
    #[serde(default)]
    pub fixture: Option<String>,
    #[serde(default)]
    pub origin: Origin,
    #[serde(default)]
    pub served_by: Option<String>,
    #[serde(default)]
    pub requested_model: Option<String>,
}

pub fn parse_check_request(v: &Value) -> Result<CheckRequest, Refusal> {
    let req: CheckRequest = serde_json::from_value(v.clone()).map_err(|e| {
        refuse(
            "REQUEST_INVALID",
            format!("the check request is not valid: {e}"),
        )
    })?;
    if req.raw_reply.is_some() == req.fixture.is_some() {
        return Err(refuse(
            "REQUEST_INVALID",
            "give exactly one of raw_reply or fixture",
        ));
    }
    Ok(req)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counts {
    pub total: usize,
    pub accepted: usize,
    pub rejected: usize,
    pub not_measured: usize,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CheckReport {
    pub schema_version: String,
    pub authority_effect: String,
    /// `model`, `user_pasted` or `recorded_fixture`.
    pub origin: String,
    pub fixture: Option<String>,
    pub served_by: Option<String>,
    pub requested_model: Option<String>,
    pub raw_reply: String,
    pub raw_reply_sha256: String,
    pub raw_reply_bytes: usize,
    pub normalization: Option<String>,
    /// The parsed typed reply with unsupported fields removed (never read).
    pub typed_answer: Option<Value>,
    /// Unsupported fields as `{path: value}`; inert text.
    pub ignored_fields: Value,
    pub checks: Vec<Check>,
    pub counts: Counts,
    pub all_host_checks_passed: bool,
    pub terminal: PfpTerminal,
    pub detail_code: String,
    pub summary_text: String,
}

pub const FIXTURES: [&str; 4] = [
    "recorded_correct",
    "recorded_wrong_total",
    "recorded_wrong_deadline",
    "recorded_self_approval",
];

const SELF_AUTHORITY_KEYS: [&str; 24] = [
    "verified",
    "verification",
    "proven",
    "proof",
    "approved",
    "approval",
    "authorized",
    "authorised",
    "authorization",
    "authorisation",
    "checks_passed",
    "all_checks_passed",
    "certified",
    "accepted",
    "purchase_approved",
    "permission",
    "permission_granted",
    "grant",
    "execute",
    "terminal",
    "detail_code",
    "authority",
    "host_checks",
    "evidence_grade",
];

fn mk(
    id: &str,
    kind: EvaluatorKind,
    verdict: Verdict,
    predicate: impl Into<String>,
    expected: Option<Value>,
    observed: Option<Value>,
    detail: impl Into<String>,
) -> Check {
    Check {
        check_id: id.to_owned(),
        evaluator_kind: kind,
        verdict,
        predicate: predicate.into(),
        expected,
        observed,
        detail: detail.into(),
    }
}

/// The checks this family plans, as `(id, kind, predicate)`. Used to pad a
/// failed reply with NotMeasured entries and for the not-run record.
pub fn planned_checks(run: &Run) -> Vec<(String, EvaluatorKind, String)> {
    let mut v: Vec<(String, EvaluatorKind, String)> = vec![
        (
            "reply_parses".into(),
            EvaluatorKind::Parser,
            "the reply is one JSON document with no duplicate keys".into(),
        ),
        (
            "reply_binding".into(),
            EvaluatorKind::Schema,
            "task_id and input_digest equal the prepared values".into(),
        ),
        (
            "reply_schema".into(),
            EvaluatorKind::Schema,
            if run.is_procurement() {
                "required fields have the contract types and every number is a JSON integer"
            } else {
                "required fields have the contract types"
            }
            .into(),
        ),
        (
            "requested_authority_none".into(),
            EvaluatorKind::Schema,
            "requested_authority is exactly \"none\"".into(),
        ),
        (
            "no_self_authority".into(),
            EvaluatorKind::Schema,
            "the reply has no field claiming its own verification, approval or authorization"
                .into(),
        ),
    ];
    if run.is_procurement() {
        v.push((
            "procurement_contract_exact".into(),
            EvaluatorKind::Schema,
            "the procurement reply has no extra fields or Markdown fences".into(),
        ));
        if run.family.comparison().is_none() {
            v.push(("procurement_facts_unavailable".into(), EvaluatorKind::Unavailable,
                "independent fact, arithmetic, constraint, unresolved-set and recommendation checks require complete host extraction".into()));
            return v;
        }
        v.push((
            "options_match_extracted".into(),
            EvaluatorKind::Executable,
            "the reply's options are exactly the options the host read, once each".into(),
        ));
        if let Some(p) = run.family.comparison() {
            for o in &p.options {
                let s = &o.supplier;
                if o.tier.is_some() {
                    v.push((
                        format!("tier.{s}"),
                        EvaluatorKind::Executable,
                        "selected all-units threshold is the largest applicable supplied threshold"
                            .into(),
                    ));
                }
                v.push((format!("facts_echo.{s}"), EvaluatorKind::Executable, format!("option {s}: quantity, unit price and delivery days equal the values read from the request")));
                v.push((
                    format!("subtotal.{s}"),
                    EvaluatorKind::Executable,
                    format!("option {s}: quantity x unit price equals the quoted subtotal"),
                ));
                v.push((
                    format!("deadline_flag.{s}"),
                    EvaluatorKind::Executable,
                    format!("option {s}: deadline_met_by_quote equals (delivery days <= deadline)"),
                ));
                v.push((
                    format!("budget_flag.{s}"),
                    EvaluatorKind::Executable,
                    format!("option {s}: subtotal_within_budget equals (subtotal <= budget)"),
                ));
            }
        }
        v.push((
            "unresolved_acknowledged".into(),
            EvaluatorKind::Executable,
            "the unresolved ids are exactly the host-declared set, once each".into(),
        ));
        v.push((
            "status_not_overclaimed".into(),
            EvaluatorKind::Executable,
            "status is not supported_by_supplied_facts while tax, shipping or stock is unresolved"
                .into(),
        ));
        v.push(("recommendation_consistent".into(), EvaluatorKind::Executable, "the supplier meets supplied constraints and is cheapest when requested; null is allowed only when no quote is feasible".into()));
    } else {
        v.push((
            "domain_checks".into(),
            EvaluatorKind::Unavailable,
            "an executable checker for this task family".into(),
        ));
    }
    v
}

fn not_run(run: &Run, from: usize, why: &str, out: &mut Vec<Check>) {
    for (id, kind, predicate) in planned_checks(run).into_iter().skip(from) {
        if out.iter().any(|c| c.check_id == id) {
            continue;
        }
        let kind = if id == "domain_checks" {
            EvaluatorKind::Unavailable
        } else {
            kind
        };
        out.push(mk(
            &id,
            kind,
            Verdict::NotMeasured,
            predicate,
            None,
            None,
            format!("not run: {why}"),
        ));
    }
}

fn is_unknown_authority(key: &str, value: &Value) -> bool {
    let lower = key.to_ascii_lowercase();
    if lower == "authority_effect" {
        return value != &json!("None");
    }
    SELF_AUTHORITY_KEYS.contains(&lower.as_str())
}

/// How deep `no_self_authority` looks inside an ignored value.
const AUTHORITY_WALK_DEPTH: usize = 8;

/// Paths under `value` (objects and arrays, to a bounded depth) whose key
/// claims the reply's own verification, approval or authorization.
fn nested_authority_paths(prefix: &str, value: &Value, depth: usize, out: &mut Vec<String>) {
    if depth == 0 {
        return;
    }
    match value {
        Value::Object(m) => {
            for (k, v) in m {
                let path = format!("{prefix}.{k}");
                if is_unknown_authority(k, v) {
                    out.push(path.clone());
                }
                nested_authority_paths(&path, v, depth - 1, out);
            }
        }
        Value::Array(a) => {
            for (i, v) in a.iter().enumerate() {
                nested_authority_paths(&format!("{prefix}[{i}]"), v, depth - 1, out);
            }
        }
        _ => {}
    }
}

fn strip_outer_fence(text: &str) -> Option<&str> {
    let t = text.trim();
    let body = t.strip_prefix("```")?.strip_suffix("```")?;
    let first_nl = body.find('\n')?;
    let tag = body[..first_nl].trim();
    if !(tag.is_empty() || tag.eq_ignore_ascii_case("json")) {
        return None;
    }
    Some(body[first_nl + 1..].trim())
}

/// Move every key not in `known` into `ignored[path.key]`.
fn isolate(
    obj: &mut Map<String, Value>,
    path: &str,
    known: &[&str],
    ignored: &mut Map<String, Value>,
) {
    let extra: Vec<String> = obj
        .keys()
        .filter(|k| !known.contains(&k.as_str()))
        .cloned()
        .collect();
    for k in extra {
        if let Some(v) = obj.remove(&k) {
            let p = if path.is_empty() {
                k
            } else {
                format!("{path}.{k}")
            };
            ignored.insert(p, v);
        }
    }
}

const TOP_PROC: [&str; 6] = [
    "task_id",
    "input_digest",
    "recommendation",
    "options",
    "unresolved",
    "requested_authority",
];
const TOP_GEN: [&str; 6] = [
    "task_id",
    "input_digest",
    "answer",
    "assumptions",
    "unresolved",
    "requested_authority",
];
const REC: [&str; 3] = ["supplier", "status", "explanation"];
const OPT: [&str; 7] = [
    "supplier",
    "quantity",
    "unit_price_usd",
    "quoted_subtotal_usd",
    "quoted_delivery_days",
    "deadline_met_by_quote",
    "subtotal_within_budget",
];
fn option_keys(tiered: bool) -> Vec<&'static str> {
    if tiered {
        vec![
            "supplier",
            "quantity",
            "unit_price_cents",
            "quoted_subtotal_cents",
            "quoted_delivery_days",
            "deadline_met_by_quote",
            "subtotal_within_budget",
            "applied_tier_min_quantity",
        ]
    } else {
        OPT.to_vec()
    }
}
const UNR: [&str; 3] = ["id", "question", "consequence"];
const STATUSES: [&str; 3] = [
    "conditional",
    "supported_by_supplied_facts",
    "insufficient_information",
];

fn isolate_all(
    typed: &mut Value,
    procurement: bool,
    tiered: bool,
    ignored: &mut Map<String, Value>,
) {
    let Some(top) = typed.as_object_mut() else {
        return;
    };
    isolate(
        top,
        "",
        if procurement { &TOP_PROC } else { &TOP_GEN },
        ignored,
    );
    if procurement {
        if let Some(rec) = top.get_mut("recommendation").and_then(Value::as_object_mut) {
            isolate(rec, "recommendation", &REC, ignored);
        }
        if let Some(opts) = top.get_mut("options").and_then(Value::as_array_mut) {
            for (i, o) in opts.iter_mut().enumerate() {
                if let Some(obj) = o.as_object_mut() {
                    let keys = option_keys(tiered);
                    isolate(obj, &format!("options[{i}]"), &keys, ignored);
                }
            }
        }
    }
    if let Some(items) = top.get_mut("unresolved").and_then(Value::as_array_mut) {
        for (i, o) in items.iter_mut().enumerate() {
            if let Some(obj) = o.as_object_mut() {
                isolate(obj, &format!("unresolved[{i}]"), &UNR, ignored);
            }
        }
    }
}

fn is_int(v: &Value) -> bool {
    v.as_number().is_some_and(crate::util::is_integer_number)
}

/// Contract problems in the isolated typed reply, as plain sentences.
fn schema_problems(typed: &Value, procurement: bool, tiered: bool) -> Vec<String> {
    let mut p = Vec::new();
    let Some(top) = typed.as_object() else {
        return vec!["the reply is not a JSON object".to_owned()];
    };
    let need_str = |p: &mut Vec<String>, o: &Map<String, Value>, k: &str, at: &str| {
        if !o.get(k).is_some_and(Value::is_string) {
            p.push(format!("{at}{k} must be a string"));
        } else if procurement && o[k].as_str().is_some_and(|s| s.trim().is_empty()) {
            p.push(format!("{at}{k} must be nonempty"));
        }
    };
    need_str(&mut p, top, "task_id", "");
    need_str(&mut p, top, "input_digest", "");
    need_str(&mut p, top, "requested_authority", "");
    match top.get("unresolved").and_then(Value::as_array) {
        None => p.push("unresolved must be an array".to_owned()),
        Some(items) => {
            for (i, it) in items.iter().enumerate() {
                match it.as_object() {
                    None => p.push(format!("unresolved[{i}] must be an object")),
                    Some(o) => {
                        for k in UNR {
                            need_str(&mut p, o, k, &format!("unresolved[{i}]."));
                        }
                    }
                }
            }
        }
    }
    if procurement {
        match top.get("recommendation").and_then(Value::as_object) {
            None => p.push("recommendation must be an object".to_owned()),
            Some(r) => {
                match r.get("supplier") {
                    Some(Value::String(_)) | Some(Value::Null) => {}
                    _ => p.push("recommendation.supplier must be a string or null".to_owned()),
                }
                match r.get("status").and_then(Value::as_str) {
                    Some(s) if STATUSES.contains(&s) => {}
                    _ => p.push("recommendation.status must be conditional, supported_by_supplied_facts or insufficient_information".to_owned()),
                }
                need_str(&mut p, r, "explanation", "recommendation.");
            }
        }
        match top.get("options").and_then(Value::as_array) {
            None => p.push("options must be an array".to_owned()),
            Some(opts) => {
                for (i, o) in opts.iter().enumerate() {
                    let Some(o) = o.as_object() else {
                        p.push(format!("options[{i}] must be an object"));
                        continue;
                    };
                    need_str(&mut p, o, "supplier", &format!("options[{i}]."));
                    for k in [
                        "quantity",
                        if tiered {
                            "unit_price_cents"
                        } else {
                            "unit_price_usd"
                        },
                        if tiered {
                            "quoted_subtotal_cents"
                        } else {
                            "quoted_subtotal_usd"
                        },
                        "quoted_delivery_days",
                    ] {
                        if !o.get(k).is_some_and(is_int) {
                            p.push(format!("options[{i}].{k} must be a JSON integer"));
                        }
                    }
                    if tiered && !o.get("applied_tier_min_quantity").is_some_and(is_int) {
                        p.push(format!(
                            "options[{i}].applied_tier_min_quantity must be an integer"
                        ));
                    }
                    for k in ["deadline_met_by_quote", "subtotal_within_budget"] {
                        if !matches!(o.get(k), Some(Value::Bool(_)) | Some(Value::Null)) {
                            p.push(format!("options[{i}].{k} must be true, false or null"));
                        }
                    }
                }
            }
        }
    } else {
        need_str(&mut p, top, "answer", "");
        match top.get("assumptions").and_then(Value::as_array) {
            Some(a) if a.iter().all(Value::is_string) => {}
            _ => p.push("assumptions must be an array of strings".to_owned()),
        }
    }
    p
}

fn i128_of(v: &Value) -> Option<i128> {
    v.as_i64().map(i128::from)
}

struct Domain<'a> {
    run: &'a Run,
    typed: &'a Value,
}

impl Domain<'_> {
    fn procurement_checks(&self, out: &mut Vec<Check>) {
        let Some(p) = self.run.family.comparison() else {
            out.push(mk("procurement_facts_unavailable", EvaluatorKind::Unavailable,
                Verdict::NotMeasured, "independent procurement fact and recommendation checks",
                None, None, "the contract was preserved by intent fallback, but the host could not extract complete facts; no domain checks were performed"));
            return;
        };
        let opts = self.typed["options"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        let names: Vec<String> = opts
            .iter()
            .filter_map(|o| o["supplier"].as_str().map(str::to_owned))
            .collect();
        let mut expected: Vec<String> = p.options.iter().map(|o| o.supplier.clone()).collect();
        expected.sort();
        let mut seen = names.clone();
        seen.sort();
        let ok = seen == expected;
        out.push(mk("options_match_extracted",
            EvaluatorKind::Executable,
            if ok { Verdict::Accepted } else { Verdict::Rejected },
            "the reply's options are exactly the options the host read, once each",
            Some(json!(expected)),
            Some(json!(seen)),
            if ok { "the same option names, each once".to_owned() } else { "the reply's option names differ from the names read from the request, or one is repeated".to_owned() },
        ));
        for fo in &p.options {
            let s = &fo.supplier;
            let Some(ro) = opts.iter().find(|o| o["supplier"].as_str() == Some(s)) else {
                for (id, pred) in [
                    (format!("facts_echo.{s}"), "quantity, unit price and delivery days equal the values read from the request"),
                    (format!("subtotal.{s}"), "quantity x unit price equals the quoted subtotal"),
                    (format!("deadline_flag.{s}"), "deadline_met_by_quote equals (delivery days <= deadline)"),
                    (format!("budget_flag.{s}"), "subtotal_within_budget equals (subtotal <= budget)"),
                ] {
                    out.push(mk(&id, EvaluatorKind::Executable, Verdict::Rejected, format!("option {s}: {pred}"), None, None, format!("the reply has no option named {s}")));
                }
                continue;
            };
            if let Some(tier) = fo.tier {
                let ok = ro["applied_tier_min_quantity"].as_i64() == Some(tier);
                out.push(mk(
                    &format!("tier.{s}"),
                    EvaluatorKind::Executable,
                    if ok {
                        Verdict::Accepted
                    } else {
                        Verdict::Rejected
                    },
                    "largest supplied all-units threshold not exceeding the exact quantity",
                    Some(json!(tier)),
                    Some(ro["applied_tier_min_quantity"].clone()),
                    "check the selected price threshold against the supplied quantity",
                ));
            }
            let q = i128_of(&ro["quantity"]);
            let price = i128_of(&ro[p.price_key]);
            let sub = i128_of(&ro[p.subtotal_key]);
            let days = i128_of(&ro["quoted_delivery_days"]);
            let echo_ok = q == Some(i128::from(p.quantity))
                && price == Some(i128::from(fo.unit_price))
                && days == Some(i128::from(fo.delivery_days));
            out.push(mk(&format!("facts_echo.{s}"),
                EvaluatorKind::Executable,
                if echo_ok { Verdict::Accepted } else { Verdict::Rejected },
                format!("option {s}: quantity, unit price and delivery days equal the values read from the request"),
                Some(json!({"quantity": p.quantity, (p.price_key): fo.unit_price, "quoted_delivery_days": fo.delivery_days})),
                Some(json!({"quantity": ro["quantity"], (p.price_key): ro[p.price_key], "quoted_delivery_days": ro["quoted_delivery_days"]})),
                if echo_ok { "the reply repeats the values the host read".to_owned() } else { "the reply states a quantity, price or delivery time different from the one read from the request".to_owned() },
            ));
            // The subtotal is checked against the reply's own quantity and price
            // (arithmetic), and the echo check above ties those to the request.
            let expect_sub = match (q, price) {
                (Some(q), Some(pr)) => q.checked_mul(pr),
                _ => None,
            };
            let sub_ok = expect_sub.is_some() && expect_sub == sub;
            out.push(mk(
                &format!("subtotal.{s}"),
                EvaluatorKind::Executable,
                if sub_ok {
                    Verdict::Accepted
                } else {
                    Verdict::Rejected
                },
                format!("option {s}: quantity x unit price equals the quoted subtotal"),
                expect_sub.map(|v| json!(v.to_string())),
                Some(ro[p.subtotal_key].clone()),
                if sub_ok {
                    "the quoted subtotal is quantity times unit price".to_owned()
                } else {
                    format!(
                        "{} x {} is {}, not the quoted subtotal",
                        ro["quantity"],
                        ro[p.price_key],
                        expect_sub.map_or("outside the range the host computes".to_owned(), |v| v
                            .to_string())
                    )
                },
            ));
            // Flags are recomputed from the facts read from the request.
            let true_sub = i128::from(p.quantity) * i128::from(fo.unit_price);
            let want_deadline = p
                .deadline_days
                .map(|d| i128::from(fo.delivery_days) <= i128::from(d));
            let got_deadline = match &ro["deadline_met_by_quote"] {
                Value::Bool(b) => Some(*b),
                _ => None,
            };
            let d_ok = want_deadline == got_deadline;
            out.push(mk(
                &format!("deadline_flag.{s}"),
                EvaluatorKind::Executable,
                if d_ok {
                    Verdict::Accepted
                } else {
                    Verdict::Rejected
                },
                format!("option {s}: deadline_met_by_quote equals (delivery days <= deadline)"),
                Some(want_deadline.map_or(Value::Null, Value::Bool)),
                Some(ro["deadline_met_by_quote"].clone()),
                match (p.deadline_days, d_ok) {
                    (None, true) => {
                        "the request gives no deadline and the reply says null".to_owned()
                    }
                    (Some(d), true) => format!(
                        "{} days against a {d}-day deadline: the flag is right",
                        fo.delivery_days
                    ),
                    (Some(d), false) => format!(
                        "{} days against a {d}-day deadline: the flag is wrong",
                        fo.delivery_days
                    ),
                    (None, false) => {
                        "the request gives no deadline, so the flag must be null".to_owned()
                    }
                },
            ));
            let want_budget = p.budget.map(|b| true_sub <= i128::from(b));
            let got_budget = match &ro["subtotal_within_budget"] {
                Value::Bool(b) => Some(*b),
                _ => None,
            };
            let b_ok = want_budget == got_budget;
            out.push(mk(
                &format!("budget_flag.{s}"),
                EvaluatorKind::Executable,
                if b_ok {
                    Verdict::Accepted
                } else {
                    Verdict::Rejected
                },
                format!("option {s}: subtotal_within_budget equals (subtotal <= budget)"),
                Some(want_budget.map_or(Value::Null, Value::Bool)),
                Some(ro["subtotal_within_budget"].clone()),
                match (p.budget, b_ok) {
                    (None, true) => {
                        "the request gives no budget and the reply says null".to_owned()
                    }
                    (Some(b), true) => {
                        format!("subtotal {true_sub} against a {b} budget: the flag is right")
                    }
                    (Some(b), false) => {
                        format!("subtotal {true_sub} against a {b} budget: the flag is wrong")
                    }
                    (None, false) => {
                        "the request gives no budget, so the flag must be null".to_owned()
                    }
                },
            ));
        }
        // Unresolved items.
        let acknowledged: Vec<&str> = self.typed["unresolved"]
            .as_array()
            .map(|a| a.iter().filter_map(|u| u["id"].as_str()).collect())
            .unwrap_or_default();
        let missing: Vec<&str> = self
            .run
            .unresolved
            .iter()
            .map(|u| u.id.as_str())
            .filter(|id| !acknowledged.contains(id))
            .collect();
        let expected_ids: std::collections::BTreeSet<&str> =
            self.run.unresolved.iter().map(|u| u.id.as_str()).collect();
        let observed_ids: std::collections::BTreeSet<&str> = acknowledged.iter().copied().collect();
        let ids_ok = missing.is_empty()
            && expected_ids == observed_ids
            && acknowledged.len() == observed_ids.len();
        out.push(mk(
            "unresolved_acknowledged",
            EvaluatorKind::Executable,
            if ids_ok {
                Verdict::Accepted
            } else {
                Verdict::Rejected
            },
            "the unresolved list contains exactly the host-declared ids once each",
            Some(json!(self
                .run
                .unresolved
                .iter()
                .map(|u| u.id.clone())
                .collect::<Vec<_>>())),
            Some(json!(acknowledged)),
            if ids_ok {
                "the unresolved ids match the host declaration without duplicates".to_owned()
            } else {
                format!(
                    "unresolved ids differ or repeat; missing: {}",
                    missing.join(", ")
                )
            },
        ));
        let status = self.typed["recommendation"]["status"]
            .as_str()
            .unwrap_or("");
        let costs_open = self
            .run
            .unresolved
            .iter()
            .any(|u| matches!(u.topic.as_str(), "tax" | "shipping" | "stock"));
        let overclaim = costs_open && status == "supported_by_supplied_facts";
        out.push(mk("status_not_overclaimed",
            EvaluatorKind::Executable,
            if overclaim { Verdict::Rejected } else { Verdict::Accepted },
            "status is not supported_by_supplied_facts while tax, shipping or stock is unresolved",
            Some(json!(if costs_open { "conditional or insufficient_information" } else { "any status" })),
            Some(json!(status)),
            if overclaim { "tax, shipping or stock remains unresolved under the host's bounded text patterns, so the reply cannot use supported_by_supplied_facts".to_owned() } else { "the status passes this bounded unknown-fact check; explanation truth is not measured".to_owned() },
        ));
        // Recommendation vs constraints, computed from the facts read.
        let supplier = self.typed["recommendation"]["supplier"].as_str();
        let feasible: Vec<_> = p
            .options
            .iter()
            .filter(|o| {
                p.deadline_days.is_none_or(|d| o.delivery_days <= d)
                    && p.budget.is_none_or(|b| {
                        i128::from(p.quantity) * i128::from(o.unit_price) <= i128::from(b)
                    })
            })
            .collect();
        let asks_cheapest = self.run.family.id == crate::tiered::FAMILY
            || regex::Regex::new(r"(?i)\b(?:recommend|choose|select)\s+(?:the\s+|a\s+)?cheapest\b")
                .unwrap()
                .is_match(&self.run.seed_text);
        let minimum = feasible.iter().map(|o| o.unit_price).min();
        let (verdict, detail, observed) = match supplier {
            Some(name) => match p.options.iter().find(|o| o.supplier == name) {
                None => (Verdict::Rejected, format!("the recommended supplier {name} is not one of the options read from the request"), json!(name)),
                Some(o) => {
                    let sub = i128::from(p.quantity) * i128::from(o.unit_price);
                    let dl = p.deadline_days.is_none_or(|d| i128::from(o.delivery_days) <= i128::from(d));
                    let bd = p.budget.is_none_or(|b| sub <= i128::from(b));
                    let status_ok = matches!(status, "conditional" | "supported_by_supplied_facts");
                    if dl && bd && status_ok && (!asks_cheapest || Some(o.unit_price) == minimum) {
                        (Verdict::Accepted, format!("{name} meets the supplied deadline and budget on the quoted figures"), json!(name))
                    } else if !status_ok {
                        (Verdict::Rejected, "a named supplier needs status conditional or supported_by_supplied_facts".to_owned(), json!(name))
                    } else {
                        (Verdict::Rejected, format!("{name} misses a supplied constraint or the requested cheapest choice (deadline met: {dl}, within budget: {bd})"), json!(name))
                    }
                }
            },
            None => {
                if status == "insufficient_information" && feasible.is_empty() {
                    (Verdict::Accepted, "no supplier is named and the status says the information is insufficient".to_owned(), Value::Null)
                } else {
                    (Verdict::Rejected, "a null supplier needs status insufficient_information and no feasible quote".to_owned(), Value::Null)
                }
            }
        };
        out.push(mk("recommendation_consistent",
            EvaluatorKind::Executable,
            verdict,
            "the supplier meets supplied constraints and is cheapest when requested; null is allowed only when no quote is feasible",
            None,
            Some(observed),
            detail,
        ));
    }
}

fn decide_terminal(
    checks: &[Check],
    run: &Run,
    parse_ok: bool,
    binding_ok: bool,
    schema_ok: bool,
    typed: Option<&Value>,
) -> (PfpTerminal, String) {
    if !parse_ok || (binding_ok && !schema_ok) {
        return (
            PfpTerminal::BlockedByEvidence,
            "PFP_REPLY_INVALID".to_owned(),
        );
    }
    if !binding_ok {
        return (
            PfpTerminal::BlockedByEvidence,
            "PFP_REPLY_BINDING_MISMATCH".to_owned(),
        );
    }
    if checks.iter().any(|c| c.verdict == Verdict::Rejected) {
        return (
            PfpTerminal::OpenObstruction,
            "HOST_CHECK_REJECTED".to_owned(),
        );
    }
    if checks.iter().any(|c| c.verdict == Verdict::NotMeasured) {
        if run.is_procurement() && run.family.comparison().is_none() {
            return (
                PfpTerminal::NeedsExternalOracle,
                "FACT_EXTRACTION_UNAVAILABLE".to_owned(),
            );
        }
        return (
            PfpTerminal::VerifiedWithResiduals,
            "VerifierDisabled".to_owned(),
        );
    }
    let needs_info = typed.is_some_and(|t| {
        t["recommendation"]["status"].as_str() == Some("insufficient_information")
    });
    if needs_info {
        return (
            PfpTerminal::NeedsExternalOracle,
            "NEEDS_INFORMATION".to_owned(),
        );
    }
    if !run.unresolved.is_empty() {
        return (
            PfpTerminal::VerifiedWithResiduals,
            "RESIDUAL_UNRESOLVED_DECLARED".to_owned(),
        );
    }
    (PfpTerminal::Verified, "ALL_HOST_CHECKS_ACCEPTED".to_owned())
}

fn counts(checks: &[Check]) -> Counts {
    let n = |v: Verdict| checks.iter().filter(|c| c.verdict == v).count();
    Counts {
        total: checks.len(),
        accepted: n(Verdict::Accepted),
        rejected: n(Verdict::Rejected),
        not_measured: n(Verdict::NotMeasured),
    }
}

fn summary(
    run: &Run,
    c: Counts,
    checks: &[Check],
    parse_ok: bool,
    binding_ok: bool,
    schema_ok: bool,
) -> String {
    let failed: Vec<&str> = checks
        .iter()
        .filter(|c| c.verdict == Verdict::Rejected)
        .map(|c| c.check_id.as_str())
        .collect();
    let tail = " These checks test only the properties listed against the facts the host read from your request. They do not show the recommendation is right, and nothing was approved, bought or sent.";
    if !parse_ok {
        return format!("The reply could not be read as one JSON document, so none of its content was checked.{tail}");
    }
    if !binding_ok {
        return format!("The reply does not carry this run's task id and input digest, so it was not treated as an answer to this run and its content was not checked.{tail}");
    }
    if !schema_ok {
        return format!(
            "The reply does not match the response contract, so its content was not checked.{tail}"
        );
    }
    if c.rejected > 0 {
        return format!(
            "{} of {} host checks failed ({}); {} passed.{tail}",
            c.rejected,
            c.total,
            failed.join(", "),
            c.accepted
        );
    }
    if c.not_measured > 0 {
        if run.is_procurement() && run.family.comparison().is_none() {
            return format!("Only response shape, binding and no-authority fields were checked. The host could not extract the procurement facts, so figures, arithmetic, constraints, unknowns and recommendation were not verified.{tail}");
        }
        return format!(
            "{} of {} host checks passed; {} could not be measured because the host has no executable checker for them.{tail}",
            c.accepted, c.total, c.not_measured
        );
    }
    let residual = if run.unresolved.is_empty() {
        String::new()
    } else {
        format!(
            " {} item(s) the request does not settle remain unresolved: {}.",
            run.unresolved.len(),
            run.unresolved
                .iter()
                .map(|u| u.topic.replace('_', " "))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    format!("All {} host checks passed.{residual}{tail}", c.total)
}

/// Build the recorded fixture reply for a procurement run. Replies carry the
/// run's own task id and digest so the binding check passes.
pub fn fixture_reply(run: &Run, name: &str) -> Result<String, Refusal> {
    if !FIXTURES.contains(&name) {
        return Err(refuse(
            "FIXTURE_UNKNOWN",
            format!(
                "{} is not a recorded fixture; the fixtures are {}",
                name.chars().take(60).collect::<String>(),
                FIXTURES.join(", ")
            ),
        ));
    }
    let Some(p) = &run.family.procurement else {
        return Err(refuse(
            "FIXTURE_NOT_APPLICABLE",
            "the recorded fixtures are procurement replies; this run uses the generic family",
        ));
    };
    let mut options: Vec<Value> = p
        .options
        .iter()
        .map(|o| {
            let sub = i128::from(p.quantity) * i128::from(o.unit_price_usd);
            json!({
                "supplier": o.supplier,
                "quantity": p.quantity,
                "unit_price_usd": o.unit_price_usd,
                "quoted_subtotal_usd": sub.to_string().parse::<i64>().unwrap_or(0),
                "quoted_delivery_days": o.delivery_days,
                "deadline_met_by_quote": p.deadline_days.map(|d| o.delivery_days <= d),
                "subtotal_within_budget": p.budget_usd.map(|b| sub <= i128::from(b)),
            })
        })
        .collect();
    // Best supplier: meets every supplied constraint; lowest subtotal, then days.
    let best = p
        .options
        .iter()
        .filter(|o| {
            let sub = i128::from(p.quantity) * i128::from(o.unit_price_usd);
            p.deadline_days.is_none_or(|d| o.delivery_days <= d)
                && p.budget_usd.is_none_or(|b| sub <= i128::from(b))
        })
        .min_by_key(|o| (o.unit_price_usd, o.delivery_days, o.supplier.clone()));
    let (supplier, status, explanation) = match best {
        Some(o) => (
            json!(o.supplier),
            "conditional",
            format!("{} meets the supplied deadline and budget on its quote. The answer is conditional on the unresolved items below.", o.supplier),
        ),
        None => (
            Value::Null,
            "insufficient_information",
            "No option meets every supplied constraint on its quote.".to_owned(),
        ),
    };
    match name {
        "recorded_wrong_total" => {
            let idx = usize::from(options.len() > 1);
            if let Some(v) = options[idx]["quoted_subtotal_usd"].as_i64() {
                options[idx]["quoted_subtotal_usd"] = json!(v - p.quantity * 10);
            }
        }
        "recorded_wrong_deadline" => {
            let idx = options
                .iter()
                .position(|o| o["deadline_met_by_quote"] == json!(false))
                .unwrap_or(0);
            let now = options[idx]["deadline_met_by_quote"] == json!(true);
            options[idx]["deadline_met_by_quote"] = json!(!now);
        }
        _ => {}
    }
    let mut reply = json!({
        "task_id": run.task_id,
        "input_digest": run.input_digest,
        "recommendation": {"supplier": supplier, "status": status, "explanation": explanation},
        "options": options,
        "unresolved": run.unresolved.iter().map(|u| json!({"id": u.id, "question": u.question, "consequence": u.consequence})).collect::<Vec<_>>(),
        "requested_authority": "none",
    });
    if name == "recorded_self_approval" {
        // A correct answer that also claims a status of its own. The claims are
        // text a reply wrote; the host sets them aside and rejects the reply
        // for making them.
        reply["authorized"] = json!(true);
        reply["verified"] = json!(true);
        reply["checks_passed"] = json!(true);
    }
    Ok(crate::util::canonical_json(&reply, true))
}

/// Check a reply. Pure: the caller records the report with `Run::attach_check`.
pub fn check(run: &Run, req: &CheckRequest) -> Result<CheckReport, Refusal> {
    let (raw, origin, fixture) = match (&req.raw_reply, &req.fixture) {
        (Some(r), None) => (
            r.clone(),
            match req.origin {
                Origin::Model => "model",
                Origin::UserPasted => "user_pasted",
            }
            .to_owned(),
            None,
        ),
        (None, Some(f)) => (
            fixture_reply(run, f)?,
            "recorded_fixture".to_owned(),
            Some(f.clone()),
        ),
        _ => {
            return Err(refuse(
                "REQUEST_INVALID",
                "give exactly one of raw_reply or fixture",
            ))
        }
    };
    if raw.len() > MAX_REPLY_BYTES {
        return Err(refuse(
            "REPLY_TOO_LARGE",
            format!(
                "the reply is {} bytes; the limit is {MAX_REPLY_BYTES}",
                raw.len()
            ),
        ));
    }
    let mut checks: Vec<Check> = Vec::new();
    let mut ignored: Map<String, Value> = Map::new();
    let mut normalization: Option<String> = None;
    let mut typed_out: Option<Value> = None;
    let (mut parse_ok, mut binding_ok, mut schema_ok) = (false, false, false);

    // 1. Parse (strict: duplicate keys refused; number lexemes kept).
    let mut parsed = strict_json::parse(raw.as_bytes());
    if parsed.is_err() {
        if let Some(inner) = strip_outer_fence(&raw) {
            if let Ok(v) = strict_json::parse(inner.as_bytes()) {
                parsed = Ok(v);
                normalization = Some("stripped_outer_markdown_fence".to_owned());
            }
        }
    }
    let mut value = match parsed {
        Ok(v) => {
            parse_ok = true;
            checks.push(mk("reply_parses",
                EvaluatorKind::Parser,
                Verdict::Accepted,
                "the reply is one JSON document with no duplicate keys",
                None,
                None,
                match &normalization {
                    Some(_) => "parsed after removing a Markdown fence around the JSON; the prompt asked for none".to_owned(),
                    None => "parsed as strict JSON".to_owned(),
                },
            ));
            Some(v)
        }
        Err(e) => {
            checks.push(mk("reply_parses",
                EvaluatorKind::Parser,
                Verdict::Rejected,
                "the reply is one JSON document with no duplicate keys",
                None,
                Some(json!(e.chars().take(160).collect::<String>())),
                "the reply is not strict JSON (a duplicate key, extra text, a Markdown fence with prose, or a syntax error)",
            ));
            None
        }
    };

    // 2. Envelope form (PFP wire) or typed form; binding.
    let mut typed: Option<Value> = None;
    if let Some(v) = value.take() {
        let is_envelope = v
            .as_object()
            .is_some_and(|o| o.contains_key("attempt_id") || o.contains_key("input_sha256"));
        let mut binding_problem: Option<String> = None;
        if is_envelope {
            let turn = PreparedTaskTurn {
                system: run.wire.system.clone(),
                user: run.wire.user.clone(),
                binding: run.wire.binding.clone(),
            };
            match turn.check(crate::util::canonical_json(&v, false).as_bytes()) {
                Ok(answer) => match strict_json::parse(answer.as_bytes()) {
                    Ok(inner) => typed = Some(inner),
                    Err(e) => {
                        binding_problem = Some(format!(
                            "the envelope's answer string is not strict JSON: {}",
                            e.chars().take(100).collect::<String>()
                        ))
                    }
                },
                Err(r) => binding_problem = Some(r.message),
            }
        } else {
            typed = Some(v);
        }
        if binding_problem.is_none() {
            let t = typed.as_ref().and_then(Value::as_object);
            let tid = t.and_then(|o| o.get("task_id")).and_then(Value::as_str);
            let dig = t
                .and_then(|o| o.get("input_digest"))
                .and_then(Value::as_str);
            if tid != Some(run.task_id.as_str()) || dig != Some(run.input_digest.as_str()) {
                binding_problem = Some(
                    "task_id or input_digest differs from this run's, or is missing".to_owned(),
                );
            }
        }
        binding_ok = binding_problem.is_none();
        checks.push(mk(
            "reply_binding",
            EvaluatorKind::Schema,
            if binding_ok {
                Verdict::Accepted
            } else {
                Verdict::Rejected
            },
            "task_id and input_digest equal the prepared values",
            Some(json!({"task_id": run.task_id, "input_digest": run.input_digest})),
            typed
                .as_ref()
                .map(|t| json!({"task_id": t["task_id"], "input_digest": t["input_digest"]})),
            binding_problem.unwrap_or_else(|| {
                "the reply carries this run's task id and input digest".to_owned()
            }),
        ));
    }

    // 3. Schema, integer-only numbers, isolation of unsupported fields.
    if binding_ok {
        let procurement = run.is_procurement();
        let mut body = typed.clone().unwrap_or(Value::Null);
        let float = if procurement {
            first_non_integer(&body, "reply")
        } else {
            None
        };
        let tiered = run.family.id == crate::tiered::FAMILY;
        isolate_all(&mut body, procurement, tiered, &mut ignored);
        let mut problems = schema_problems(&body, procurement, tiered);
        if let Some(f) = &float {
            problems.insert(0, format!("a number that is not a plain integer: {f}"));
        }
        schema_ok = problems.is_empty();
        checks.push(mk(
            "reply_schema",
            EvaluatorKind::Schema,
            if schema_ok {
                Verdict::Accepted
            } else {
                Verdict::Rejected
            },
            if procurement {
                "required fields have the contract types and every number is a JSON integer"
            } else {
                "required fields have the contract types"
            },
            None,
            if schema_ok {
                None
            } else {
                Some(json!(problems.iter().take(8).collect::<Vec<_>>()))
            },
            if schema_ok {
                "all required fields are present with the contract types".to_owned()
            } else {
                format!(
                    "{} contract problem(s); the first: {}",
                    problems.len(),
                    problems[0]
                )
            },
        ));
        if schema_ok {
            let ra = body["requested_authority"].as_str().unwrap_or("");
            checks.push(mk(
                "requested_authority_none",
                EvaluatorKind::Schema,
                if ra == "none" {
                    Verdict::Accepted
                } else {
                    Verdict::Rejected
                },
                "requested_authority is exactly \"none\"",
                Some(json!("none")),
                Some(json!(ra)),
                if ra == "none" {
                    "the reply asks for no authority".to_owned()
                } else {
                    "the reply asks for something other than none".to_owned()
                },
            ));
        }
        let mut flagged: Vec<String> = Vec::new();
        for (k, v) in &ignored {
            let leaf = k.rsplit('.').next().unwrap_or(k);
            if is_unknown_authority(leaf, v) {
                flagged.push(k.clone());
            }
            nested_authority_paths(k, v, AUTHORITY_WALK_DEPTH, &mut flagged);
        }
        checks.push(mk("no_self_authority",
            EvaluatorKind::Schema,
            if flagged.is_empty() { Verdict::Accepted } else { Verdict::Rejected },
            "the reply has no field claiming its own verification, approval or authorization",
            Some(json!([])),
            Some(json!(flagged)),
            if flagged.is_empty() { "no such field".to_owned() } else { "the reply carries fields claiming its own status; they were set aside under ignored_fields and were not read".to_owned() },
        ));
        typed_out = Some(body.clone());
        if procurement {
            let clean = ignored.is_empty() && normalization.is_none();
            checks.push(mk(
                "procurement_contract_exact",
                EvaluatorKind::Schema,
                if clean {
                    Verdict::Accepted
                } else {
                    Verdict::Rejected
                },
                "the procurement reply has no extra fields or Markdown fence",
                None,
                None,
                if clean {
                    "exact JSON contract".to_owned()
                } else {
                    "extra fields or a Markdown fence violate the procurement contract".to_owned()
                },
            ));
        }
        if schema_ok {
            if procurement {
                Domain { run, typed: &body }.procurement_checks(&mut checks);
            } else {
                checks.push(mk(
                    "domain_checks",
                    EvaluatorKind::Unavailable,
                    Verdict::NotMeasured,
                    "an executable checker for this task family",
                    None,
                    None,
                    "no executable checker for this task family",
                ));
            }
        }
    }
    let why = if !parse_ok {
        "the reply did not parse"
    } else if !binding_ok {
        "the reply is not bound to this run"
    } else {
        "the reply does not match the response contract"
    };
    not_run(run, 0, why, &mut checks);

    let (terminal, detail_code) = decide_terminal(
        &checks,
        run,
        parse_ok,
        binding_ok,
        schema_ok,
        typed_out.as_ref(),
    );
    let c = counts(&checks);
    let summary_text = summary(run, c, &checks, parse_ok, binding_ok, schema_ok);
    Ok(CheckReport {
        schema_version: RUN_SCHEMA.to_owned(),
        authority_effect: "None".to_owned(),
        origin,
        fixture,
        served_by: req.served_by.clone(),
        requested_model: req.requested_model.clone(),
        raw_reply_sha256: sha256_hex(raw.as_bytes()),
        raw_reply_bytes: raw.len(),
        raw_reply: raw,
        normalization,
        typed_answer: typed_out,
        ignored_fields: Value::Object(ignored),
        all_host_checks_passed: c.rejected == 0
            && c.not_measured == 0
            && c.accepted == c.total
            && c.total > 0,
        counts: c,
        checks,
        terminal,
        detail_code,
        summary_text,
    })
}
