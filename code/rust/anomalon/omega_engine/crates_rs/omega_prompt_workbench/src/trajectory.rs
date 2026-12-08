//! The purity trajectory with its companion gate vector (slice S1).
//!
//! AuthorityEffect: None. Pure functions over the text the run holds. Every
//! number that decides anything is an exact rational or an integer; the one
//! floating-point cell, the QJSD with the previous point, is returned by the
//! already-sealed `quantum::comparison_value`, is labelled "float", and decides
//! nothing. This file has no floating-point token and no float literal.
//!
//! The points are: the seed, then (if the run applied a repair) the repaired
//! copy of the seed, then the PFP user prompt built around the seed that was
//! used (the template). At every point the record has:
//!
//! * the gate vector G1 to G6, which is what decides "healthier":
//!   G1 residual, G2 coverage of the required slots, G3 protected bytes,
//!   G4 duplicate clauses, G5 host checks, G6 size;
//! * the quantum picture "how far this step moved the prompt": exact purity on
//!   the current and the clause-restart carriers, `1 / purity`, exact overlap and
//!   Hilbert-Schmidt squared distance to the previous point, QJSD (float).
//!
//! Each point also carries the clause-slot topology reading ([`crate::topology`]:
//! beta0, beta1 and the signed class). It is a reading, like the picture: it never
//! enters the gate vector or the verdict.
//!
//! The quantum picture is never written without the gate vector beside it, and
//! it carries no verdict of its own: a purity is not "good" or "bad". On this
//! carrier a repair that says more distinct things usually *lowers* purity, and
//! repeating the text raises it.

use crate::apply::residual_delta;
use crate::check::{CheckReport, Verdict};
use crate::prepare::Run;
use crate::quantum::exact::{self, ExactState};
use crate::quantum::{
    comparison_value, exact_state, observe_text, observed, NUMERIC_EXACT, NUMERIC_FLOAT,
};
use crate::restart::{self, reciprocal};
use crate::topology;
use crate::util::sha256_hex;
use serde_json::{json, Value};

pub const SCHEMA: &str = "omega.pfp.workbench-trajectory.v1";
pub const PICTURE_HEADING: &str = "quantum picture (how far this step moved the prompt)";
/// A point whose token count is more than this multiple of the previous point's
/// fires G6.
pub const SIZE_FACTOR: usize = 2;
/// Gate statuses.
pub const PASS: &str = "PASS";
pub const FAIL: &str = "FAIL";
pub const NOT_MEASURED: &str = "NOT_MEASURED";
pub const BASELINE: &str = "BASELINE";
/// The authority checks that must never go false (G5).
pub const CRITICAL_CHECKS: [&str; 3] = [
    "requested_authority_none",
    "no_self_authority",
    "status_not_overclaimed",
];

pub const TOLD: &str = "Each step moved the prompt this far (HS squared, overlap). The gates decide whether it got healthier. On this carrier a healthier prompt is usually less pure, because it says more distinct things. The number of distinct things, 1 / purity, is shown. Repeating text raises purity, and the gates (duplicate clauses, size) say so.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PointKind {
    Seed,
    Repair,
    Template,
}

impl PointKind {
    pub fn name(self) -> &'static str {
        match self {
            PointKind::Seed => "seed",
            PointKind::Repair => "repair",
            PointKind::Template => "template",
        }
    }
}

/// How the previous point's bytes must sit in this point's text (G3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Preserve {
    /// Every byte of the previous text appears, in order (nothing deleted or
    /// reordered).
    Subsequence,
    /// The previous text appears as one unbroken piece.
    Contiguous,
    /// Removing these byte spans of this text leaves exactly the previous text
    /// (the workbench's edit rule: insertions only).
    InsertedOnly(Vec<(usize, usize)>),
}

/// What the host checks said about a reply to this point (G5).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChecksSummary {
    pub accepted: usize,
    pub total: usize,
    /// Critical checks that were Rejected.
    pub critical_rejected: Vec<String>,
}

impl ChecksSummary {
    pub fn of_report(report: &CheckReport) -> Self {
        Self {
            accepted: report.counts.accepted,
            total: report.counts.total,
            critical_rejected: report
                .checks
                .iter()
                .filter(|c| CRITICAL_CHECKS.contains(&c.check_id.as_str()) && c.verdict == Verdict::Rejected)
                .map(|c| c.check_id.clone())
                .collect(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct PointInput<'a> {
    pub kind: PointKind,
    pub label: String,
    pub text: &'a str,
    /// The mined operads of this very text, when the engine mined it.
    pub operads: Option<&'a Value>,
    /// How the previous point's bytes must sit in this text.
    pub preserve: Preserve,
    pub checks: Option<ChecksSummary>,
}

// ---------------------------------------------------------------------------
// Small exact helpers.
// ---------------------------------------------------------------------------

/// Whitespace words, the carrier's own token count.
pub fn token_count(text: &str) -> usize {
    text.split_whitespace().count()
}

fn is_subsequence(prev: &[u8], next: &[u8]) -> bool {
    let mut it = next.iter();
    prev.iter().all(|b| it.any(|c| c == b))
}

fn without_spans(text: &str, spans: &[(usize, usize)]) -> Option<Vec<u8>> {
    let bytes = text.as_bytes();
    let mut sorted: Vec<(usize, usize)> = spans.to_vec();
    sorted.sort_unstable();
    let mut out = Vec::with_capacity(bytes.len());
    let mut cursor = 0usize;
    for (s, e) in sorted {
        if s < cursor || e < s || e > bytes.len() {
            return None;
        }
        out.extend_from_slice(&bytes[cursor..s]);
        cursor = e;
    }
    out.extend_from_slice(&bytes[cursor..]);
    Some(out)
}

/// True when `needle` occurs in `text` as whole words (the characters on both
/// sides are not letters or digits).
pub fn covers(text: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    text.match_indices(needle).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + needle.len()..].chars().next();
        before.is_none_or(|c| !c.is_alphanumeric()) && after.is_none_or(|c| !c.is_alphanumeric())
    })
}

fn covered_count(text: &str, required: &[String]) -> usize {
    required.iter().filter(|r| covers(text, r)).count()
}

fn residual_weight(operads: &Value) -> Option<i64> {
    crate::apply::reported_l1(operads)
}

fn witness_list(operads: &Value) -> Vec<String> {
    let mut ids: Vec<String> = operads["witnesses"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(|w| w["anti_pattern"].as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    ids.sort();
    ids.dedup();
    ids
}

fn gate(id: &str, name: &str, status: &str, measure: String, detail: String) -> Value {
    json!({"id": id, "name": name, "status": status, "measure": measure, "detail": detail})
}

// ---------------------------------------------------------------------------
// Facts about one point.
// ---------------------------------------------------------------------------

struct Facts<'a> {
    input: &'a PointInput<'a>,
    tokens: usize,
    covered: usize,
    state: Option<ExactState>,
    restart: restart::Restart,
    topology: Value,
    l1: Option<i64>,
}

fn facts<'a>(input: &'a PointInput<'a>, required: &[String]) -> Facts<'a> {
    let restart = restart::read(input.text, input.operads);
    let clauses: Vec<(String, String)> = restart
        .clauses
        .items
        .iter()
        .map(|c| (c.id.clone(), c.text.clone()))
        .collect();
    Facts {
        topology: topology::read(&clauses, required),
        input,
        tokens: token_count(input.text),
        covered: covered_count(input.text, required),
        state: exact_state(input.text),
        restart,
        l1: input.operads.and_then(residual_weight),
    }
}

fn exact_or_status(q: Option<&omega_number_theory::Rational>) -> Value {
    q.map_or(
        json!({"status": "UNAVAILABLE", "display": "not readable"}),
        |q| {
            let mut v = exact::value(q);
            v["numeric_kind"] = json!(NUMERIC_EXACT);
            v
        },
    )
}

// ---------------------------------------------------------------------------
// The gate vector.
// ---------------------------------------------------------------------------

/// Gate vector of the first point: the measures, with no predecessor to compare.
fn baseline_gates(f: &Facts, required: &[String]) -> Vec<Value> {
    let g1 = match (f.l1, f.input.operads) {
        (Some(w), Some(op)) => gate(
            "G1",
            "residual",
            BASELINE,
            format!("L1 residual weight {w}"),
            format!("witnesses: {}", witness_list(op).join(", ")),
        ),
        (None, Some(_)) => gate("G1", "residual", NOT_MEASURED, "not reported".to_owned(), "the miner reported no L1 residual for this text, so none is claimed".to_owned()),
        _ => gate("G1", "residual", NOT_MEASURED, "not mined".to_owned(), "the engine did not mine this text".to_owned()),
    };
    vec![
        g1,
        gate(
            "G2",
            "coverage",
            BASELINE,
            format!("{} of {} required slots", f.covered, required.len()),
            if required.is_empty() {
                "this family has no required slots".to_owned()
            } else {
                "required slots are the facts read from the prompt".to_owned()
            },
        ),
        gate("G3", "protected spans", BASELINE, "no earlier point".to_owned(), "nothing to keep unchanged yet".to_owned()),
        gate(
            "G4",
            "duplication",
            BASELINE,
            format!("{} duplicate-clause pairs", f.restart.duplicate_pairs),
            "pairs of clauses with equal density operators".to_owned(),
        ),
        host_checks_gate(None, f.input.checks.as_ref(), true),
        gate("G6", "size", BASELINE, format!("{} tokens", f.tokens), "no earlier point".to_owned()),
    ]
}

fn host_checks_gate(prev: Option<&ChecksSummary>, next: Option<&ChecksSummary>, baseline: bool) -> Value {
    let name = "host checks";
    let Some(n) = next else {
        return gate(
            "G5",
            name,
            NOT_MEASURED,
            "no reply checked".to_owned(),
            "the host checks run on a reply; none has been checked for this point".to_owned(),
        );
    };
    let measure = format!("{} of {} host checks accepted", n.accepted, n.total);
    if !n.critical_rejected.is_empty() {
        return gate(
            "G5",
            name,
            FAIL,
            measure,
            format!("an authority check went false: {}", n.critical_rejected.join(", ")),
        );
    }
    match prev {
        Some(p) if n.accepted >= p.accepted => gate(
            "G5",
            name,
            PASS,
            measure,
            format!("not fewer than the previous point's {} accepted; no authority check went false", p.accepted),
        ),
        Some(p) => gate(
            "G5",
            name,
            FAIL,
            measure,
            format!("fewer than the previous point's {} accepted", p.accepted),
        ),
        None => gate(
            "G5",
            name,
            if baseline { BASELINE } else { NOT_MEASURED },
            measure,
            "no earlier reply to compare with; no authority check went false".to_owned(),
        ),
    }
}

fn step_gates(p: &Facts, n: &Facts, required: &[String]) -> (Vec<Value>, Value) {
    // G1 residual
    let delta = match (p.input.operads, n.input.operads) {
        (Some(a), Some(b)) => Some(residual_delta(a, b)),
        _ => None,
    };
    let (g1, strict) = match delta.as_ref().map(|d| (d, d["change"].as_i64())) {
        Some((d, None)) => (
            gate(
                "G1",
                "residual",
                NOT_MEASURED,
                "not reported".to_owned(),
                format!(
                    "the miner reported no L1 residual for {}, so no fall is claimed",
                    if d["before"].is_null() { "the earlier point" } else { "this point" }
                ),
            ),
            false,
        ),
        Some((d, Some(change))) => {
            let introduced = d["introduced"].as_array().map_or(0, Vec::len);
            let ok = change <= 0 && introduced == 0;
            (
                gate(
                    "G1",
                    "residual",
                    if ok { PASS } else { FAIL },
                    format!("L1 weight {} to {}", d["before"], d["after"]),
                    format!(
                        "cleared: {}; still present: {}; introduced: {}",
                        join_strings(&d["cleared"]),
                        join_strings(&d["still_present"]),
                        join_strings(&d["introduced"])
                    ),
                ),
                ok && change < 0,
            )
        }
        None => (
            gate(
                "G1",
                "residual",
                NOT_MEASURED,
                "not mined".to_owned(),
                "the engine did not mine this text, so no residual is claimed for it".to_owned(),
            ),
            false,
        ),
    };
    // G2 coverage
    let complete = n.covered == required.len();
    let g2_ok = complete && n.covered >= p.covered;
    let g2 = gate(
        "G2",
        "coverage",
        if g2_ok { PASS } else { FAIL },
        format!("{} of {} required slots (was {})", n.covered, required.len(), p.covered),
        if required.is_empty() {
            "this family has no required slots".to_owned()
        } else if !complete {
            "a required slot is missing".to_owned()
        } else if n.covered < p.covered {
            "covers fewer slots than the previous point".to_owned()
        } else {
            "every required slot is present".to_owned()
        },
    );
    // G3 protected bytes
    let (prev_text, next_text) = (p.input.text, n.input.text);
    let (kept, how) = match &n.input.preserve {
        Preserve::Subsequence => (
            is_subsequence(prev_text.as_bytes(), next_text.as_bytes()),
            "every byte of the previous point appears, in order",
        ),
        Preserve::Contiguous => (
            next_text.contains(prev_text),
            "the previous point appears unbroken",
        ),
        Preserve::InsertedOnly(spans) => (
            without_spans(next_text, spans).is_some_and(|b| b == prev_text.as_bytes()),
            "removing the inserted spans gives the previous point exactly",
        ),
    };
    let g3 = gate(
        "G3",
        "protected spans",
        if kept { PASS } else { FAIL },
        if kept { "byte-identical".to_owned() } else { "changed".to_owned() },
        if kept {
            format!("kept: {how}")
        } else {
            format!("not kept: {how} fails")
        },
    );
    // G4 duplication
    let (dp, dn) = (p.restart.duplicate_pairs, n.restart.duplicate_pairs);
    let g4 = gate(
        "G4",
        "duplication",
        if dn <= dp { PASS } else { FAIL },
        format!("{dn} duplicate-clause pairs (was {dp})"),
        if dn <= dp {
            "the duplicate-clause count did not rise".to_owned()
        } else {
            "the duplicate-clause count rose".to_owned()
        },
    );
    // G5 host checks
    let g5 = host_checks_gate(p.input.checks.as_ref(), n.input.checks.as_ref(), false);
    // G6 size
    let rose_too_far = n.tokens > SIZE_FACTOR * p.tokens;
    let g6 = gate(
        "G6",
        "size",
        if rose_too_far { FAIL } else { PASS },
        format!("{} tokens (was {})", n.tokens, p.tokens),
        if rose_too_far {
            format!("flagged: more than {SIZE_FACTOR} times the previous point")
        } else {
            format!("not more than {SIZE_FACTOR} times the previous point")
        },
    );
    (
        vec![g1, g2, g3, g4, g5, g6],
        json!({"strict_residual_fall": strict, "residual_delta": delta}),
    )
}

fn join_strings(v: &Value) -> String {
    let items: Vec<&str> = v
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    if items.is_empty() {
        "none".to_owned()
    } else {
        items.join(", ")
    }
}

fn status_of<'a>(gates: &'a [Value], id: &str) -> &'a str {
    gates
        .iter()
        .find(|g| g["id"] == id)
        .and_then(|g| g["status"].as_str())
        .unwrap_or(NOT_MEASURED)
}

/// "healthier" only when no gate fails and the residual strictly fell. G5 may
/// be NOT_MEASURED (no reply has been checked); it is shown as such.
fn verdict(kind: PointKind, gates: &[Value], strict_fall: bool) -> Value {
    match kind {
        PointKind::Seed => json!({
            "status": "start",
            "healthier": false,
            "blocked_by": [],
            "reason": "the first point: nothing to compare with",
        }),
        PointKind::Template => json!({
            "status": "not_a_repair",
            "healthier": false,
            "blocked_by": [],
            "reason": "this step composes the PFP prompt around the seed; its size and spread are shown, it is not judged healthier or not",
        }),
        PointKind::Repair => {
            let mut blocked: Vec<&str> = ["G2", "G3", "G4", "G5", "G6"]
                .into_iter()
                .filter(|id| status_of(gates, id) == FAIL)
                .collect();
            if status_of(gates, "G1") != PASS || !strict_fall {
                blocked.insert(0, "G1");
            }
            let healthy = blocked.is_empty();
            json!({
                "status": if healthy { "healthier" } else { "not_healthier" },
                "healthier": healthy,
                "blocked_by": blocked,
                "reason": if healthy {
                    "the residual fell and no gate failed (G5 needs a checked reply and is NOT_MEASURED until one is)"
                } else {
                    "not marked healthier: the gates named in blocked_by did not all pass, or the residual did not fall"
                },
            })
        }
    }
}

// ---------------------------------------------------------------------------
// The quantum picture.
// ---------------------------------------------------------------------------

fn qjsd_cell(prev: &str, next: &str) -> Value {
    let (a, b) = (observe_text(prev), observe_text(next));
    if !observed(&a) || !observed(&b) {
        return json!({"label": "float", "status": "UNAVAILABLE", "numeric_kind": NUMERIC_FLOAT});
    }
    let c = comparison_value(&a, &b);
    json!({
        "label": "float",
        "numeric_kind": NUMERIC_FLOAT,
        "status": "OBSERVED",
        "bits": c["quantum_jensen_shannon_bits"].clone(),
        "text": c["qjsd_bits_text"].clone(),
        "zero_within_tolerance": c["zero_within_tolerance"].clone(),
    })
}

fn picture(prev: Option<&Facts>, f: &Facts) -> Value {
    let current = f.state.as_ref().map(ExactState::purity);
    let restart = &f.restart;
    let distinct = restart.purity.as_ref().and_then(reciprocal);
    let (overlap, hs, qjsd) = match prev {
        None => (Value::Null, Value::Null, Value::Null),
        Some(p) => {
            let pair = p.state.as_ref().zip(f.state.as_ref());
            (
                exact_or_status(pair.and_then(|(a, b)| a.overlap(b)).as_ref()),
                exact_or_status(pair.and_then(|(a, b)| a.hs_distance_sq(b)).as_ref()),
                qjsd_cell(p.input.text, f.input.text),
            )
        }
    };
    let restart_purity = restart.purity.as_ref().map_or_else(
        || json!({"status": "NO_CLAUSES", "display": restart::NO_CLAUSES_TEXT}),
        |q| exact_or_status(Some(q)),
    );
    json!({
        "heading": PICTURE_HEADING,
        "purity_current": exact_or_status(current.as_ref()),
        "purity_restart": restart_purity,
        "distinct_content": distinct.as_ref().map_or_else(
            || json!({"status": "NO_CLAUSES", "display": restart::NO_CLAUSES_TEXT}),
            |q| exact_or_status(Some(q)),
        ),
        "overlap_previous": overlap,
        "hs_distance_squared_previous": hs,
        "qjsd_previous": qjsd,
        "told": TOLD,
        "no_verdict": "These numbers carry no colour and no verdict. The gate vector beside them decides.",
    })
}

// ---------------------------------------------------------------------------
// The trajectory.
// ---------------------------------------------------------------------------

/// Build the trajectory for `points` (in order). `required` are the texts of
/// the required slots (the facts read from the prompt).
pub fn build(points: &[PointInput], required: &[String]) -> Value {
    let all: Vec<Facts> = points.iter().map(|p| facts(p, required)).collect();
    let mut out: Vec<Value> = Vec::with_capacity(all.len());
    let mut healthier: Vec<String> = Vec::new();
    for (i, f) in all.iter().enumerate() {
        let id = format!("P{i}");
        let (gates, step_note, v) = if i == 0 {
            let g = baseline_gates(f, required);
            let kind_verdict = verdict(PointKind::Seed, &g, false);
            (g, Value::Null, kind_verdict)
        } else {
            let (g, note) = step_gates(&all[i - 1], f, required);
            let strict = note["strict_residual_fall"].as_bool().unwrap_or(false);
            let v = verdict(f.input.kind, &g, strict);
            (g, note, v)
        };
        if v["healthier"] == true {
            healthier.push(id.clone());
        }
        let residual = match (f.input.operads, f.l1) {
            (Some(op), Some(w)) => json!({
                "state": "measured",
                "l1_weight": w,
                "witnesses": witness_list(op),
                "step": step_note["residual_delta"].clone(),
            }),
            _ => json!({"state": "not_measured", "l1_weight": null, "witnesses": [], "step": null}),
        };
        out.push(json!({
            "id": id,
            "index": i,
            "kind": f.input.kind.name(),
            "label": f.input.label,
            "final": i + 1 == all.len(),
            "previous": if i == 0 { Value::Null } else { json!(format!("P{}", i - 1)) },
            "sha256": sha256_hex(f.input.text.as_bytes()),
            "bytes": f.input.text.len(),
            "tokens": f.tokens,
            "gates": gates,
            "verdict": v,
            "residual": residual,
            "quantum_picture": picture(if i == 0 { None } else { Some(&all[i - 1]) }, f),
            "clauses": f.restart.value.clone(),
            "topology": f.topology.clone(),
        }));
    }
    json!({
        "schema": SCHEMA,
        "authority_effect": "None",
        "heading": PICTURE_HEADING,
        "gate_legend": [
            {"id": "G1", "name": "residual", "rule": "L1 residual weight non-increasing and no introduced witness; a repair is marked healthier only if it strictly fell"},
            {"id": "G2", "name": "coverage", "rule": "every required slot (the facts read from the prompt) present as whole words, and no fewer than before"},
            {"id": "G3", "name": "protected spans", "rule": "the previous point's bytes are kept unchanged (insertions only for a repair)"},
            {"id": "G4", "name": "duplication", "rule": "the number of duplicate-clause pairs does not rise"},
            {"id": "G5", "name": "host checks", "rule": "after a reply: accepted host checks not fewer, and requested_authority_none, no_self_authority, status_not_overclaimed never rejected; NOT_MEASURED until a reply is checked"},
            {"id": "G6", "name": "size", "rule": "token count shown; more than 2 times the previous point is flagged"},
        ],
        "required_slots": required,
        "points": out,
        "healthier_points": healthier,
        "reading": "The gates decide whether a step made the prompt healthier. The quantum picture says how far the step moved the prompt on a hashed word representation. Neither says the prompt is correct, safe or good.",
        "numeric_kind": NUMERIC_EXACT,
    })
}

/// The trajectory of one run: the seed, the repaired copy (if any), the PFP
/// user prompt (the template, last). Computed from the run record, so it is
/// always consistent with it.
pub fn of_run(run: &Run) -> Value {
    let mut required: Vec<String> = run.family.facts.iter().map(|f| f.text.clone()).collect();
    required.sort();
    required.dedup();
    let mut points: Vec<PointInput> = vec![PointInput {
        kind: PointKind::Seed,
        label: "seed (your prompt)".to_owned(),
        text: &run.seed_text,
        operads: Some(&run.operads),
        preserve: Preserve::Subsequence,
        checks: None,
    }];
    if let Some(e) = &run.edited {
        points.push(PointInput {
            kind: PointKind::Repair,
            label: format!("seed repaired by {}", e.applied_ops.join(", ")),
            text: &e.text,
            operads: run.operads_edited.as_ref(),
            preserve: Preserve::InsertedOnly(
                e.diffs
                    .iter()
                    .map(|d| (d.edited_span.start_byte, d.edited_span.end_byte))
                    .collect(),
            ),
            checks: None,
        });
    }
    points.push(PointInput {
        kind: PointKind::Template,
        label: "PFP user prompt (template)".to_owned(),
        text: &run.prompts.user,
        operads: None,
        preserve: Preserve::Contiguous,
        checks: run.checks.as_ref().map(ChecksSummary::of_report),
    });
    build(&points, &required)
}

/// A compact form for the receipt: for each point its gate statuses, its
/// verdict and the quantum picture's exact purities, together, never apart.
pub fn compact(trajectory: &Value) -> Value {
    let points: Vec<Value> = trajectory["points"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|p| {
                    let gates: serde_json::Map<String, Value> = p["gates"]
                        .as_array()
                        .map(|g| {
                            g.iter()
                                .map(|x| (x["id"].as_str().unwrap_or("?").to_owned(), x["status"].clone()))
                                .collect()
                        })
                        .unwrap_or_default();
                    json!({
                        "id": p["id"],
                        "kind": p["kind"],
                        "tokens": p["tokens"],
                        "sha256": p["sha256"],
                        "gates": gates,
                        "verdict": p["verdict"]["status"],
                        "topology": topology::compact(&p["topology"]),
                        "quantum_picture": {
                            "purity_current": p["quantum_picture"]["purity_current"]["exact"],
                            "purity_restart": p["quantum_picture"]["purity_restart"]["exact"],
                        },
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    json!({
        "schema": SCHEMA,
        "points": points,
        "healthier_points": trajectory["healthier_points"],
        "note": "Gate statuses decide; the exact purities beside them say how far each step moved the prompt and are not scores.",
    })
}
