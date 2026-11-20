//! JSON requests and answers for the tree-cochain host actions.
//! AuthorityEffect: None.
//!
//! Rationals travel as strings (`"3"`, `"-3/2"`); edges as `[u, v]`; claims as
//! ordered `[u, v, q]` rows; ordered maps as `[key, value]` rows, because the
//! answer object itself sorts its keys. Errors are `CODE: message`.

use crate::tree_cochain::{
    prompt_guidance, solve_gradient, vertex_potentials, Cochain, CochainCarrier, CochainRefusal,
    CochainResult, Cycle, Edge, Term,
};
use crate::tree_cochain_loop::{retraction_evidence, run_loop, scaled_triads, Hook};
use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Map, Value};
use std::str::FromStr;

/// Every action this module answers.
pub const ACTIONS: [&str; 8] = [
    "pfp_cochain_spanning_tree",
    "pfp_cochain_fundamental_cycles",
    "pfp_cochain_holonomy",
    "pfp_cochain_potentials",
    "pfp_cochain_solve_gradient",
    "pfp_cochain_retraction_loop",
    "pfp_retraction_triads",
    "pfp_retraction_evidence",
];

fn wire(message: impl Into<String>) -> CochainRefusal {
    CochainRefusal::new("WIRE_SHAPE", message)
}

fn object<'a>(
    value: &'a Value,
    name: &str,
    allowed: &[&str],
) -> CochainResult<&'a Map<String, Value>> {
    let map = value
        .as_object()
        .ok_or_else(|| wire(format!("{name} must be an object")))?;
    if let Some(key) = map.keys().find(|k| !allowed.contains(&k.as_str())) {
        return Err(wire(format!("unknown {name} field: {key}")));
    }
    Ok(map)
}

fn field<'a>(map: &'a Map<String, Value>, key: &str) -> CochainResult<&'a Value> {
    map.get(key).ok_or_else(|| wire(format!("missing {key}")))
}

fn text(value: &Value, name: &str) -> CochainResult<String> {
    value
        .as_str()
        .map(str::to_owned)
        .ok_or_else(|| wire(format!("{name} must be a string")))
}

fn array<'a>(value: &'a Value, name: &str) -> CochainResult<&'a Vec<Value>> {
    value
        .as_array()
        .ok_or_else(|| wire(format!("{name} must be an array")))
}

fn texts<const N: usize>(value: &Value, name: &str) -> CochainResult<[String; N]> {
    let items = array(value, name)?;
    if items.len() != N {
        return Err(wire(format!("{name} must have {N} entries")));
    }
    let mut out: [String; N] = std::array::from_fn(|_| String::new());
    for (slot, item) in out.iter_mut().zip(items) {
        *slot = text(item, name)?;
    }
    Ok(out)
}

fn edges(value: &Value, name: &str) -> CochainResult<Vec<Edge>> {
    array(value, name)?
        .iter()
        .map(|e| texts::<2>(e, name).map(|[u, v]| (u, v)))
        .collect()
}

fn integer(value: &Value, name: &str) -> CochainResult<i64> {
    value
        .as_i64()
        .filter(|_| !value.to_string().contains(['.', 'e', 'E']))
        .ok_or_else(|| wire(format!("{name} must be an integer")))
}

/// Parse `"n"` or `"n/d"` with `d > 0`, as Python's `str(Fraction)` writes it.
pub fn rational(value: &Value, name: &str) -> CochainResult<BigRational> {
    let s = value.as_str().ok_or_else(|| {
        CochainRefusal::new("RATIONAL_INVALID", format!("{name} must be a string"))
    })?;
    let bad = || {
        CochainRefusal::new(
            "RATIONAL_INVALID",
            format!("{name}: {s:?} is not a rational"),
        )
    };
    let digits = |t: &str| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit());
    let (num, den) = s.split_once('/').unwrap_or((s, "1"));
    if !digits(num.strip_prefix('-').unwrap_or(num)) || !digits(den) {
        return Err(bad());
    }
    let n = BigInt::from_str(num).map_err(|_| bad())?;
    let d = BigInt::from_str(den).map_err(|_| bad())?;
    if d == BigInt::from(0) {
        return Err(bad());
    }
    Ok(BigRational::new(n, d))
}

fn carrier(value: &Value) -> CochainResult<CochainCarrier> {
    let map = object(
        value,
        "carrier",
        &["complex_id", "vertices", "edges", "faces"],
    )?;
    let vertices = array(field(map, "vertices")?, "vertices")?
        .iter()
        .map(|v| text(v, "vertex"))
        .collect::<CochainResult<Vec<_>>>()?;
    let faces = array(field(map, "faces")?, "faces")?
        .iter()
        .map(|f| texts::<3>(f, "face"))
        .collect::<CochainResult<Vec<_>>>()?;
    CochainCarrier::new(
        text(field(map, "complex_id")?, "complex_id")?,
        vertices,
        edges(field(map, "edges")?, "edges")?,
        faces,
    )
}

fn claims(value: &Value) -> CochainResult<Cochain> {
    let rows = array(value, "claims")?;
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let items = array(row, "claim")?;
        if items.len() != 3 {
            return Err(wire("claim must be [u, v, q]"));
        }
        out.push((
            (text(&items[0], "claim")?, text(&items[1], "claim")?),
            rational(&items[2], "claim value")?,
        ));
    }
    Ok(Cochain::from_entries(out))
}

fn cycles(value: &Value) -> CochainResult<Vec<Cycle>> {
    array(value, "cycles")?
        .iter()
        .map(|c| {
            array(c, "cycle")?
                .iter()
                .map(|t| {
                    let items = array(t, "term")?;
                    let sign = items.get(2).map(|s| integer(s, "sign")).transpose()?;
                    match (items.len(), sign) {
                        (3, Some(s @ (-1 | 1))) => {
                            Ok((text(&items[0], "term")?, text(&items[1], "term")?, s as i8))
                        }
                        _ => Err(wire("term must be [u, v, 1 or -1]")),
                    }
                })
                .collect::<CochainResult<Vec<Term>>>()
        })
        .collect()
}

fn root(map: &Map<String, Value>) -> CochainResult<Option<String>> {
    match map.get("root") {
        None | Some(Value::Null) => Ok(None),
        Some(v) => text(v, "root").map(Some),
    }
}

fn q(value: &BigRational) -> Value {
    Value::String(value.to_string())
}

fn edges_json(edges: &[Edge]) -> Value {
    Value::Array(edges.iter().map(|(u, v)| json!([u, v])).collect())
}

fn cycles_json(cycles: &[Cycle]) -> Value {
    Value::Array(
        cycles
            .iter()
            .map(|c| Value::Array(c.iter().map(|(u, v, s)| json!([u, v, s])).collect()))
            .collect(),
    )
}

fn claims_json(cochain: &Cochain) -> Value {
    Value::Array(
        cochain
            .entries()
            .iter()
            .map(|((u, v), x)| json!([u, v, q(x)]))
            .collect(),
    )
}

fn keyed<V: Clone>(rows: impl IntoIterator<Item = (String, V)>) -> Vec<(String, V)> {
    let mut out: Vec<(String, V)> = Vec::new();
    for (key, value) in rows {
        match out.iter_mut().find(|(k, _)| *k == key) {
            Some(slot) => slot.1 = value,
            None => out.push((key, value)),
        }
    }
    out
}

fn spanning_tree(payload: &Value) -> CochainResult<Value> {
    let map = object(payload, "payload", &["carrier", "root"])?;
    let c = carrier(field(map, "carrier")?)?;
    let (tree, chords) = c.spanning_tree(root(map)?.as_deref())?;
    Ok(json!({"tree_edges": edges_json(&tree), "chord_edges": edges_json(&chords)}))
}

fn fundamental_cycles(payload: &Value) -> CochainResult<Value> {
    let map = object(
        payload,
        "payload",
        &["carrier", "tree_edges", "chord_edges"],
    )?;
    let c = carrier(field(map, "carrier")?)?;
    let found = c.fundamental_cycles(
        &edges(field(map, "tree_edges")?, "tree_edges")?,
        &edges(field(map, "chord_edges")?, "chord_edges")?,
    )?;
    Ok(json!({"cycles": cycles_json(&found)}))
}

fn holonomy(payload: &Value) -> CochainResult<Value> {
    let map = object(payload, "payload", &["claims", "cycles"])?;
    let cochain = claims(field(map, "claims")?)?;
    let found = cycles(field(map, "cycles")?)?;
    let each: Vec<Value> = found.iter().map(|c| q(&cochain.holonomy(c))).collect();
    Ok(json!({"holonomies": each, "holonomy_sum": q(&cochain.holonomy_sum(&found))}))
}

fn potentials(payload: &Value) -> CochainResult<Value> {
    let map = object(
        payload,
        "payload",
        &["carrier", "tree_edges", "claims", "root"],
    )?;
    let c = carrier(field(map, "carrier")?)?;
    let found = vertex_potentials(
        &c,
        &edges(field(map, "tree_edges")?, "tree_edges")?,
        &claims(field(map, "claims")?)?,
        root(map)?.as_deref(),
    )?;
    let rows: Vec<Value> = found.iter().map(|(v, p)| json!([v, q(p)])).collect();
    Ok(json!({"potentials": rows}))
}

fn gradient(payload: &Value) -> CochainResult<Value> {
    let map = object(payload, "payload", &["carrier", "claims"])?;
    let c = carrier(field(map, "carrier")?)?;
    let g = solve_gradient(&c, &claims(field(map, "claims")?)?)?;
    let arrow = |(u, v): &Edge| format!("{u}->{v}");
    let repairs = keyed(g.repairs.iter().map(|r| {
        let delta = g
            .chord_deltas
            .lookup(&r.chord.0, &r.chord.1)
            .unwrap_or(&r.delta);
        (
            arrow(&r.chord),
            json!({"current": q(&r.current), "target": q(&r.target), "delta": q(delta)}),
        )
    }));
    let suggested = keyed(g.repaired.entries().iter().map(|(e, x)| (arrow(e), q(x))));
    Ok(json!({
        "complex_id": c.complex_id,
        "vertex_count": c.vertices.len(),
        "edge_count": c.edges.len(),
        "cycle_rank": c.cycle_rank(),
        "tree_edges": edges_json(&g.tree),
        "chord_edges": edges_json(&g.chords),
        "vertex_potentials": g.potentials.iter().map(|(v, p)| json!([v, q(p)])).collect::<Vec<_>>(),
        "cycle_holonomies": g.cycle_holonomies.iter().map(|(n, r)| json!([n, q(r)])).collect::<Vec<_>>(),
        "chord_gradient_deltas": claims_json(&g.chord_deltas),
        "repaired_cochain": claims_json(&g.repaired),
        "holonomy_sum_before": q(&g.holonomy_sum_before),
        "holonomy_sum_after": q(&g.holonomy_sum_after),
        "is_exact_coboundary": g.is_exact_coboundary(),
        "hint_payload": {
            "move_type": "CUT",
            "complex_id": c.complex_id,
            "cycle_rank": c.cycle_rank(),
            "spanning_tree_edges": g.tree.iter().map(arrow).collect::<Vec<_>>(),
            "chord_edges": g.chords.iter().map(arrow).collect::<Vec<_>>(),
            "chord_repairs": repairs.into_iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
            "suggested_cut_claims": suggested.into_iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
        },
        "prompt_guidance": prompt_guidance(&c, &g),
    }))
}

fn hook(value: Option<&Value>) -> CochainResult<Option<Hook>> {
    let Some(value) = value.filter(|v| !v.is_null()) else {
        return Ok(None);
    };
    let keys = [
        "enabled",
        "stationary_loop_threshold",
        "inject_mode",
        "stationary_loops",
        "turns_evaluated",
        "injections_count",
    ];
    let map = object(value, "hook", &keys)?;
    Ok(Some(Hook {
        enabled: field(map, "enabled")?
            .as_bool()
            .ok_or_else(|| wire("hook.enabled must be a boolean"))?,
        stationary_loop_threshold: integer(field(map, "stationary_loop_threshold")?, "threshold")?,
        inject_mode: text(field(map, "inject_mode")?, "inject_mode")?,
        stationary_loops: integer(field(map, "stationary_loops")?, "stationary_loops")?,
        turns_evaluated: integer(field(map, "turns_evaluated")?, "turns_evaluated")?,
        injections_count: integer(field(map, "injections_count")?, "injections_count")?,
    }))
}

fn retraction_loop(payload: &Value) -> CochainResult<Value> {
    let map = object(
        payload,
        "payload",
        &["task_id", "carrier", "claims", "mode", "max_turns", "hook"],
    )?;
    let task_id = text(field(map, "task_id")?, "task_id")?;
    let mode = text(field(map, "mode")?, "mode")?;
    let c = carrier(field(map, "carrier")?)?;
    let cochain = claims(field(map, "claims")?)?;
    let max_turns = integer(field(map, "max_turns")?, "max_turns")?;
    let given = hook(map.get("hook"))?;
    let mut active = given.clone().unwrap_or_else(|| Hook::default_for(&mode));
    let r = run_loop(&task_id, &c, &cochain, &mode, max_turns, &mut active)?;
    let turns: Vec<Value> = r
        .turns
        .iter()
        .map(|t| {
            json!({
                "turn_index": t.turn_index,
                "move_type": t.move_type,
                "claims_snapshot": t.claims_snapshot.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
                "holonomy_sum": q(&t.holonomy_sum),
                "is_descent": t.is_descent,
                "is_exact": t.is_exact,
                "stationary_loop_detected": t.stationary_loop_detected,
                "hook_injected": t.hook_injected,
            })
        })
        .collect();
    let receipt = json!({
        "task_id": r.task_id,
        "complex_id": c.complex_id,
        "vertex_count": c.vertices.len(),
        "edge_count": c.edges.len(),
        "cycle_rank": c.cycle_rank(),
        "mode": r.mode,
        "turns_count": r.turns_count,
        "initial_holonomy_sum": q(&r.initial_holonomy_sum),
        "final_holonomy_sum": q(&r.final_holonomy_sum),
        "stationary_loops": r.stationary_loops,
        "terminal_verdict": r.terminal_verdict,
        "loop_prevented": r.loop_prevented,
        "injections_count": r.injections_count,
        "turns": turns,
        "evidence_sha256": r.evidence_sha256,
        "claim_hygiene": r.claim_hygiene.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>(),
        "authority_effect": "None",
    });
    let hook_out = given.map(|_| {
        json!({
            "stationary_loops": active.stationary_loops,
            "turns_evaluated": active.turns_evaluated,
            "injections_count": active.injections_count,
        })
    });
    Ok(json!({"receipt": receipt, "hook": hook_out}))
}

fn triads(payload: &Value) -> CochainResult<Value> {
    let map = object(payload, "payload", &["scores"])?;
    let rows = array(field(map, "scores")?, "scores")?;
    let mut scores = Vec::with_capacity(rows.len());
    let mut counts = Vec::with_capacity(rows.len());
    for row in rows {
        let items = array(row, "score")?;
        if items.len() != 3 {
            return Err(wire("score must be [gamma_2, phi_1, defect_count]"));
        }
        scores.push((
            rational(&items[0], "gamma_2")?,
            rational(&items[1], "phi_1")?,
        ));
        let count = integer(&items[2], "defect_count")?;
        if count < 0 {
            return Err(wire("defect_count must be non-negative"));
        }
        counts.push(count);
    }
    let (scale, scaled) = scaled_triads(&scores)?;
    let out: Vec<Value> = scaled
        .iter()
        .zip(counts)
        .map(|((g, p), n)| json!({"gamma_2": g.to_string(), "phi_1": p.to_string(), "defect_count": n}))
        .collect();
    Ok(json!({"scale": scale.to_string(), "triads": out}))
}

fn evidence(payload: &Value) -> CochainResult<Value> {
    let map = object(payload, "payload", &["record"])?;
    Ok(json!({"evidence_sha256": retraction_evidence(field(map, "record")?)?}))
}

/// Answer one action. The error string is `CODE: message`.
pub fn answer(action: &str, payload: &Value) -> Result<Value, CochainRefusal> {
    match action {
        "pfp_cochain_spanning_tree" => spanning_tree(payload),
        "pfp_cochain_fundamental_cycles" => fundamental_cycles(payload),
        "pfp_cochain_holonomy" => holonomy(payload),
        "pfp_cochain_potentials" => potentials(payload),
        "pfp_cochain_solve_gradient" => gradient(payload),
        "pfp_cochain_retraction_loop" => retraction_loop(payload),
        "pfp_retraction_triads" => triads(payload),
        "pfp_retraction_evidence" => evidence(payload),
        other => Err(CochainRefusal::new(
            "UNSUPPORTED_ACTION",
            format!("unsupported tree-cochain action: {other}"),
        )),
    }
}
