//! Smallest typed planar tree from ordered input ports to a goal port. AuthorityEffect: None.
//!
//! Moved from the Python resolver (`resolver_support.compose`). The search is the
//! same: every tree of at most `max_ops` ops whose root yields the goal and whose
//! leaves are an ordered sub-sequence of the inputs (each input used at most once).
//! The answer has the fewest ops; ties go to the tree whose Python-default
//! `json.dumps(sort_keys=True)` text sorts first. A refusal is a decided result
//! (`status: REFUSED`), not a transport failure. The goldens in
//! `tests/omega_operads/fixtures/compose_goldens.json` were frozen from the Python.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_COMPOSE_OPS: i64 = 4;
pub const MAX_COMPOSE_INPUTS: usize = 128;

#[derive(Clone, Deserialize, Serialize)]
struct Inventory {
    #[serde(default)]
    subcolours: BTreeMap<String, Vec<String>>,
    skills: Vec<Skill>,
}

#[derive(Clone, Deserialize, Serialize)]
struct Skill {
    ops: Vec<Op>,
    #[serde(default)]
    anti_ops: Vec<Guard>,
}

#[derive(Clone, Deserialize, Serialize)]
struct Op {
    op_id: String,
    #[serde(default)]
    inputs: Vec<String>,
    output: String,
    #[serde(default)]
    binding: Option<Value>,
}

#[derive(Clone, Deserialize, Serialize)]
struct Guard {
    op_id: String,
    guards: String,
}

/// A planar wiring: an input port, or an op applied to sub-wirings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(String),
    Node(String, Vec<Tree>),
}

impl Tree {
    pub fn to_json(&self) -> Value {
        match self {
            Tree::Leaf(port) => Value::String(port.clone()),
            Tree::Node(op, args) => {
                json!({"op": op, "args": args.iter().map(Tree::to_json).collect::<Vec<_>>()})
            }
        }
    }

    fn ops(&self, out: &mut Vec<String>) {
        if let Tree::Node(op, args) = self {
            out.push(op.clone());
            args.iter().for_each(|a| a.ops(out));
        }
    }

    fn leaves(&self, out: &mut Vec<String>) {
        match self {
            Tree::Leaf(port) => out.push(port.clone()),
            Tree::Node(_, args) => args.iter().for_each(|a| a.leaves(out)),
        }
    }

    /// The text Python's `json.dumps(wire_json(tree), sort_keys=True)` writes.
    fn python_key(&self) -> String {
        match self {
            Tree::Leaf(port) => python_str(port),
            Tree::Node(op, args) => {
                let inner: Vec<String> = args.iter().map(Tree::python_key).collect();
                format!(
                    "{{\"args\": [{}], \"op\": {}}}",
                    inner.join(", "),
                    python_str(op)
                )
            }
        }
    }
}

/// Python `json.dumps` of a string with the default `ensure_ascii=True`.
fn python_str(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Python `repr` of one string.
pub(crate) fn python_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `repr` of a list of strings, as an f-string writes `{inputs}`.
pub(crate) fn python_list_repr(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| python_repr(s)).collect();
    format!("[{}]", parts.join(", "))
}

type Avail = BTreeMap<String, i64>;
type Found = (Tree, Avail, i64);

fn add(a: &Avail, b: &Avail) -> Avail {
    let mut out = a.clone();
    for (k, v) in b {
        *out.entry(k.clone()).or_insert(0) += v;
    }
    out.retain(|_, v| *v > 0);
    out
}

fn sub(a: &Avail, b: &Avail) -> Avail {
    let mut out = a.clone();
    for (k, v) in b {
        *out.entry(k.clone()).or_insert(0) -= v;
    }
    out.retain(|_, v| *v > 0);
    out
}

fn candidates(
    port: &str,
    avail: &Avail,
    budget: i64,
    by_output: &BTreeMap<String, Vec<Op>>,
) -> Vec<Found> {
    let mut out = Vec::new();
    if avail.get(port).copied().unwrap_or(0) > 0 {
        out.push((
            Tree::Leaf(port.to_owned()),
            Avail::from([(port.to_owned(), 1)]),
            0,
        ));
    }
    if budget <= 0 {
        return out;
    }
    for op in by_output.get(port).map(Vec::as_slice).unwrap_or(&[]) {
        for (args, used, count) in fill(&op.inputs, avail, budget - 1, by_output) {
            out.push((Tree::Node(op.op_id.clone(), args), used, count + 1));
        }
    }
    out
}

fn fill(
    slots: &[String],
    avail: &Avail,
    budget: i64,
    by_output: &BTreeMap<String, Vec<Op>>,
) -> Vec<(Vec<Tree>, Avail, i64)> {
    let Some((first, rest)) = slots.split_first() else {
        return vec![(Vec::new(), Avail::new(), 0)];
    };
    let mut out = Vec::new();
    for (head, used, count) in candidates(first, avail, budget, by_output) {
        for (tail, tail_used, tail_count) in
            fill(rest, &sub(avail, &used), budget - count, by_output)
        {
            let mut args = vec![head.clone()];
            args.extend(tail);
            out.push((args, add(&used, &tail_used), count + tail_count));
        }
    }
    out
}

fn refused(code: &str, message: String) -> Value {
    json!({"status": "REFUSED", "code": code, "message": message})
}

fn collect_unique_ops(inventory: &Inventory) -> Result<BTreeMap<String, Op>, String> {
    let mut all_ops: BTreeMap<String, Op> = BTreeMap::new();
    for skill in &inventory.skills {
        for op in &skill.ops {
            if all_ops.insert(op.op_id.clone(), op.clone()).is_some() {
                return Err(format!("duplicate op_id {}", op.op_id));
            }
        }
    }
    Ok(all_ops)
}

/// Filter an inventory down to the backward-reachable ops/skills needed for `goal`
/// (and declared `inputs`), refusing duplicate `op_id`s fail-closed.
pub fn slice_inventory_for_goal(
    inventory_json: &str,
    inputs: &[String],
    goal: &str,
) -> Result<String, String> {
    let inventory: Inventory =
        serde_json::from_str(inventory_json).map_err(|e| format!("INVENTORY_INVALID: {e}"))?;
    let all_ops =
        collect_unique_ops(&inventory).map_err(|msg| format!("DUPLICATE_OPERATION: {msg}"))?;

    let mut needed: BTreeSet<String> = BTreeSet::new();
    needed.insert(goal.to_owned());
    loop {
        let before = needed.len();
        for op in all_ops.values() {
            if needed.contains(&op.output) {
                needed.extend(op.inputs.iter().cloned());
            }
        }
        if needed.len() == before {
            break;
        }
    }
    let _ = inputs;

    let mut skills = Vec::new();
    for skill in inventory.skills {
        let ops: Vec<Op> = skill
            .ops
            .into_iter()
            .filter(|op| needed.contains(&op.output))
            .collect();
        if !ops.is_empty() {
            let kept_ids: BTreeSet<&str> = ops.iter().map(|o| o.op_id.as_str()).collect();
            let anti_ops: Vec<Guard> = skill
                .anti_ops
                .into_iter()
                .filter(|g| kept_ids.contains(g.guards.as_str()))
                .collect();
            skills.push(Skill { ops, anti_ops });
        }
    }
    let sliced = Inventory {
        subcolours: inventory.subcolours,
        skills,
    };
    serde_json::to_string(&sliced).map_err(|e| format!("INVENTORY_SERIALIZE_FAILED: {e}"))
}

/// Slice an inventory to the backward-reachable cone of `goal`, then delegate to [`compose`]
/// while keeping `MAX_COMPOSE_OPS` and `MAX_COMPOSE_INPUTS` intact.
pub fn compose_sliced(
    inventory_json: &str,
    inputs: &[String],
    goal: &str,
    max_ops: &Value,
    bound_only: bool,
) -> Result<Value, String> {
    let sliced = match slice_inventory_for_goal(inventory_json, inputs, goal) {
        Ok(s) => s,
        Err(e) if e.starts_with("DUPLICATE_OPERATION: ") => {
            return Ok(refused(
                "DUPLICATE_OPERATION",
                e.trim_start_matches("DUPLICATE_OPERATION: ").to_owned(),
            ));
        }
        Err(e) => return Err(e),
    };
    compose(&sliced, inputs, goal, max_ops, bound_only)
}

/// Compose over a decoded inventory. `max_ops` is the raw JSON value so a
/// non-integer is refused the way Python refused `type(max_ops) is not int`.
pub fn compose(
    inventory_json: &str,
    inputs: &[String],
    goal: &str,
    max_ops: &Value,
    bound_only: bool,
) -> Result<Value, String> {
    let inventory: Inventory =
        serde_json::from_str(inventory_json).map_err(|e| format!("INVENTORY_INVALID: {e}"))?;
    let all_ops = match collect_unique_ops(&inventory) {
        Ok(ops) => ops,
        Err(msg) => return Ok(refused("DUPLICATE_OPERATION", msg)),
    };
    let mut ports: BTreeSet<String> = BTreeSet::new();
    for op in all_ops.values() {
        ports.extend(op.inputs.iter().cloned());
        ports.insert(op.output.clone());
    }
    for (colour, subs) in &inventory.subcolours {
        ports.extend(subs.iter().map(|s| format!("{colour}.{s}")));
    }
    let unknown: BTreeSet<&str> = inputs
        .iter()
        .map(String::as_str)
        .chain(std::iter::once(goal))
        .filter(|p| !ports.contains(*p))
        .collect();
    if !unknown.is_empty() {
        let names: Vec<&str> = unknown.into_iter().collect();
        return Ok(refused(
            "UNKNOWN_PORT",
            format!("no op takes or yields {}", names.join(", ")),
        ));
    }
    let budget = match max_ops.as_i64() {
        Some(n)
            if max_ops.is_number()
                && (0..=MAX_COMPOSE_OPS).contains(&n)
                && inputs.len() <= MAX_COMPOSE_INPUTS =>
        {
            n
        }
        _ => {
            return Ok(refused(
                "COMPOSITION_LIMIT",
                "max_ops must be0..4; at most128 ordered inputs".to_owned(),
            ))
        }
    };
    let mut by_output: BTreeMap<String, Vec<Op>> = BTreeMap::new();
    for op in all_ops.values() {
        let bound = match &op.binding {
            None | Some(Value::Null) => false,
            Some(Value::String(s)) => !s.is_empty(),
            Some(_) => true,
        };
        if bound || !bound_only {
            by_output
                .entry(op.output.clone())
                .or_default()
                .push(op.clone());
        }
    }
    let mut avail = Avail::new();
    for port in inputs {
        *avail.entry(port.clone()).or_insert(0) += 1;
    }
    let mut found: Vec<(i64, String, Tree)> = Vec::new();
    for (tree, _used, count) in candidates(goal, &avail, budget, &by_output) {
        let mut leaves = Vec::new();
        tree.leaves(&mut leaves);
        let mut remaining = inputs.iter();
        if !leaves
            .iter()
            .all(|leaf| remaining.any(|available| available == leaf))
        {
            continue;
        }
        let key = tree.python_key();
        found.push((count, key, tree));
    }
    let Some(best) = found
        .iter()
        .min_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)))
        .map(|f| f.2.clone())
    else {
        let scope = if bound_only { "bound ops" } else { "ops" };
        return Ok(refused(
            "NO_ADMISSIBLE_PATH",
            format!(
                "no tree of at most {budget} {scope} takes {} to {goal}",
                python_list_repr(inputs)
            ),
        ));
    };
    let mut leaves = Vec::new();
    best.leaves(&mut leaves);
    let mut ops = Vec::new();
    best.ops(&mut ops);
    let mut used_counts = Avail::new();
    for leaf in &leaves {
        *used_counts.entry(leaf.clone()).or_insert(0) += 1;
    }
    let mut unused = Vec::new();
    for port in inputs {
        match used_counts.get_mut(port) {
            Some(n) if *n > 0 => *n -= 1,
            _ => unused.push(port.clone()),
        }
    }
    let used_ops: BTreeSet<&String> = ops.iter().collect();
    let mut anti: Vec<String> = inventory
        .skills
        .iter()
        .flat_map(|s| s.anti_ops.iter())
        .filter(|a| used_ops.contains(&a.guards))
        .map(|a| a.op_id.clone())
        .collect();
    anti.sort();
    Ok(json!({
        "status": "COMPOSED",
        "goal": goal,
        "wire": best.to_json(),
        "ops": ops,
        "leaves": leaves,
        "unused_inputs": unused,
        "anti_ops": anti,
        "alternatives": found.len() - 1,
    }))
}

/// Runtime entry: `{inventory_json, inputs, goal, max_ops, bound_only}`.
pub fn compose_request(payload: &Value) -> Result<Value, String> {
    let text = payload
        .get("inventory_json")
        .and_then(Value::as_str)
        .ok_or("COMPOSE_REQUEST_INVALID: inventory_json must be text")?;
    let inputs: Vec<String> = payload
        .get("inputs")
        .and_then(Value::as_array)
        .and_then(|items| {
            items
                .iter()
                .map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .ok_or("COMPOSE_REQUEST_INVALID: inputs must be a list of port names")?;
    let goal = payload
        .get("goal")
        .and_then(Value::as_str)
        .ok_or("COMPOSE_REQUEST_INVALID: goal must be a port name")?;
    let bound_only = match payload.get("bound_only") {
        None => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err("COMPOSE_REQUEST_INVALID: bound_only must be a boolean".into()),
    };
    let max_ops = payload
        .get("max_ops")
        .cloned()
        .unwrap_or(json!(MAX_COMPOSE_OPS));
    compose(text, &inputs, goal, &max_ops, bound_only)
}

#[cfg(test)]
mod tests {
    use super::*;

    const INV: &str = r#"{"schema_version":"omega.oewas.op_inventory.v2","skills":[{"ops":[
        {"op_id":"pair","inputs":["Code","Code"],"output":"Audit","binding":null},
        {"op_id":"b","inputs":["Paper"],"output":"Code","binding":"x"},
        {"op_id":"a","inputs":["Paper"],"output":"Code","binding":null}],
        "anti_ops":[{"op_id":"g","guards":"pair"}]}]}"#;

    fn run(inputs: &[&str], goal: &str, max_ops: Value, bound_only: bool) -> Value {
        let inputs: Vec<String> = inputs.iter().map(|s| s.to_string()).collect();
        compose(INV, &inputs, goal, &max_ops, bound_only).unwrap()
    }

    #[test]
    fn fewest_ops_then_first_key_wins() {
        let out = run(&["Paper", "Code"], "Audit", json!(4), false);
        assert_eq!(out["status"], "COMPOSED");
        assert_eq!(out["ops"], json!(["pair", "a"]));
        assert_eq!(out["anti_ops"], json!(["g"]));
        assert_eq!(out["alternatives"], 1);
    }

    #[test]
    fn bound_only_drops_unbound_ops() {
        let out = run(&["Paper", "Code"], "Audit", json!(4), true);
        assert_eq!(out["code"], "NO_ADMISSIBLE_PATH");
        assert_eq!(
            out["message"],
            "no tree of at most 4 bound ops takes ['Paper', 'Code'] to Audit"
        );
    }

    #[test]
    fn refusal_order_unknown_port_then_limit() {
        assert_eq!(
            run(&["Nope"], "Audit", json!(9), false)["code"],
            "UNKNOWN_PORT"
        );
        assert_eq!(
            run(&["Code"], "Audit", json!(9), false)["code"],
            "COMPOSITION_LIMIT"
        );
        assert_eq!(
            run(&["Code"], "Audit", json!(true), false)["code"],
            "COMPOSITION_LIMIT"
        );
    }

    #[test]
    fn python_key_matches_default_dumps() {
        let t = Tree::Node(
            "p".into(),
            vec![Tree::Leaf("C\u{e9}".into()), Tree::Node("q".into(), vec![])],
        );
        assert_eq!(
            t.python_key(),
            "{\"args\": [\"C\\u00e9\", {\"args\": [], \"op\": \"q\"}], \"op\": \"p\"}"
        );
    }

    #[test]
    fn compose_refuses_duplicate_op_id() {
        let dup_inv = r#"{"skills":[
            {"ops":[{"op_id":"dup","inputs":["Code"],"output":"Audit","binding":"x"}]},
            {"ops":[{"op_id":"dup","inputs":["Paper"],"output":"Audit","binding":"y"}]}
        ]}"#;
        let out = compose(dup_inv, &["Code".into()], "Audit", &json!(4), false).unwrap();
        assert_eq!(out["status"], "REFUSED");
        assert_eq!(out["code"], "DUPLICATE_OPERATION");
        let sliced =
            compose_sliced(dup_inv, &["Code".into()], "Audit", &json!(4), false).unwrap();
        assert_eq!(sliced["status"], "REFUSED");
        assert_eq!(sliced["code"], "DUPLICATE_OPERATION");
    }

    #[test]
    fn compose_sliced_prunes_irrelevant_ops_and_preserves_result() {
        let noisy_inv = r#"{"skills":[
            {"ops":[{"op_id":"pair","inputs":["Code","Code"],"output":"Audit","binding":null},
                    {"op_id":"b","inputs":["Paper"],"output":"Code","binding":"x"},
                    {"op_id":"a","inputs":["Paper"],"output":"Code","binding":null}],
             "anti_ops":[{"op_id":"g","guards":"pair"}]},
            {"ops":[{"op_id":"noise","inputs":["Proof"],"output":"Ledger","binding":"z"}],
             "anti_ops":[{"op_id":"ng","guards":"noise"}]}
        ]}"#;
        let inputs = vec!["Paper".to_owned(), "Code".to_owned()];
        let sliced = slice_inventory_for_goal(noisy_inv, &inputs, "Audit").unwrap();
        assert!(!sliced.contains("\"noise\""));
        assert!(!sliced.contains("\"ng\""));
        let full_out = compose(noisy_inv, &inputs, "Audit", &json!(4), false).unwrap();
        let sliced_out = compose_sliced(noisy_inv, &inputs, "Audit", &json!(4), false).unwrap();
        assert_eq!(sliced_out, full_out);
        assert_eq!(sliced_out["status"], "COMPOSED");
    }
}
