//! The "next owed" frontier of the derivation DAG.
//!
//! An open obligation (status `OPEN_PROOF_OBLIGATION`) is *ready* when it has at least one
//! input (an incoming `derives`, `extends_to` or `motivates_bridge` edge) and every input
//! node is in the DERIVED bucket. Ready obligations never depend on each other (an input of
//! one would be an open obligation, so the other would not be ready), so the whole ready
//! set is one parallel wave. The next wave lists the open obligations whose inputs are all
//! DERIVED or ready: they become ready once the first wave lands, so they run in series
//! after it.
//!
//! Groups follow `dag/codex_spine.json`: the main line R1..R7 first, then the bands, then
//! unplaced nodes, then the B-INTAKE queue. Within a group the order is: more downstream
//! nodes unblocked first, then more DERIVED inputs, then id. The output is plain Markdown
//! and is deterministic, so `--check` can refuse a stale `dag/next_owed.md`.

use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};

const INPUT_KINDS: [&str; 3] = ["derives", "extends_to", "motivates_bridge"];
const GROUP_ORDER: [&str; 15] = [
    "R1", "R2", "R3", "R4", "R5", "R6", "R7", "B-PHYS", "B-GEO", "B-GOV", "B-AUDIT", "B-EXT",
    "B-BRANCH", "NONE", "B-INTAKE",
];
/// Rows printed per group; the intake queue is long, so only its head is listed.
const ROWS_PER_GROUP: usize = 40;
const ROWS_INTAKE: usize = 25;

pub struct Row {
    pub id: String,
    pub title: String,
    pub inputs: usize,
    pub unblocks: usize,
}

pub struct Frontier {
    /// Group key -> ready rows in print order.
    pub ready: BTreeMap<String, Vec<Row>>,
    /// Group key -> number of second-wave obligations.
    pub second_wave: BTreeMap<String, usize>,
    pub open_total: usize,
    pub blocked_total: usize,
}

fn group_rank(g: &str) -> usize {
    GROUP_ORDER.iter().position(|k| *k == g).unwrap_or(GROUP_ORDER.len())
}

pub fn frontier(dag: &J, spine: &J) -> Result<Frontier, String> {
    let nodes = dag.get("nodes").and_then(J::as_arr).ok_or("DAG has no nodes array")?;
    let edges = dag.get("edges").and_then(J::as_arr).ok_or("DAG has no edges array")?;
    let assignments = spine.get("assignments");

    let mut bucket: BTreeMap<&str, &str> = BTreeMap::new();
    let mut open: BTreeSet<&str> = BTreeSet::new();
    let mut title: BTreeMap<&str, &str> = BTreeMap::new();
    for n in nodes {
        let id = n.get("id").and_then(J::as_str).ok_or("node without id")?;
        bucket.insert(id, n.get("bucket").and_then(J::as_str).unwrap_or(""));
        title.insert(id, n.get("title").and_then(J::as_str).unwrap_or(""));
        if n.get("status_detail").and_then(J::as_str) == Some("OPEN_PROOF_OBLIGATION") {
            open.insert(id);
        }
    }
    let mut inputs: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut outputs: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for e in edges {
        let kind = e.get("kind").and_then(J::as_str).unwrap_or("");
        if !INPUT_KINDS.contains(&kind) {
            continue;
        }
        let (Some(f), Some(t)) = (e.get("from").and_then(J::as_str), e.get("to").and_then(J::as_str)) else {
            return Err("edge without from/to".into());
        };
        inputs.entry(t).or_default().insert(f);
        outputs.entry(f).or_default().insert(t);
    }
    let derived = |id: &str| bucket.get(id) == Some(&"DERIVED");
    let ready: BTreeSet<&str> = open
        .iter()
        .copied()
        .filter(|id| inputs.get(id).is_some_and(|p| !p.is_empty() && p.iter().all(|x| derived(x))))
        .collect();
    // Downstream reach through any input edge, counted once per node.
    let reach = |start: &str| -> usize {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(x) = stack.pop() {
            for y in outputs.get(x).into_iter().flatten() {
                if seen.insert(y) {
                    stack.push(y);
                }
            }
        }
        seen.len()
    };
    let group_of = |id: &str| -> String {
        assignments
            .and_then(|a| a.get(id))
            .and_then(J::as_str)
            .unwrap_or("NONE")
            .to_string()
    };
    let mut groups: BTreeMap<String, Vec<Row>> = BTreeMap::new();
    for id in &ready {
        groups.entry(group_of(id)).or_default().push(Row {
            id: id.to_string(),
            title: title.get(id).copied().unwrap_or("").to_string(),
            inputs: inputs.get(id).map_or(0, BTreeSet::len),
            unblocks: reach(id),
        });
    }
    for rows in groups.values_mut() {
        rows.sort_by(|a, b| {
            b.unblocks
                .cmp(&a.unblocks)
                .then(b.inputs.cmp(&a.inputs))
                .then(id_key(&a.id).cmp(&id_key(&b.id)))
        });
    }
    let mut second_wave: BTreeMap<String, usize> = BTreeMap::new();
    for id in open.iter().filter(|id| !ready.contains(*id)) {
        if inputs
            .get(id)
            .is_some_and(|p| !p.is_empty() && p.iter().all(|x| derived(x) || ready.contains(x)))
        {
            *second_wave.entry(group_of(id)).or_default() += 1;
        }
    }
    let blocked_total = open.len() - ready.len();
    Ok(Frontier { ready: groups, second_wave, open_total: open.len(), blocked_total })
}

/// Sort key that orders DER-9 before DER-10.
fn id_key(id: &str) -> (String, u64, String) {
    let (prefix, rest) = id.split_once('-').unwrap_or((id, ""));
    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
    let num = digits.parse().unwrap_or(u64::MAX);
    (prefix.to_string(), num, rest[digits.len()..].to_string())
}

fn one_line(s: &str, max: usize) -> String {
    let flat: String = s.split_whitespace().collect::<Vec<_>>().join(" ").replace('|', "/");
    if flat.chars().count() <= max {
        flat
    } else {
        let cut: String = flat.chars().take(max).collect();
        format!("{cut}…")
    }
}

pub fn render(f: &Frontier) -> String {
    let mut keys: Vec<&String> = f.ready.keys().chain(f.second_wave.keys()).collect();
    keys.sort_by_key(|k| (group_rank(k), (*k).clone()));
    keys.dedup();
    let ready_total: usize = f.ready.values().map(Vec::len).sum();
    let mut out = String::new();
    out.push_str("# Next owed\n\n");
    out.push_str("Generated from `dag/derivation_dag.json` and `dag/codex_spine.json` by\n");
    out.push_str("`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin next_owed`.\n");
    out.push_str("Do not edit by hand; `next_owed --check` refuses a stale copy.\n\n");
    out.push_str("An open obligation is ready when every input node (derives, extends_to or\n");
    out.push_str("motivates_bridge) is DERIVED. Ready obligations do not depend on each other, so\n");
    out.push_str("each group below can be worked in parallel. The second wave becomes ready once\n");
    out.push_str("the first lands. Start at the top: the main line first, then the bands, then intake.\n\n");
    out.push_str(&format!(
        "Open obligations: {}. Ready now: {}. Second wave: {}. Still blocked: {}.\n\n",
        f.open_total,
        ready_total,
        f.second_wave.values().sum::<usize>(),
        f.blocked_total - f.second_wave.values().sum::<usize>()
    ));
    out.push_str("| Group | Ready now | Second wave |\n|---|---:|---:|\n");
    for k in &keys {
        out.push_str(&format!(
            "| {} | {} | {} |\n",
            k,
            f.ready.get(*k).map_or(0, Vec::len),
            f.second_wave.get(*k).copied().unwrap_or(0)
        ));
    }
    for k in &keys {
        let Some(rows) = f.ready.get(*k) else { continue };
        let cap = if k.as_str() == "B-INTAKE" { ROWS_INTAKE } else { ROWS_PER_GROUP };
        out.push_str(&format!("\n## {k}\n\n| Node | Unblocks | Inputs | Title |\n|---|---:|---:|---|\n"));
        for r in rows.iter().take(cap) {
            out.push_str(&format!("| {} | {} | {} | {} |\n", r.id, r.unblocks, r.inputs, one_line(&r.title, 110)));
        }
        if rows.len() > cap {
            out.push_str(&format!("\n{} more ready in {k}.\n", rows.len() - cap));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dag(text: &str) -> J {
        J::parse(text).unwrap()
    }

    #[test]
    fn ready_needs_all_inputs_derived() {
        let d = dag(r#"{"nodes":[
            {"id":"DER-1","bucket":"DERIVED","status_detail":"LEAN4_VERIFIED","title":"a"},
            {"id":"OWE-1","bucket":"OWED","status_detail":"OPEN_PROOF_OBLIGATION","title":"b"},
            {"id":"OWE-2","bucket":"OWED","status_detail":"OPEN_PROOF_OBLIGATION","title":"c"},
            {"id":"OWE-3","bucket":"OWED","status_detail":"OPEN_PROOF_OBLIGATION","title":"d"},
            {"id":"OWE-4","bucket":"OWED","status_detail":"OPEN_PROOF_OBLIGATION","title":"no inputs"}],
          "edges":[
            {"from":"DER-1","to":"OWE-1","kind":"motivates_bridge"},
            {"from":"DER-1","to":"OWE-2","kind":"derives"},
            {"from":"OWE-1","to":"OWE-2","kind":"motivates_bridge"},
            {"from":"OWE-2","to":"OWE-3","kind":"extends_to"},
            {"from":"OWE-4","to":"DER-1","kind":"requires_admission"}]}"#);
        let spine = dag(r#"{"assignments":{"OWE-1":"R2"}}"#);
        let f = frontier(&d, &spine).unwrap();
        let ready: Vec<&str> = f.ready.values().flatten().map(|r| r.id.as_str()).collect();
        assert_eq!(ready, vec!["OWE-1"]);
        assert_eq!(f.ready["R2"][0].unblocks, 2);
        // OWE-2 waits only on OWE-1, so it is second wave; OWE-3 is further out.
        assert_eq!(f.second_wave.get("NONE"), Some(&1));
        assert_eq!(f.open_total, 4);
        assert!(render(&f).contains("| R2 | 1 | 0 |"));
    }

    #[test]
    fn id_order_is_numeric() {
        assert!(id_key("DER-9") < id_key("DER-10"));
        assert!(id_key("DER-10") < id_key("OWE-1"));
    }
}
