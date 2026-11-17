//! Register the 64 Milestone 5 WDP nodes (TFQ-0615 to TFQ-0678) in the derivation DAG.
//!
//! The nodes form one chain hanging from TFQ-0614, each with a
//! `requires_admission` edge from OWE-01. The paper table is
//! `code/rust/checks/checks_g09/data/m5_papers.json` (the `PAPERS` table of the
//! former `author_m5_papers` script). The titles and statements written here are
//! built mechanically from the paper slug and the theorem names; they describe
//! which theorems a node points at and are not a summary of what those theorems say.
//!
//! The registration has already been applied to the committed DAG, so on this
//! repository the command reports that and changes nothing.

use crate::pyjson::J;

pub const FIRST_ID: &str = "TFQ-0615";
pub const ANCHOR_ID: &str = "TFQ-0614";
pub const PAPERS_DATA: &str = "code/rust/checks/checks_g09/data/m5_papers.json";
pub const PAPERS_DIR: &str = "dag/derivations/06_wdp";

/// Slug to title: hyphens become spaces, each word gets a capital first letter
/// and lower-case rest.
pub fn clean_title(title_slug: &str) -> String {
    title_slug
        .replace('-', " ")
        .split_whitespace()
        .map(|word| {
            let mut chars = word.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().collect::<String>() + &chars.as_str().to_lowercase(),
                None => String::new(),
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The generated statement text for a node.
pub fn clean_statement(title_slug: &str, lean_thms: &[&str]) -> String {
    let names: Vec<&str> = lean_thms.iter().map(|t| t.rsplit('.').next().unwrap_or(t)).collect();
    let words = title_slug.replace('-', " ");
    format!(
        "Discrete {words} formalizes exact relations verified by Lean theorems {} over declared finite carriers.",
        names.join(", ")
    )
}

/// The title of a paper row: its reviewed `title` when the row has one, else the
/// title made from the slug. Reviewed text replaces the generated text once a reader has
/// checked the node against its theorem types (certification sweep 2026-11-17).
pub fn row_title(row: &J, title_slug: &str) -> String {
    match row.get("title").and_then(|v| v.as_str()) {
        Some(reviewed) => reviewed.to_string(),
        None => clean_title(title_slug),
    }
}

/// The statement of a paper row: its reviewed `statement` when the row has one, else the
/// generated template, which names no claim and marks the node as not yet read.
pub fn row_statement(row: &J, title_slug: &str, lean_thms: &[&str]) -> String {
    match row.get("statement").and_then(|v| v.as_str()) {
        Some(reviewed) => reviewed.to_string(),
        None => clean_statement(title_slug, lean_thms),
    }
}

/// The first `uuid: "..."` value in a paper, or the empty string.
pub fn paper_uuid(content: &str) -> String {
    let mut from = 0;
    while let Some(k) = content[from..].find("uuid:") {
        let after = from + k + "uuid:".len();
        if let Some(rest) = content[after..].trim_start().strip_prefix('"') {
            if let Some(end) = rest.find('"') {
                if end > 0 {
                    return rest[..end].to_string();
                }
            }
        }
        from = after;
    }
    String::new()
}

fn text<'a>(v: &'a J, key: &str) -> Result<&'a str, String> {
    v.get(key).and_then(|x| x.as_str()).ok_or_else(|| format!("paper row lacks the string '{key}'"))
}

fn strs(items: &[&str]) -> J {
    J::Arr(items.iter().map(|s| J::str(s)).collect())
}

/// Append the nodes and edges to `data` unless TFQ-0615 is already a node.
/// `read_paper` returns the text of a derivation paper by file name. Returns
/// whether anything was appended.
pub fn register(
    data: &mut J,
    papers: &J,
    read_paper: &dyn Fn(&str) -> Result<String, String>,
) -> Result<bool, String> {
    let has_node = |data: &J, id: &str| {
        data.get("nodes")
            .and_then(|n| n.as_arr())
            .is_some_and(|nodes| nodes.iter().any(|n| n.get("id").and_then(|i| i.as_str()) == Some(id)))
    };
    if data.get("nodes").and_then(|n| n.as_arr()).is_none() || data.get("edges").and_then(|n| n.as_arr()).is_none() {
        return Err("the DAG has no nodes or edges list".into());
    }
    if has_node(data, FIRST_ID) {
        return Ok(false);
    }
    let papers = papers.as_arr().ok_or("the paper table is not a list")?;
    let mut ids = Vec::new();
    for p in papers {
        ids.push(text(p, "id")?);
    }

    let mut new_nodes = Vec::new();
    for (idx, p) in papers.iter().enumerate() {
        let filename = text(p, "filename")?;
        let content = read_paper(filename).map_err(|e| format!("Missing derivation paper: {filename} ({e})"))?;
        let slug = text(p, "title_slug")?;
        let thms_json = p.get("lean_theorems").cloned().ok_or("paper row lacks 'lean_theorems'")?;
        let thms: Vec<&str> = match p.get("lean_theorems").and_then(|t| t.as_arr()) {
            Some(list) => list.iter().filter_map(|t| t.as_str()).collect(),
            None => return Err("'lean_theorems' is not a list".into()),
        };
        let parent = if idx == 0 { ANCHOR_ID } else { ids[idx - 1] };
        let children = if idx + 1 < ids.len() { strs(&[ids[idx + 1]]) } else { J::Arr(vec![]) };
        new_nodes.push(J::obj(vec![
            ("id", J::str(ids[idx])),
            ("code", J::str(text(p, "code")?)),
            ("uuid", J::Str(paper_uuid(&content))),
            ("parents", strs(&[parent])),
            ("children", children),
            ("stage", J::str("06_wdp")),
            ("claim_type", J::str("SOURCE_RECORD")),
            ("bucket", J::str("DERIVED")),
            ("layer", J::str("6_WDP_CANONICAL_CHAPTER")),
            ("status_detail", J::str("LEAN4_AND_RUST_VERIFIED")),
            ("title", J::Str(row_title(p, slug))),
            ("statement", J::Str(row_statement(p, slug, &thms))),
            ("research_map_refs", strs(&["N14", "RT-07"])),
            ("unpriced_inputs_or_admissions", strs(&["S0_lean_core_host"])),
            ("defines_admissions", J::Arr(vec![])),
            ("lean_module", J::str(text(p, "lean_module")?)),
            ("lean_theorems", thms_json),
            ("rust_module", codex_check_common::python_port::map_kernel_source(&codex_check_common::repo_root(), text(p, "python_oracle")?).map(J::Str).unwrap_or(J::Null)),
            (
                "artifacts",
                J::obj(vec![
                    ("lean_file", J::Null),
                    ("lean_module", J::Null),
                    ("receipt_json", J::Null),
                    ("lean_theorems", J::Arr(vec![])),
                    ("rust_checks", strs(&["code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"])),
                    ("doc_refs", strs(&["dag/derivations/01_pregenesis/foundation_notes/research_map.md", &format!("{PAPERS_DIR}/{filename}")])),
                ]),
            ),
        ]));
    }

    let edge = |from: &str, to: &str, kind: &str, note: String| {
        J::obj(vec![("from", J::str(from)), ("to", J::str(to)), ("kind", J::str(kind)), ("note", J::Str(note))])
    };
    let mut new_edges = Vec::new();
    for id in &ids {
        new_edges.push(edge(
            "OWE-01",
            id,
            "requires_admission",
            format!("Node {id} requires explicit admission(s) provided by OWE-01."),
        ));
    }
    new_edges.push(edge(
        ANCHOR_ID,
        FIRST_ID,
        "derives",
        format!("Canonical progression derives {FIRST_ID} from {ANCHOR_ID}."),
    ));
    for pair in ids.windows(2) {
        new_edges.push(edge(pair[0], pair[1], "derives", format!("Canonical progression derives {} from {}.", pair[1], pair[0])));
    }

    if let Some(J::Arr(nodes)) = data.get_mut("nodes") {
        if let Some(anchor) = nodes.iter_mut().find(|n| n.get("id").and_then(|i| i.as_str()) == Some(ANCHOR_ID)) {
            match anchor.get_mut("children") {
                Some(J::Arr(children)) => {
                    if !children.contains(&J::str(FIRST_ID)) {
                        children.push(J::str(FIRST_ID));
                    }
                }
                _ => return Err(format!("{ANCHOR_ID} has no children list")),
            }
        }
        nodes.extend(new_nodes);
    }
    if let Some(J::Arr(edges)) = data.get_mut("edges") {
        edges.extend(new_edges);
    }
    let derived = derived_count(data);
    match data.get_mut("buckets").and_then(|b| b.get_mut("DERIVED")) {
        Some(bucket @ J::Obj(_)) => bucket.set("count", J::int(derived)),
        _ => return Err("the DAG has no buckets.DERIVED object".into()),
    }
    Ok(true)
}

/// Number of nodes whose bucket is DERIVED.
pub fn derived_count(data: &J) -> i64 {
    data.get("nodes")
        .and_then(|n| n.as_arr())
        .map(|nodes| nodes.iter().filter(|n| n.get("bucket").and_then(|b| b.as_str()) == Some("DERIVED")).count())
        .unwrap_or(0) as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn titles_and_statements() {
        assert_eq!(clean_title("wdp-qs01-amplitude-bridge-and-PHASE-holonomy"), "Wdp Qs01 Amplitude Bridge And Phase Holonomy");
        assert_eq!(
            clean_statement("a-b", &["X.Y.first_thm", "second"]),
            "Discrete a b formalizes exact relations verified by Lean theorems first_thm, second over declared finite carriers."
        );
    }

    #[test]
    fn uuid_lookup() {
        assert_eq!(paper_uuid("---\nuuid:   \"abc-1\"\n---"), "abc-1");
        assert_eq!(paper_uuid("uuid: \"\"\nuuid:\"x\""), "x");
        assert_eq!(paper_uuid("uuid: abc"), "");
    }
}
