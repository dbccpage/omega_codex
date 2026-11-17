//! The Milestone 5 registration: the append on a small synthetic DAG, and the
//! agreement of the paper table with the committed DAG. (The Python script had
//! no test; these are new.)

use checks_g09::pyjson::{parse, parse_bytes, J};
use checks_g09::register_m5::{register, row_statement, row_title, ANCHOR_ID, PAPERS_DATA, PAPERS_DIR};
use codex_check_common::repo_path;

fn load(rel: &str) -> J {
    parse_bytes(&std::fs::read(repo_path(rel)).unwrap()).unwrap()
}

fn s<'a>(v: &'a J, key: &str) -> &'a str {
    v.get(key).and_then(|x| x.as_str()).unwrap_or_else(|| panic!("no string {key}"))
}

fn list<'a>(v: &'a J, key: &str) -> &'a Vec<J> {
    v.get(key).and_then(|x| x.as_arr()).unwrap_or_else(|| panic!("no list {key}"))
}

#[test]
fn append_builds_one_chain_and_is_not_repeated() {
    let papers = load(PAPERS_DATA);
    let rows = papers.as_arr().unwrap();
    assert_eq!(rows.len(), 64);
    let mut data = parse(
        r#"{"nodes": [{"id": "TFQ-0614", "bucket": "DERIVED", "children": []},
                      {"id": "OWE-01", "bucket": "OWED", "children": []}],
            "edges": [],
            "buckets": {"DERIVED": {"count": 1}}}"#,
    )
    .unwrap();
    let read = |name: &str| Ok(format!("---\nuuid: \"u-{name}\"\n---\n"));
    assert_eq!(register(&mut data, &papers, &read), Ok(true));

    let nodes = list(&data, "nodes");
    assert_eq!(nodes.len(), 66);
    assert_eq!(list(&nodes[0], "children"), &vec![J::str("TFQ-0615")]);
    for (i, row) in rows.iter().enumerate() {
        let node = &nodes[2 + i];
        assert_eq!(s(node, "id"), format!("TFQ-{:04}", 615 + i));
        assert_eq!(s(node, "id"), s(row, "id"));
        assert_eq!(s(node, "uuid"), format!("u-{}", s(row, "filename")));
        let parent = if i == 0 { ANCHOR_ID.to_string() } else { format!("TFQ-{:04}", 614 + i) };
        assert_eq!(list(node, "parents"), &vec![J::Str(parent)]);
        let children = if i == 63 { vec![] } else { vec![J::Str(format!("TFQ-{:04}", 616 + i))] };
        assert_eq!(list(node, "children"), &children);
        let doc_refs = list(node.get("artifacts").unwrap(), "doc_refs");
        assert_eq!(doc_refs[1], J::Str(format!("{PAPERS_DIR}/{}", s(row, "filename"))));
    }
    let edges = list(&data, "edges");
    assert_eq!(edges.len(), 64 + 1 + 63);
    assert!(edges[..64].iter().all(|e| s(e, "from") == "OWE-01" && s(e, "kind") == "requires_admission"));
    assert!(edges[64..].iter().all(|e| s(e, "kind") == "derives"));
    assert_eq!((s(&edges[64], "from"), s(&edges[64], "to")), ("TFQ-0614", "TFQ-0615"));
    assert_eq!((s(&edges[127], "from"), s(&edges[127], "to")), ("TFQ-0677", "TFQ-0678"));
    assert_eq!(data.get("buckets").unwrap().get("DERIVED").unwrap().get("count"), Some(&J::int(65)));

    let before = data.clone();
    assert_eq!(register(&mut data, &papers, &read), Ok(false));
    assert_eq!(data, before);
}

#[test]
fn a_missing_paper_stops_the_append_before_any_change() {
    let papers = load(PAPERS_DATA);
    let mut data = parse(r#"{"nodes": [], "edges": [], "buckets": {"DERIVED": {"count": 0}}}"#).unwrap();
    let before = data.clone();
    let read = |_: &str| Err("not found".to_string());
    assert!(register(&mut data, &papers, &read).is_err());
    assert_eq!(data, before);
}

/// Every paper of the table exists, and the committed DAG node of each id carries
/// the code, module, title and statement this table generates. The node's
/// `lean_theorems` is not compared: the committed DAG lists the whole module there.
#[test]
fn paper_table_agrees_with_the_committed_dag() {
    let papers = load(PAPERS_DATA);
    let dag = load("dag/derivation_dag.json");
    let nodes = list(&dag, "nodes");
    for row in papers.as_arr().unwrap() {
        let id = s(row, "id");
        assert!(repo_path(PAPERS_DIR).join(s(row, "filename")).is_file(), "{id}: paper file");
        let node = nodes.iter().find(|n| n.get("id").and_then(|i| i.as_str()) == Some(id));
        let node = node.unwrap_or_else(|| panic!("{id} is not a DAG node"));
        let thms: Vec<&str> = list(row, "lean_theorems").iter().map(|t| t.as_str().unwrap()).collect();
        assert_eq!(s(node, "code"), s(row, "code"), "{id}");
        assert_eq!(s(node, "lean_module"), s(row, "lean_module"), "{id}");
        assert_eq!(s(node, "title"), row_title(row, s(row, "title_slug")), "{id}");
        assert_eq!(s(node, "statement"), row_statement(row, s(row, "title_slug"), &thms), "{id}");
    }
}
