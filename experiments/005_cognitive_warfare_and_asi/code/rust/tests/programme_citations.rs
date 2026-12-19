//! Every executable-evidence citation in the claim ledger names something on this tree.
//! A test name counts only inside a file the same row cites. Read errors and ambiguous
//! paths fail the scan; they are not treated as empty source. Archived publication
//! records are not live evidence. AuthorityEffect: None.
use regex::Regex;
use std::{fs, path::PathBuf, process::Command};

const CLAIMS: &str = include_str!("../../../documentation/programme/claims.md");
const ARCHIVE: &str = "dag/derivations/publication_records/";
const FINITE_DECISIONS_TESTS: &str = "code/rust/tests/finite_decisions.rs";

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

fn tracked() -> Vec<String> {
    let out = Command::new("git")
        .args(["ls-files"])
        .current_dir(root())
        .output()
        .unwrap();
    assert!(out.status.success(), "git ls-files failed");
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|path| path.trim_end_matches('\r').to_owned())
        .filter(|path| !path.starts_with(ARCHIVE))
        .collect()
}

fn resolve_unique(cited: &str, files: &[String]) -> Result<String, String> {
    let suffix = format!("/{cited}");
    let hits: Vec<&str> = files
        .iter()
        .filter(|path| path.as_str() == cited || path.ends_with(&suffix))
        .map(String::as_str)
        .collect();
    match hits.as_slice() {
        [one] => Ok((*one).to_owned()),
        [] => Err(format!("missing cited file: {cited}")),
        many => Err(format!("ambiguous cited file: {cited} -> {}", many.join(", "))),
    }
}

fn backtick_tokens(text: &str) -> Vec<String> {
    let tick = Regex::new(r"`([^`]+)`").unwrap();
    tick.captures_iter(text).map(|cap| cap[1].to_owned()).collect()
}

/// Bind each cited path and `test_*` name to the tracked file the row names.
/// `read` errors and ambiguous matches are returned, never replaced with empty text.
fn scan_claims(
    claims: &str,
    files: &[String],
    mut read: impl FnMut(&str) -> Result<String, String>,
) -> Result<Vec<String>, String> {
    let python = Regex::new(r"\b([A-Za-z_][A-Za-z0-9_/]*\.py)\b").unwrap();
    let test_name = Regex::new(r"`(test_[a-z0-9_]+)`").unwrap();
    let mut dangling = Vec::new();
    for row in claims.lines().filter(|line| {
        line.starts_with("| ") && !line.starts_with("| Stable ID") && !line.starts_with("| ID")
    }) {
        let id = row.split('|').nth(1).unwrap_or("").trim();
        if id.is_empty() {
            continue;
        }
        let mut cited_sources = Vec::new();
        for token in backtick_tokens(row) {
            if token.contains('/') && (token.ends_with(".rs") || token.ends_with(".py")) {
                let path = resolve_unique(&token, files)?;
                cited_sources.push(read(&path)?);
            }
        }
        for capture in python.captures_iter(row) {
            let name = &capture[1];
            let path = resolve_unique(name, files)?;
            cited_sources.push(read(&path)?);
        }
        for capture in test_name.captures_iter(row) {
            let name = &capture[1];
            let fn_needle = format!("fn {name}(");
            let def_needle = format!("def {name}(");
            let found = cited_sources
                .iter()
                .any(|source| source.contains(&fn_needle) || source.contains(&def_needle));
            if !found {
                dangling.push(format!("{id}: {name}"));
            }
        }
        let marker = "in `finite_decisions.rs`";
        if let Some(index) = row.find(marker) {
            let path = resolve_unique(FINITE_DECISIONS_TESTS, files)?;
            let source = read(&path)?;
            for name in backtick_tokens(&row[index + marker.len()..]) {
                if name.contains('/') || name.contains('.') {
                    dangling.push(format!(
                        "{id}: unexpected citation after finite_decisions.rs: {name}"
                    ));
                    continue;
                }
                if !source.contains(&format!("fn {name}(")) {
                    dangling.push(format!("{id}: {name}"));
                }
            }
        }
    }
    Ok(dangling)
}

fn read_tracked(rel: &str) -> Result<String, String> {
    let path = root().join(rel);
    fs::read_to_string(&path).map_err(|error| format!("unreadable {}: {error}", path.display()))
}

#[test]
fn claim_ledger_evidence_names_resolve() {
    let dangling = scan_claims(CLAIMS, &tracked(), read_tracked).expect("citation scan");
    assert_eq!(dangling, Vec::<String>::new());
}

#[test]
fn same_named_test_in_another_file_does_not_satisfy_the_citation() {
    let files = vec!["pkg/a.rs".to_owned(), "pkg/b.rs".to_owned()];
    let claims = "| SAME | `pkg/b.rs` `test_shared` |\n";
    let dangling = scan_claims(claims, &files, |path| match path {
        "pkg/a.rs" => Ok("fn test_shared() {}\n".to_owned()),
        "pkg/b.rs" => Ok("fn test_other() {}\n".to_owned()),
        other => Err(format!("unreadable {other}")),
    })
    .expect("scan");
    assert_eq!(dangling, vec!["SAME: test_shared".to_owned()]);
}

#[test]
fn missing_cited_file_is_an_error_not_an_empty_source() {
    let files = vec!["pkg/a.rs".to_owned()];
    let claims = "| MISS | `pkg/missing.py` |\n";
    let error = scan_claims(claims, &files, |_| Ok(String::new())).unwrap_err();
    assert!(error.contains("missing cited file: pkg/missing.py"), "{error}");
}

#[test]
fn unreadable_cited_file_is_an_error() {
    let files = vec!["pkg/a.rs".to_owned()];
    let claims = "| BAD | `pkg/a.rs` `test_anything` |\n";
    let error = scan_claims(claims, &files, |path| {
        Err(format!("unreadable {path}: denied"))
    })
    .unwrap_err();
    assert!(error.contains("unreadable pkg/a.rs"), "{error}");
}

#[test]
fn ambiguous_path_match_is_rejected() {
    let files = vec!["x/foo.py".to_owned(), "y/foo.py".to_owned()];
    let claims = "| AMB | `foo.py` |\n";
    let error = scan_claims(claims, &files, |_| Ok(String::new())).unwrap_err();
    assert!(error.contains("ambiguous cited file: foo.py"), "{error}");
}
