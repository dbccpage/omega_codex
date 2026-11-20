//! Rewrite dag/derivation_dag.json so that it names the Rust checks that replaced the
//! repository's Python (2026-11-12). Deterministic and idempotent: a second run finds
//! nothing to change.
//!
//! What changes, and nothing else:
//! * `artifacts.python_checks` becomes `artifacts.rust_checks`, each path mapped by
//!   [`map_check`]: `scripts/X.py` to the bin `code/rust/src/checks/<crate>/src/bin/X.rs`,
//!   `tests/X.py` to the test `code/rust/src/checks/<crate>/tests/X.rs` (the crate found on disk;
//!   exactly one must hold the file), and `code/python/src/...` to the kernel port test target
//!   in `code/rust/tests/port/` that tests that package. Duplicates are dropped, order kept.
//!   Entries under `audit/` are historical Python records that stay in the repository
//!   unchanged; they move to `artifacts.legacy_audit_scripts` and are not run.
//!   Python modules of `standalone_calculi` whose only function was not ported (it returned
//!   its argument or checked nothing, see `wdp_standalone_calculi/mod.rs`) have no Rust
//!   check; they are dropped and reported.
//! * a node's `python_module` becomes `rust_module`: the kernel source that ports it.
//! * `status_detail` values `LEAN4_AND_PYTHON_VERIFIED` and `PYTHON_STDLIB_VERIFIED` become
//!   `LEAN4_AND_RUST_VERIFIED` and `RUST_VERIFIED`, wherever the strings occur.
//! * the prose sentences listed in [`PHRASES`] that describe this repository's checks as
//!   Python, and every mention of a path of this repository's Python (as above, or a kernel
//!   source for `code/python`) inside a string. A path preceded by a legacy revision marker
//!   (`NAME@rev` or `NAME@rev:`) cites a legacy repository and is left alone, as is any
//!   mention of Python that describes a legacy source.
//!
//! The edit is made on the text, line by line, so the file keeps its line endings, its
//! indentation and its escapes; the result is parsed again before it is written.

use crate::pyjson::J;
pub use codex_check_common::python_port::{map_check, map_kernel_source, map_repo_python, UNPORTED_PYTHON};
use std::collections::BTreeSet;
use std::path::Path;

/// Status values renamed.
pub const STATUS_RENAMES: [(&str, &str); 2] =
    [("LEAN4_AND_PYTHON_VERIFIED", "LEAN4_AND_RUST_VERIFIED"), ("PYTHON_STDLIB_VERIFIED", "RUST_VERIFIED")];

/// Prose that describes this repository's own checks as Python, as it appears in the JSON
/// text (escapes included), and its replacement. Applied before the path rewrite.
pub const PHRASES: [(&str, &str); 17] = [
    (
        "the defect check imports the interval library scripts/ftc_rational_intervals.py",
        "the defect check carries its own exact interval arithmetic in code/rust/src/checks/checks_g03/src/ftc_defect.rs (the Python original imported the interval library that is now code/rust/src/checks/checks_g08/src/ftc_rational_intervals.rs)",
    ),
    (
        "checked in Lean 4.33.0 or stdlib Python with source-bound receipts",
        "checked in Lean 4.33.0 or by Rust checks with source-bound receipts",
    ),
    ("with 100% theorem coverage and Python 3 standard-library check scripts)", "with 100% theorem coverage and Rust check programs)"),
    (
        "and/or stdlib Python check scripts with source-bound verification receipts",
        "and/or Rust check programs with source-bound verification receipts",
    ),
    (
        "Re-run python scripts/validate_derivation_dag.py --run-checks and OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p \\\"test_lean_receipts.py\\\" -v whenever",
        "Re-run (from code/rust) cargo run --offline -p checks_g03 --bin validate_derivation_dag -- --run-checks and OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline -p checks_g02 --test test_lean_receipts whenever",
    ),
    ("checks as a torsion witness in Python;", "checks as a torsion witness in Rust;"),
    ("it is not a Python recomputation)", "it is not a recomputation)"),
    ("Degree-Tower Values by Python Check", "Degree-Tower Values by Rust Check"),
    ("The rest is the Python check scripts/", "The rest is the Rust check scripts/"),
    (
        "Python (scripts/check_gamma_reconciliation.py, reusing phi1/solve_exact/rank_exact of scripts/check_cycle_balance_phi1.py)",
        "Rust (scripts/check_gamma_reconciliation.py, reusing phi1/solve_exact/rank_exact as ported in code/rust/src/checks/checks_g04/src/exact.rs)",
    ),
    ("Python: scripts/check_no_cloning_storage.py replays", "Rust: scripts/check_no_cloning_storage.py replays"),
    ("Python (scripts/check_local_tomography.py, exact Fraction and Q(i))", "Rust (scripts/check_local_tomography.py, exact rationals and Q(i))"),
    ("Python check scripts/check_car_jordan_wigner.py", "Rust check scripts/check_car_jordan_wigner.py"),
    ("Python (scripts/check_drop_one_imports.py, labelled proxies)", "Rust (scripts/check_drop_one_imports.py, labelled proxies)"),
    (
        "Python (scripts/check_shadow_descent.py, exact Fraction and Gaussian rationals",
        "Rust (scripts/check_shadow_descent.py, exact rationals and Gaussian rationals",
    ),
    ("the exact Python CF and negative-mass certificates of scripts/", "the exact Rust CF and negative-mass certificates of scripts/"),
    ("Python (scripts/", "Rust (scripts/"),
];

/// What one run did.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Report {
    pub nodes_with_checks_key: usize,
    pub python_entries: usize,
    pub rust_entries: usize,
    pub legacy_audit_entries: usize,
    /// (python path, reason) for entries that have no Rust check.
    pub dropped: Vec<(String, String)>,
    pub python_modules: usize,
    /// `python_module` values whose module has no Rust port; the key is removed.
    pub python_modules_unported: Vec<String>,
    pub status_renames: usize,
    pub phrases: usize,
    /// (old path, new path) for prose mentions rewritten.
    pub prose_paths: Vec<(String, String)>,
    /// Paths of this repository's Python left in prose because nothing replaces them.
    pub prose_unmapped: Vec<String>,
}


fn is_path_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.' | b'/' | b'-')
}

/// Rewrite mentions of this repository's Python paths inside one line of JSON text.
fn rewrite_prose_paths(root: &Path, line: &str, report: &mut Report) -> Result<String, String> {
    const PREFIXES: [&str; 4] = ["scripts/", "tests/", "code/python/src/", "code/trotter_characteristic_polynomials.py"];
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0;
    let mut copied = 0;
    while i < bytes.len() {
        let starts = PREFIXES.iter().any(|p| bytes[i..].starts_with(p.as_bytes()));
        let boundary = i == 0 || !(is_path_char(bytes[i - 1]) || matches!(bytes[i - 1], b':' | b'@'));
        if !(starts && boundary) {
            i += 1;
            continue;
        }
        let mut j = i;
        while j < bytes.len() && is_path_char(bytes[j]) {
            j += 1;
        }
        // trailing sentence punctuation is not part of the path
        let mut end = j;
        while end > i && matches!(bytes[end - 1], b'.' | b'-' | b'/') && !line[i..end].ends_with(".py") {
            end -= 1;
        }
        let token = &line[i..end];
        // the word before, if it carries a revision marker, makes this a legacy citation
        let before = line[..i].trim_end_matches(' ');
        let prev_word = before.rsplit(|c: char| c == ' ' || c == '(' || c == '"').next().unwrap_or("");
        let legacy = prev_word.contains('@') && line[..i].ends_with(' ');
        if token.ends_with(".py") && !legacy {
            match map_repo_python(root, token)? {
                Some(rs) => {
                    out.push_str(&line[copied..i]);
                    out.push_str(&rs);
                    copied = end;
                    report.prose_paths.push((token.to_string(), rs));
                }
                None => report.prose_unmapped.push(token.to_string()),
            }
        }
        i = end.max(i + 1);
    }
    out.push_str(&line[copied..]);
    Ok(out)
}

fn quoted_items(lines: &[&str]) -> Result<Vec<String>, String> {
    lines
        .iter()
        .map(|l| {
            let t = l.trim().trim_end_matches(',');
            t.strip_prefix('"').and_then(|t| t.strip_suffix('"')).map(str::to_string).ok_or_else(|| format!("not a path line: {l}"))
        })
        .collect()
}

fn list_lines(key: &str, indent: &str, items: &[String], trailing: &str, nl: &str) -> String {
    if items.is_empty() {
        return format!("{indent}\"{key}\": []{trailing}{nl}");
    }
    let mut s = format!("{indent}\"{key}\": [{nl}");
    for (k, item) in items.iter().enumerate() {
        let comma = if k + 1 < items.len() { "," } else { "" };
        s.push_str(&format!("{indent}  \"{item}\"{comma}{nl}"));
    }
    s.push_str(&format!("{indent}]{trailing}{nl}"));
    s
}

/// The migrated text and what was done. `text` is the DAG file as read.
pub fn migrate_text(root: &Path, text: &str) -> Result<(String, Report), String> {
    let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let lines: Vec<&str> = text.split(nl).collect();
    let mut report = Report::default();
    let mut out = String::with_capacity(text.len());
    let mut k = 0;
    while k < lines.len() {
        let line = lines[k];
        let last = k + 1 == lines.len();
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        if let Some(after) = trimmed.strip_prefix("\"python_checks\": [") {
            report.nodes_with_checks_key += 1;
            let (items, trailing, next) = if after.starts_with(']') {
                (Vec::new(), after[1..].to_string(), k + 1)
            } else {
                let close = (k + 1..lines.len()).find(|&m| lines[m].trim_start().starts_with(']')).ok_or("unclosed python_checks")?;
                (quoted_items(&lines[k + 1..close])?, lines[close].trim_start()[1..].to_string(), close + 1)
            };
            report.python_entries += items.len();
            let (mut rust, mut audit) = (Vec::new(), Vec::new());
            let mut seen = BTreeSet::new();
            for py in &items {
                if py.starts_with("audit/") {
                    audit.push(py.clone());
                    continue;
                }
                match map_check(root, py).map_err(|e| format!("{py}: {e}"))? {
                    Some(rs) => {
                        if seen.insert(rs.clone()) {
                            rust.push(rs);
                        }
                    }
                    None => report.dropped.push((py.clone(), "Python module not ported: its function computed nothing".into())),
                }
            }
            report.rust_entries += rust.len();
            report.legacy_audit_entries += audit.len();
            if audit.is_empty() {
                out.push_str(&list_lines("rust_checks", indent, &rust, &trailing, nl));
            } else {
                out.push_str(&list_lines("rust_checks", indent, &rust, ",", nl));
                out.push_str(&list_lines("legacy_audit_scripts", indent, &audit, &trailing, nl));
            }
            k = next;
            continue;
        }
        let mut line = line.to_string();
        if let Some(after) = trimmed.strip_prefix("\"python_module\": \"") {
            let (py, rest) = after.split_once('"').ok_or("unterminated python_module")?;
            match map_kernel_source(root, py) {
                Some(rs) => {
                    line = format!("{indent}\"rust_module\": \"{rs}\"{rest}");
                    report.python_modules += 1;
                }
                // the module's functions were not ported (they checked nothing): the key goes
                None if rest == "," => {
                    report.python_modules_unported.push(py.to_string());
                    k += 1;
                    continue;
                }
                None => return Err(format!("python_module {py}: no kernel source ports it")),
            }
        }
        for (old, new) in STATUS_RENAMES {
            let n = line.matches(&format!("\"{old}\"")).count();
            if n > 0 {
                line = line.replace(&format!("\"{old}\""), &format!("\"{new}\""));
                report.status_renames += n;
            }
        }
        for (old, new) in PHRASES {
            let n = line.matches(old).count();
            if n > 0 {
                line = line.replace(old, new);
                report.phrases += n;
            }
        }
        line = rewrite_prose_paths(root, &line, &mut report)?;
        out.push_str(&line);
        if !last {
            out.push_str(nl);
        }
        k += 1;
    }
    Ok((out, report))
}

/// Structural checks on the migrated document.
pub fn check_migrated(text: &str) -> Result<J, String> {
    let data = J::parse(text)?;
    for node in data.g("nodes").items() {
        let id = node.g("id").as_str().unwrap_or("?");
        let arts = node.g("artifacts");
        if arts.has("python_checks") || node.has("python_module") {
            return Err(format!("{id}: a Python key is left"));
        }
        if !arts.has("rust_checks") {
            return Err(format!("{id}: no artifacts.rust_checks"));
        }
        for c in arts.g("rust_checks").items() {
            let p = c.as_str().unwrap_or("");
            if !p.starts_with("code/rust/") || !p.ends_with(".rs") {
                return Err(format!("{id}: rust_checks entry {p} is not a Rust file"));
            }
        }
    }
    Ok(data)
}
