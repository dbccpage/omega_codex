//! The frontmatter of a derivation paper (dag/derivations/**/*.md) rewritten to name the
//! Rust port of its oracle and Rust test files in place of the removed code/python files.
//! Used by the checks_g05 bin `migrate_papers_to_rust` and by the paper generators, so a
//! generated paper and a migrated one agree. Only frontmatter lines are touched:
//!
//! * `python_oracle: "code/python/src/X.py"` -> `rust_oracle: "<kernel source>"`
//!   ([`crate::python_port::map_kernel_source`]); a missing port produces an explicit oracle gap;
//! * `unit:` -> the port test file under `code/rust/tests/port/` that names the oracle's
//!   module path (`a::b`, or its parent for a nested module), else the port test target of
//!   the oracle's package;
//! * `integration:`, `e2e:`, `mutation:` -> `code/rust/tests/port/po/<tier>.rs` for the `po`
//!   and `gauge_selection` packages, `code/rust/tests/port/wdp/mutations.rs` for a `wdp`
//!   mutation tier, else the port test target of the oracle's package.

use crate::python_port::{UNPORTED_PYTHON, kernel_package, map_kernel_source};
use std::path::{Path, PathBuf};

/// The Markdown files under `dir`, recursively.
pub fn md_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            md_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "md") {
            out.push(p);
        }
    }
}

/// (path, text) of every `.rs` file under `code/rust/tests/port`, sorted by path.
pub fn port_test_files(root: &Path) -> Vec<(String, String)> {
    let mut port: Vec<String> = Vec::new();
    rs_files(&root.join("code/rust/tests/port"), root, &mut port);
    port.sort();
    port.into_iter().map(|rel| (rel.clone(), std::fs::read_to_string(root.join(&rel)).unwrap_or_default())).collect()
}

/// The paper text with migrated frontmatter, plus the original oracle path if its
/// Rust port is missing. `None` means there is no legacy oracle to migrate.
pub fn migrate_paper(root: &Path, port_files: &[(String, String)], text: &str) -> Option<(String, Option<String>)> {
    let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let lines: Vec<&str> = text.split(nl).collect();
    if lines.first().map(|l| l.trim()) != Some("---") {
        return None;
    }
    let end = lines.iter().skip(1).position(|l| l.trim() == "---")? + 1;
    let py = lines[..end].iter().find_map(|l| quoted(l, "python_oracle:")).map(|(_, v)| v)?;
    if !py.starts_with("code/python/") {
        return None;
    }
    let mapped = map_kernel_source(root, &py);
    let mapped_unit = mapped.is_some();
    let declared_unported = py == "code/python/src/wdp/genesis_bridges/history_coherence.py"
        || py.strip_prefix("code/python/src/wdp/standalone_calculi/")
            .and_then(|name| name.strip_suffix(".py"))
            .is_some_and(|name| UNPORTED_PYTHON.contains(&name));
    let rs = mapped.clone().unwrap_or_else(|| {
        let rest = py.trim_start_matches("code/python/src/").trim_end_matches(".py");
        let (pkg, tail) = kernel_package(rest);
        format!("code/rust/src/{pkg}{tail}.rs")
    });
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    for (i, line) in lines.iter().enumerate() {
        if i >= end {
            out.push(line.to_string());
            continue;
        }
        if let Some((ind, _)) = quoted(line, "python_oracle:") {
            if mapped_unit {
                out.push(format!("{ind}rust_oracle: \"{rs}\""));
            } else {
                let reason = if declared_unported {
                    "was not ported because its function computed nothing (it returned its argument, a constant or a row count)"
                } else {
                    "has no Rust port in this checkout"
                };
                out.push(format!("{ind}rust_oracle: \"NONE_YET\""));
                out.push(format!(
                    "{ind}rust_oracle_gap: \"no Rust check yet: the Python oracle {py} {reason}; this paper has no executable oracle\""
                ));
            }
            continue;
        }
        let mut done = false;
        for tier in ["unit", "integration", "e2e", "mutation"] {
            if let Some((ind, v)) = quoted(line, &format!("{tier}:")) {
                if v.starts_with("code/python/tests/") {
                    out.push(format!("{ind}{tier}: \"{}\"", tier_file(root, port_files, tier, &rs)));
                    done = true;
                }
                break;
            }
        }
        if !done {
            out.push(line.to_string());
        }
    }
    Some((out.join(nl), if mapped.is_none() { Some(py) } else { None }))
}

fn rs_files(dir: &Path, base: &Path, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            rs_files(&p, base, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p.strip_prefix(base).unwrap().to_string_lossy().replace('\\', "/"));
        }
    }
}

/// The port test target (`code/rust/tests/port/<target>.rs`) of a kernel source path.
fn package_target(rs_oracle: &str) -> &'static str {
    let rest = rs_oracle
        .strip_prefix("code/rust")
        .unwrap_or("")
        .trim_start_matches('/');
    if rest.starts_with("wdp/genesis_bridges/") {
        return "code/rust/tests/port/genesis_bridges.rs";
    }
    if rest.starts_with("wdp/standalone_calculi/") {
        return "code/rust/tests/port/standalone_calculi.rs";
    }
    match rest.split('/').next().unwrap_or("") {
        "wdp_genesis_bridges" => "code/rust/tests/port/genesis_bridges.rs",
        "wdp_quantum_supplements" => "code/rust/tests/port/quantum_supplements.rs",
        "wdp_standalone_calculi" => "code/rust/tests/port/standalone_calculi.rs",
        "po" | "gauge_selection" => "code/rust/tests/port/po.rs",
        _ => "code/rust/tests/port/wdp.rs",
    }
}

/// The oracle's module path as the tests write it (`wdp::cochains`; a `mod.rs` names its
/// directory).
fn module_path(rs_oracle: &str) -> String {
    let rest = rs_oracle.strip_prefix("code/rust").unwrap_or("").trim_end_matches(".rs");
    let rest = rest.strip_suffix("/mod").unwrap_or(rest);
    rest.replace('/', "::")
}

fn tier_file(root: &Path, port_files: &[(String, String)], tier: &str, rs_oracle: &str) -> String {
    let pkg = rs_oracle.strip_prefix("code/rust").unwrap_or("").split('/').next().unwrap_or("").to_string();
    if pkg == "po" || pkg == "gauge_selection" {
        let f = format!("code/rust/tests/port/po/{tier}.rs");
        if root.join(&f).is_file() {
            return f;
        }
    }
    if tier == "mutation" && pkg == "wdp" {
        return "code/rust/tests/port/wdp/mutations.rs".into();
    }
    if tier == "unit" {
        // the same rule as the paper audit: the module path, or (for a nested module) its parent
        let full = module_path(rs_oracle);
        let parts: Vec<&str> = full.split("::").collect();
        let mut needles = vec![full.clone()];
        if parts.len() >= 3 || (parts.len() == 2 && parts[0] != "wdp" && parts[0] != "po") {
            needles.push(parts[..parts.len() - 1].join("::"));
        }
        for needle in &needles {
            if let Some((rel, _)) = port_files.iter().find(|(_, text)| text.contains(needle.as_str())) {
                return rel.clone();
            }
        }
    }
    package_target(rs_oracle).into()
}

fn quoted(line: &str, key: &str) -> Option<(String, String)> {
    let t = line.trim_start();
    let indent = &line[..line.len() - t.len()];
    let v = t.strip_prefix(key)?.trim();
    let v = v.strip_prefix('"')?.strip_suffix('"')?;
    Some((indent.to_string(), v.to_string()))
}

