//! Statement digests of the PricedObservation module (Codex slice C, OBL-03).
//!
//! AuthorityEffect: None. For every theorem the digest is the SHA-256 of the statement as
//! Lean prints it (`#check @name`); for every definition, structure and inductive it is the
//! SHA-256 of `#print name`. Proofs do not enter a theorem's digest; a definition's body does,
//! because the body is its meaning. EC-16b in anomalon reads this table by commit and digest.
//! A digest pins printed text under the pinned toolchain; it is not a proof of anything.
//!
//! `--check` compares `source_sha256`, `toolchain` and `declarations` with the stored table;
//! the stored `lean_version` and `method` texts are not compared.

use crate::lean_mutation::run_captured;
use crate::pyjson::{dumps, parse_bytes, J};
use crate::textscan::{is_word_char, split_lines};
use codex_check_common::{repo_root, sha256_hex};
use std::process::Command;

pub const MODULE: &str = "PricedObservation";
pub const SOURCE: &str = "fm/lean/Math/InformationTheory/PricedObservation.lean";
pub const TABLE: &str = "dag/derivations/03_finite_obstruction/der_340/evidence/priced_observation_statement_digests.json";
pub const MARK: &str = "@@DECL ";
pub const KINDS: [&str; 5] = ["theorem", "def", "abbrev", "structure", "inductive"];

/// `line` = keyword, at least one whitespace character, then a name of word
/// characters and dots: the name.
fn name_after<'a>(line: &'a str, keyword: &str) -> Option<&'a str> {
    let rest = line.strip_prefix(keyword)?;
    let name = rest.trim_start();
    if name.len() == rest.len() {
        return None;
    }
    let end = name.find(|c: char| !(is_word_char(c) || c == '.')).unwrap_or(name.len());
    (end > 0).then(|| &name[..end])
}

/// Top-level declarations `(kind, full name)`, in source order. Only lines that
/// begin with the keyword count, and only `namespace`/`end` lines that begin a
/// line move the namespace stack.
pub fn declarations(source: &str) -> Vec<(String, String)> {
    let mut stack: Vec<&str> = Vec::new();
    let mut out = Vec::new();
    for line in split_lines(source) {
        if let Some(ns) = name_after(line, "namespace") {
            stack.push(ns);
            continue;
        }
        if let Some(ns) = name_after(line, "end") {
            if stack.last() == Some(&ns) {
                stack.pop();
                continue;
            }
        }
        for kind in KINDS {
            if let Some(name) = name_after(line, kind) {
                let mut full = stack.clone();
                full.push(name);
                out.push((kind.to_string(), full.join(".")));
                break;
            }
        }
    }
    out
}

/// Lean's standard output cut at the marker lines: `(name, text until the next marker)`.
pub fn output_chunks(stdout: &str) -> Vec<(String, String)> {
    let mut chunks: Vec<(String, Vec<&str>)> = Vec::new();
    for line in split_lines(stdout) {
        if let Some(name) = line.strip_prefix(MARK) {
            chunks.push((name.to_string(), Vec::new()));
        } else if let Some(current) = chunks.last_mut() {
            current.1.push(line);
        }
    }
    chunks.into_iter().map(|(name, body)| (name, body.join("\n"))).collect()
}

/// The Lean file that prints every declaration after a marker line.
pub fn probe_source(decls: &[(String, String)]) -> String {
    let mut lines = vec![format!("import {MODULE}"), "set_option pp.fullNames true".to_string()];
    for (kind, full) in decls {
        lines.push(format!("#eval IO.println \"{MARK}{full}\""));
        lines.push(format!("{}{full}", if kind == "theorem" { "#check @" } else { "#print " }));
    }
    lines.join("\n") + "\n"
}

fn lean_output(decls: &[(String, String)]) -> Result<String, String> {
    let root = repo_root();
    let lake_dir = root.join(".lake");
    std::fs::create_dir_all(&lake_dir).map_err(|e| e.to_string())?;
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = lake_dir.join(format!("omega-po-{}-{nanos}", std::process::id()));
    std::fs::create_dir(&tmp).map_err(|e| e.to_string())?;
    let path = tmp.join("PricedObservationDigests.lean");
    let run = std::fs::write(&path, probe_source(decls)).map_err(|e| e.to_string()).and_then(|_| {
        Command::new("lake")
            .args(["env", "lean"])
            .arg(&path)
            .current_dir(&root)
            .output()
            .map_err(|e| format!("cannot run lake: {e}"))
    });
    let _ = std::fs::remove_dir_all(&tmp);
    let result = run?;
    let stdout = String::from_utf8(result.stdout).map_err(|e| format!("Lean output is not UTF-8: {e}"))?;
    if !result.status.success() {
        return Err(stdout + &String::from_utf8_lossy(&result.stderr));
    }
    Ok(stdout)
}

/// One row per declaration from the chunks Lean printed; refuses a name mismatch
/// or an empty print.
pub fn rows(decls: &[(String, String)], chunks: &[(String, String)]) -> Result<Vec<J>, String> {
    if !chunks.iter().map(|c| &c.0).eq(decls.iter().map(|d| &d.1)) {
        return Err("Lean output does not match the declaration list".into());
    }
    let mut out = Vec::new();
    for ((kind, full), (_, text)) in decls.iter().zip(chunks) {
        let printed = text.split_whitespace().collect::<Vec<_>>().join(" ");
        if printed.is_empty() {
            return Err(format!("Empty Lean output for {full}"));
        }
        out.push(J::obj(vec![
            ("name", J::str(full)),
            ("kind", J::str(kind)),
            ("sha256", J::Str(sha256_hex(printed.as_bytes()))),
        ]));
    }
    Ok(out)
}

/// Build the module, print every declaration, and assemble the table.
pub fn table() -> Result<J, String> {
    let root = repo_root();
    let mut build = Command::new("lake");
    build.args(["build", MODULE]).current_dir(&root);
    let built = run_captured(build, None);
    if !built.ok() {
        return Err(built.out);
    }
    let raw = std::fs::read(root.join(SOURCE)).map_err(|e| format!("{SOURCE}: {e}"))?;
    let text = std::str::from_utf8(&raw).map_err(|e| format!("{SOURCE}: {e}"))?;
    let decls = declarations(text);
    let duplicate = decls.iter().enumerate().any(|(i, d)| decls[..i].iter().any(|e| e.1 == d.1));
    if decls.is_empty() || duplicate {
        return Err("Missing or duplicate declarations".into());
    }
    let declarations = rows(&decls, &output_chunks(&lean_output(&decls)?))?;
    let version = Command::new("lean")
        .arg("--version")
        .current_dir(&root)
        .output()
        .map_err(|e| format!("cannot run lean: {e}"))?;
    if !version.status.success() {
        return Err("lean --version failed".into());
    }
    let version = String::from_utf8(version.stdout).map_err(|e| e.to_string())?.trim().to_string();
    let toolchain = std::fs::read_to_string(root.join("lean-toolchain")).map_err(|e| format!("lean-toolchain: {e}"))?;
    Ok(J::obj(vec![
        ("AuthorityEffect", J::str("None")),
        ("module", J::str(MODULE)),
        ("source", J::str(SOURCE)),
        ("source_sha256", J::Str(sha256_hex(&raw))),
        ("toolchain", J::str(toolchain.trim())),
        ("lean_version", J::Str(version)),
        (
            "method",
            J::str(
                "sha256 of whitespace-normalized `#check @name` (theorems) or `#print name` \
                 (definitions) output, with pp.fullNames true",
            ),
        ),
        ("declarations", J::Arr(declarations)),
    ]))
}

/// Command line: exactly one of `--write` (regenerate the stored table) and
/// `--check` (compare with the stored table). Exit 0 on success, 1 on a
/// mismatch or a failed Lean run, 2 on a usage error.
pub fn main(args: &[String]) -> i32 {
    let usage = "usage: priced_observation_digests (--write | --check)";
    let write = match args {
        [a] if a == "--write" => true,
        [a] if a == "--check" => false,
        [a] if a == "-h" || a == "--help" => {
            println!("{usage}\n  --write  Regenerate the stored table\n  --check  Compare with the stored table");
            return 0;
        }
        _ => {
            eprintln!("{usage}\npriced_observation_digests: error: exactly one of --write, --check is required");
            return 2;
        }
    };
    let fresh = match table() {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    let count = fresh.get("declarations").and_then(|d| d.as_arr()).map(|d| d.len()).unwrap_or(0);
    let path = repo_root().join(TABLE);
    if write {
        if let Err(e) = std::fs::write(&path, dumps(&fresh, Some(2), false) + "\n") {
            eprintln!("{TABLE}: {e}");
            return 1;
        }
        println!("wrote {TABLE}: {count} declarations");
        return 0;
    }
    let stored = match std::fs::read(&path).map_err(|e| e.to_string()).and_then(|b| parse_bytes(&b).map_err(|e| e.to_string())) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{TABLE}: {e}");
            return 1;
        }
    };
    for field in ["source_sha256", "toolchain", "declarations"] {
        if stored.get(field) != fresh.get(field) {
            eprintln!("statement digest mismatch: {field}");
            return 1;
        }
    }
    println!("statement digests match: {count} declarations");
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declarations_follow_the_namespace_stack() {
        let src = "namespace A.B\ndef x := 1\n  def indented := 2\nnamespace C\ntheorem t' : True := trivial\nend C\nend Wrong\nstructure S where\nend A.B\ninductive I\ndefinitely no\nabbrev  y.z := x\n";
        let got = declarations(src);
        let want = [
            ("def", "A.B.x"),
            ("theorem", "A.B.C.t"),
            ("structure", "A.B.S"),
            ("inductive", "I"),
            ("abbrev", "y.z"),
        ];
        assert_eq!(got, want.iter().map(|(k, n)| (k.to_string(), n.to_string())).collect::<Vec<_>>());
    }

    #[test]
    fn chunks_and_rows() {
        let decls = vec![("theorem".to_string(), "A.t".to_string()), ("def".to_string(), "A.d".to_string())];
        let probe = probe_source(&decls);
        assert_eq!(
            probe,
            "import PricedObservation\nset_option pp.fullNames true\n#eval IO.println \"@@DECL A.t\"\n#check @A.t\n#eval IO.println \"@@DECL A.d\"\n#print A.d\n"
        );
        let stdout = "noise\n@@DECL A.t\n@A.t : True\r\n@@DECL A.d\ndef A.d : Nat :=\n  1\n";
        let chunks = output_chunks(stdout);
        assert_eq!(chunks, vec![("A.t".to_string(), "@A.t : True".to_string()), ("A.d".to_string(), "def A.d : Nat :=\n  1".to_string())]);
        let r = rows(&decls, &chunks).unwrap();
        assert_eq!(r[1].get("sha256").unwrap().as_str().unwrap(), sha256_hex(b"def A.d : Nat := 1"));
        assert!(rows(&decls, &chunks[..1]).is_err());
        let empty = vec![("A.t".to_string(), " \n".to_string()), chunks[1].clone()];
        assert_eq!(rows(&decls, &empty), Err("Empty Lean output for A.t".to_string()));
    }

    #[test]
    fn usage_errors_exit_2() {
        assert_eq!(main(&[]), 2);
        assert_eq!(main(&["--write".to_string(), "--check".to_string()]), 2);
        assert_eq!(main(&["--other".to_string()]), 2);
    }
}
