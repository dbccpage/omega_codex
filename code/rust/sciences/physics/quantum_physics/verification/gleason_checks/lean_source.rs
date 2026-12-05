//! Reading Lean source text: line splitting, comment stripping, and the declaration and
//! hygiene checks the development receipt runs on `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`.
//!
//! AuthorityEffect: None. These are text checks on a source file; they do not run Lean and do
//! not stand in for a kernel replay.

use crate::{ensure, fail, Check, CheckError};
use regex::Regex;
use serde::de::{Error as _, MapAccess, Visitor};
use std::collections::{BTreeSet, HashMap};
use std::fmt;
use std::path::Path;

/// A JSON string map used for source moves or digest pins. A repeated key is ambiguous.
pub(crate) struct SourceMap(pub(crate) HashMap<String, String>);

impl<'de> serde::Deserialize<'de> for SourceMap {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct MapVisitor;
        impl<'de> Visitor<'de> for MapVisitor {
            type Value = SourceMap;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a string map with unique source paths")
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<SourceMap, A::Error> {
                let mut entries = HashMap::new();
                while let Some((key, value)) = map.next_entry::<String, String>()? {
                    if entries.contains_key(&key) {
                        return Err(A::Error::custom(format!("duplicate field {key}")));
                    }
                    entries.insert(key, value);
                }
                Ok(SourceMap(entries))
            }
        }
        deserializer.deserialize_map(MapVisitor)
    }
}

pub(crate) fn regular_bytes(root: &Path, relative: &str) -> Check<Option<Vec<u8>>> {
    let path = root.join(relative);
    match std::fs::symlink_metadata(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(CheckError(format!("cannot inspect {relative}: {e}"))),
        Ok(meta) if !meta.is_file() => return Err(CheckError(format!("expected a regular file: {relative}"))),
        Ok(_) => {}
    }
    let physical = path.canonicalize().map_err(|e| CheckError(format!("cannot resolve {relative}: {e}")))?;
    let base = root.canonicalize().map_err(|e| CheckError(format!("cannot resolve audit root: {e}")))?;
    if physical != base.join(relative) {
        return Err(CheckError(format!("unexpected linked directory for {relative}")));
    }
    std::fs::read(path).map(Some).map_err(|e| CheckError(format!("cannot read {relative}: {e}")))
}

/// Read a receipt's historical module key from its registered owner. Any surviving copies
/// at the old or flat FM paths must agree byte for byte.
pub(crate) fn input_bytes(root: &Path, key: &str) -> Check<Vec<u8>> {
    let (group, directory) = match key {
        "lean4/GleasonRealSphere.lean" | "lean4/GleasonComplexSphere.lean" => ("sphere", "fm/lean/Math/QuantumInfo"),
        crate::shadow::LEAN_MODULE | crate::development::LEAN_MODULE => ("continuum", "fm/lean/Sciences/Physics/Quantum"),
        _ => return std::fs::read(root.join(key)).map_err(|e| CheckError(format!("cannot read {key}: {e}"))),
    };
    let name = key.trim_start_matches("lean4/");
    let flat = format!("fm/lean/{name}");
    let canonical = format!("{directory}/{name}");
    let registry = "dag/derivations/lean_receipt_relocations.json";
    let moves = match regular_bytes(root, registry)? {
        Some(bytes) => serde_json::from_slice::<SourceMap>(&bytes).map_err(|e| CheckError(format!("invalid {registry}: {e}")))?.0,
        None => HashMap::new(),
    };
    for path in [key, flat.as_str()] {
        ensure!(moves.get(path).is_none_or(|target| target == &canonical), "unexpected {group} relocation for {path}");
    }
    ensure!(moves.contains_key(key) || !moves.contains_key(&flat), "missing {group} relocation for {key}");
    let owner = moves.get(key).map_or(key, String::as_str);
    let bytes = regular_bytes(root, owner)?.ok_or_else(|| CheckError(format!("cannot read {key}: missing {owner}")))?;
    for other in [key, flat.as_str(), canonical.as_str()] {
        if other != owner && regular_bytes(root, other)?.is_some_and(|copy| copy != bytes) {
            fail!("conflicting {group} source bytes: {owner} and {other}");
        }
    }
    Ok(bytes)
}

/// Split text into lines at the same boundaries as Python's `str.splitlines`.
pub fn splitlines(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut it = text.char_indices().peekable();
    while let Some((i, c)) = it.next() {
        let boundary = matches!(
            c,
            '\n' | '\r' | '\u{0b}' | '\u{0c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
        );
        if boundary {
            out.push(&text[start..i]);
            let mut end = i + c.len_utf8();
            if c == '\r' {
                if let Some(&(j, '\n')) = it.peek() {
                    it.next();
                    end = j + 1;
                }
            }
            start = end;
        }
    }
    if start < text.len() {
        out.push(&text[start..]);
    }
    out
}

/// The number of characters left after stripping leading whitespace.
pub fn lstrip_len(line: &str) -> usize {
    line.trim_start().chars().count()
}

/// Remove `--` line comments and nested `/- ... -/` block comments, keeping the newlines inside
/// block comments so line numbers survive.
pub fn strip_lean_comments(source: &str) -> Check<String> {
    let b = source.as_bytes();
    let n = b.len();
    let mut out = String::with_capacity(n);
    let (mut i, mut depth) = (0usize, 0usize);
    while i < n {
        if source[i..].starts_with("/-") {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && source[i..].starts_with("-/") {
            depth -= 1;
            i += 2;
            continue;
        }
        let c = source[i..].chars().next().expect("i is a char boundary");
        if depth > 0 {
            if c == '\n' {
                out.push('\n');
            }
            i += c.len_utf8();
            continue;
        }
        if source[i..].starts_with("--") {
            i = match source[i..].find('\n') {
                Some(j) => i + j,
                None => n,
            };
            continue;
        }
        out.push(c);
        i += c.len_utf8();
    }
    if depth != 0 {
        fail!("Unclosed block comment in Lean source");
    }
    Ok(out)
}

/// Tokens that may not appear outside comments in a checked Lean module.
pub const FORBIDDEN_LEAN_TOKENS: [&str; 10] =
    ["sorry", "sorryAx", "admit", "native_decide", "unsafe", "partial", "implemented_by", "extern", "opaque", "axiom"];

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// `tok` occurs as a whole token: not preceded by a word character, `.` or `'`, and not
/// followed by a word character or `'`.
pub fn has_token(text: &str, tok: &str) -> bool {
    for (pos, _) in text.char_indices().filter(|(p, _)| text[*p..].starts_with(tok)) {
        let before = text[..pos].chars().next_back();
        let after = text[pos + tok.len()..].chars().next();
        let ok_before = before.is_none_or(|c| !(is_word(c) || c == '.' || c == '\''));
        let ok_after = after.is_none_or(|c| !(is_word(c) || c == '\''));
        if ok_before && ok_after {
            return true;
        }
    }
    false
}

/// The declarations a module must make, each with the namespace it must sit in.
pub struct RequiredDecls<'a> {
    pub names: &'a [&'a str],
    pub namespace_of: &'a dyn Fn(&str) -> Option<&'a str>,
    pub print_axioms: &'a [&'a str],
}

/// Check that comment-stripped Lean source has no forbidden token, declares every required
/// name as a non-private `theorem`, `lemma`, `def`, `structure` or `abbrev` in its namespace,
/// and has a `#print axioms` line for every required target.
pub fn check_declarations_and_hygiene(lean_text: &str, req: &RequiredDecls) -> Check<()> {
    let stripped = strip_lean_comments(lean_text)?;
    let hits: Vec<&str> = FORBIDDEN_LEAN_TOKENS.iter().copied().filter(|t| has_token(&stripped, t)).collect();
    ensure!(hits.is_empty(), "Forbidden Lean tokens found: {hits:?}");

    let scope_re = Regex::new(
        r"^\s*(?:noncomputable\s+)?(?P<kw>namespace|section|mutual|end)(?:\s+(?P<name>[A-Za-z_\x{0080}-\x{ffff}][\w.']*))?\s*$",
    )
    .expect("fixed pattern compiles");
    let decl_re = Regex::new(
        r"^\s*(?P<mods>(?:(?:private|protected|noncomputable)\s+)*)(?:theorem|lemma|def|structure|abbrev)\s+(?P<name>[A-Za-z_\x{0080}-\x{ffff}][\w.']*)\b",
    )
    .expect("fixed pattern compiles");

    let mut stack: Vec<(&str, Option<String>)> = Vec::new();
    let mut declared: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut has_namespace = false;
    for line in splitlines(&stripped) {
        if let Some(m) = scope_re.captures(line) {
            let kw = m.name("kw").map_or("", |x| x.as_str());
            let name = m.name("name").map(|x| x.as_str());
            match (kw, name) {
                ("namespace", Some(n)) => {
                    has_namespace = true;
                    for part in n.split('.') {
                        stack.push(("namespace", Some(part.to_string())));
                    }
                }
                ("namespace", None) => {}
                ("section" | "mutual", Some(n)) => {
                    for part in n.split('.') {
                        stack.push((if kw == "section" { "section" } else { "mutual" }, Some(part.to_string())));
                    }
                }
                ("section" | "mutual", None) => stack.push((if kw == "section" { "section" } else { "mutual" }, None)),
                ("end", Some(n)) => {
                    for _ in n.split('.') {
                        stack.pop();
                    }
                }
                ("end", None) => {
                    stack.pop();
                }
                _ => {}
            }
            continue;
        }
        if let Some(m) = decl_re.captures(line) {
            let mods = m.name("mods").map_or("", |x| x.as_str());
            if mods.split_whitespace().any(|w| w == "private") {
                continue;
            }
            let prefix: Vec<&str> = stack
                .iter()
                .filter(|(k, p)| *k == "namespace" && p.as_deref().is_some_and(|s| !s.is_empty()))
                .map(|(_, p)| p.as_deref().unwrap_or(""))
                .collect();
            declared.entry(m["name"].to_string()).or_default().insert(prefix.join("."));
        }
    }

    let mut missing = Vec::new();
    let mut wrong_ns = Vec::new();
    for name in req.names {
        let Some(found) = declared.get(*name) else {
            missing.push(name.to_string());
            continue;
        };
        if let Some(expected) = (req.namespace_of)(name) {
            if has_namespace && !found.contains(expected) {
                wrong_ns.push(format!("{name} (expected {expected}, got {:?})", found.iter().collect::<Vec<_>>()));
            }
        }
    }
    ensure!(missing.is_empty(), "Missing TFQ-1059 declarations: {missing:?}");
    ensure!(wrong_ns.is_empty(), "TFQ-1059 declarations in wrong namespace: {wrong_ns:?}");

    let mut missing_axioms = Vec::new();
    for target in req.print_axioms {
        let pat = format!(r"(?m)^\s*#print\s+axioms\s+{}\s*$", regex::escape(target));
        let re = Regex::new(&pat).expect("escaped pattern compiles");
        if !re.is_match(&stripped) {
            missing_axioms.push(target.to_string());
        }
    }
    ensure!(missing_axioms.is_empty(), "Missing #print axioms commands: {missing_axioms:?}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitlines_matches_python() {
        assert_eq!(splitlines("a\nb\r\nc\rd\n"), vec!["a", "b", "c", "d"]);
        assert_eq!(splitlines("a\n\nb"), vec!["a", "", "b"]);
        assert!(splitlines("").is_empty());
    }

    #[test]
    fn comments_are_stripped_and_nesting_is_tracked() {
        assert_eq!(strip_lean_comments("a -- sorry\nb /- x /- y -/ sorry\n -/ c").unwrap(), "a \nb \n c");
        assert!(strip_lean_comments("/- open").is_err());
    }

    #[test]
    fn whole_tokens_only() {
        assert!(has_token("by sorry", "sorry"));
        assert!(!has_token("sorryish", "sorry"));
        assert!(!has_token("Foo.axiom", "axiom"));
        assert!(!has_token("axiom'", "axiom"));
        assert!(has_token("(axiom)", "axiom"));
    }
}
