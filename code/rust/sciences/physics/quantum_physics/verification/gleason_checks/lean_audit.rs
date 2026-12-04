//! Fail-closed audit of the Gleason Lean modules (FQ-GLEASON-QI3-* and FQ-BORN-QI3-*).
//!
//! AuthorityEffect: None. This reads Lean source text and a Lean output file; it does not run
//! Lean and establishes no mathematical claim.
//!
//! The historical TFQM producer owns the Gleason Lake targets. From that checkout, generate
//! the compiler transcript with its pinned toolchain before updating its receipt.
//!
//! ```text
//! gleason-checks lean-audit inventory          # declarations, full Unicode names
//! gleason-checks lean-audit emit lean4/.audit/GleasonAudit.lean
//! cd lean4 && lake build <the targets> && lake env lean .audit/GleasonAudit.lean > ../audit.txt 2>&1
//! gleason-checks lean-audit verify --lean-output audit.txt
//! gleason-checks lean-audit update --lean-output audit.txt   # maintainer: re-pin
//! ```
//!
//! Omega imports the TFQM sources, project inputs and receipt. From the Omega root, replay
//! the archived compiler output with the following command.
//!
//! ```text
//! gleason-checks lean-audit verify --root . --lean-output dag/derivations/evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/lean_output.stdout.txt
//! ```
//!
//! `inventory` reads the module sources, strips comments, follows `namespace`, `section`,
//! `noncomputable section` and `mutual` nesting, and returns the named `theorem`, `lemma`,
//! `def`, `abbrev`, `structure`, `inductive`, `class` and `instance` declarations with their full
//! identifiers. Unsupported declaration or scope syntax, mismatched or unclosed scopes, duplicate
//! names and empty inventories fail.
//!
//! Some declarations are left out or kept as written, as in the Python audit: `private`
//! declarations (Lean mangles their names), anonymous instances, and instances whose name comes
//! after a binder group, such as `instance (priority := 100) name : C`, which are read as
//! anonymous. `theorem _root_.x` inside `namespace N` is recorded as `N._root_.x`. The emitted
//! Lean file compares the inventory with the compiler's own list of the module's declarations
//! (the `COMPILER_DECL` lines), so a public declaration that the text parser misses or misnames
//! fails the audit when Lean runs. A private declaration gets no `#print axioms` line of its own;
//! its axioms show only in the reports of the public declarations that use it, and the source
//! scan still rejects the forbidden tokens in its text.
//!
//! `verify` fails when a pinned source changed, a module imports an unpinned local module, the
//! inventory differs from the expectation file, a source contains a forbidden token, the Lean
//! output lacks, duplicates or contradicts a `#print axioms` report, has an unexpected report or
//! an `error` line, or a report names an axiom outside the expectation's `allowed_axioms`. That
//! list must be a subset of `propext`, `Classical.choice` and `Quot.sound`, and the
//! expectation's `modules` and `dependencies` must equal [`MODULES`] and [`DEPENDENCIES`].
//!
//! The expectation file is `dag/derivations/evidence/lean_receipts/gleason_lean_audit.json`.
//! The TFQM producer's `update` rewrites it from that project's sources and passing output.
//! Omega preserves the imported receipt for replay.
//!
//! # Parity with the Python audit
//!
//! This ports `scripts/gleason_lean_audit.py` (deleted). Text is classified as Python's `re` and
//! `str` classify it: a word character is a letter, a number or `_` (`[\p{L}\p{N}_]`),
//! whitespace is Unicode `White_Space` plus U+001C to U+001F, lines split where
//! `str.splitlines` splits, files are read with universal newlines, and messages quote text as
//! Python's `repr` does. The character tables are the regex crate's (Unicode 16.0); a Python
//! built on older tables can classify characters assigned since then differently. The audit
//! differs from the Python on purpose in these cases:
//!
//! * `verify` also fails when the expectation's `allowed_axioms` is not a list of strings or
//!   goes beyond the three axioms above, and when its `modules` or `dependencies` differ from
//!   the lists here. The Python used any `allowed_axioms` it was given and ignored the two lists.
//! * An expectation pin for a path the audit does not pin is stale whatever its digest. The
//!   Python let such a pin through when its digest was `null`.
//! * Where the Python stopped with a traceback (a source that is not UTF-8, an expectation that
//!   is not a JSON object, a `pins` value that is not an object), this audit reports an error;
//!   both exit 1. Non-string names in the expectation's declaration lists fail in both, with
//!   different messages.
//! * The expectation is read with serde_json, which refuses `NaN`, `Infinity` and `-Infinity`
//!   (Python's `json` reads them). Such a file is bad JSON here and exits 1, also where the
//!   Python passed because the value sat in a field it does not read. An integer beyond 64 bits
//!   is read as a float, so a message that quotes it (a wrong `schema_version`) shows
//!   `1.2345678901234568e+22` where the Python showed the exact integer.
//! * The command line is not argparse: flags may come before or after the command, must be
//!   spelled in full (argparse also took a unique prefix such as `--lean`), and there is no
//!   `--help`. A flag's value is the next argument or follows `=`, as in argparse. Usage errors
//!   exit 2, as in the Python.
//! * Without `--root` the root is the nearest ancestor of the working directory that holds
//!   `lean4/` and `dag/`. The Python used the checkout its script was in, wherever it was run.

use crate::json::Json;
use crate::lean_source::{splitlines, strip_lean_comments};
use crate::{Check, CheckError};
use regex::{Captures, Regex};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

pub const EXPECTATION: &str = "dag/derivations/evidence/lean_receipts/gleason_lean_audit.json";
pub const SCHEMA: &str = "gleason_lean_audit.v1";
pub const MODULES: [&str; 9] = [
    "BornGaussianParallelogramRigidity",
    "GleasonRealSphere",
    "GleasonComplexSphere",
    "GleasonGaussianBridge",
    "GleasonBornCompletion",
    "BornGaussianFiniteModel",
    "GleasonContinuumShadow",
    "GleasonContinuumDevelopment",
    "ContinuumDerivationSpine",
];
pub const DEPENDENCIES: [&str; 10] = [
    "BornGaussRat",
    "BornGaussianRationalFrameObstruction",
    "BornGaussianRationalNoColouring",
    "BornGaussianFrameRays",
    "BornGaussianTomographyReduction",
    "BornEffectValuation",
    "BornLinearExtension",
    "BornHermitianCarrier",
    "BornHermitianPsdDecomposition",
    "BornHermitianTraceRepresentation",
];
const EXTERNAL_PACKAGES: [&str; 13] =
    ["Mathlib", "Init", "Std", "Lean", "Batteries", "Qq", "Aesop", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Plausible", "Cli", "Lake"];
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
const FORBIDDEN_TOKENS: [&str; 10] =
    ["sorry", "sorryAx", "admit", "native_decide", "unsafe", "partial", "implemented_by", "extern", "opaque", "axiom"];
const IND_AUX: [&str; 12] =
    ["recOn", "casesOn", "noConfusion", "noConfusionType", "below", "ibelow", "brecOn", "binductionOn", "inj", "injEq", "sizeOf_spec", "ctorIdx"];
const RESERVED: [&str; 13] =
    ["theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance", "opaque", "axiom", "namespace", "section", "end"];
const NOTE: &str = "Expectation for `gleason-checks lean-audit` (code/rust/src/gleason_checks/src/lean_audit.rs): pinned sources, the full-identifier declaration inventory of the nine Gleason modules and the axiom allowlist. Pins and declarations are rewritten only by `update` after a passing local audit; CI only verifies.";

/// The patterns, with Python's classes spelled out: `[\s\x1c-\x1f]` is Python's `\s` and
/// `[\p{L}\p{N}_]` is Python's `\w`.
struct Rx {
    modifier: Regex,
    scope: Regex,
    decl_head: Regex,
    decl_name: Regex,
    import: Regex,
    report: Regex,
    compiler_decl: Regex,
    spaces: Regex,
    word: Regex,
    unprintable: Regex,
}

static RX: LazyLock<Result<Rx, String>> = LazyLock::new(|| {
    let re = |p: &str| Regex::new(p).map_err(|e| format!("built-in pattern {p:?} does not compile: {e}"));
    Ok(Rx {
        modifier: re(r"^(?P<mod>private|protected|public|noncomputable|nonrec|scoped|local|unsafe|partial)(?:$|[^\p{L}\p{N}_])")?,
        scope: re(concat!(
            r"^(?:(?P<sec_mod>noncomputable)[\s\x1c-\x1f]+)?(?P<kw>namespace|section|mutual|end)",
            r"(?:[\s\x1c-\x1f]+(?P<name>[A-Za-z_\x{80}-\x{ffff}][\p{L}\p{N}_.']*))?[\s\x1c-\x1f]*$"
        ))?,
        decl_head: re(concat!(
            r"^(?P<kw>class[\s\x1c-\x1f]+inductive|theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)",
            r"(?P<tail>[\s\x1c-\x1f]+.*)?$"
        ))?,
        decl_name: re(r"^(?P<name>[^\s\x1c-\x1f:(\[{⟨|]+)(?P<after>.*)$")?,
        import: re(r"^[\s\x1c-\x1f]*import[\s\x1c-\x1f]+(?P<mod>[A-Za-z_\x{80}-\x{ffff}][\p{L}\p{N}_.]*)[\s\x1c-\x1f]*$")?,
        report: re(r"'(.+?)' (?:depends on axioms:[\s\x1c-\x1f]*\[([^\]]*)\]|does not depend on any axioms)")?,
        compiler_decl: re(r"(?m)^COMPILER_DECL:([A-Za-z0-9_.]+):([^\s\x1c-\x1f]+)[\s\x1c-\x1f]*$")?,
        spaces: re(r"[\s\x1c-\x1f]+")?,
        word: re(r"^[\p{L}\p{N}_]$")?,
        unprintable: re(r"^[\p{C}\p{Z}]$")?,
    })
});

fn rx() -> Check<&'static Rx> {
    RX.as_ref().map_err(|e| CheckError(e.clone()))
}

/// Python's `str.isspace`: Unicode `White_Space` and the separators U+001C to U+001F.
fn py_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

fn py_strip(s: &str) -> &str {
    s.trim_matches(py_space)
}

fn py_lstrip(s: &str) -> &str {
    s.trim_start_matches(py_space)
}

/// Text as Python's `read_text` returns it: `\r\n` and lone `\r` become `\n`.
fn universal_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

fn group<'h>(c: &Captures<'h>, name: &str) -> &'h str {
    c.name(name).map_or("", |m| m.as_str())
}

fn err<T>(msg: String) -> Check<T> {
    Err(CheckError(msg))
}

impl Rx {
    /// Python's `\w` on one character.
    fn is_word(&self, c: char) -> bool {
        if c.is_ascii() {
            return c.is_ascii_alphanumeric() || c == '_';
        }
        self.word.is_match(c.encode_utf8(&mut [0u8; 4]))
    }

    /// Python's `str.isprintable` on one character.
    fn is_printable(&self, c: char) -> bool {
        c == ' ' || !self.unprintable.is_match(c.encode_utf8(&mut [0u8; 4]))
    }

    /// `word` occurs with no word character and none of `before` just before it, and no word
    /// character and none of `after` just after it: Python's `(?<![\w...])word(?![\w...])`.
    fn bounded(&self, text: &str, word: &str, before: &[char], after: &[char]) -> bool {
        let mut from = 0;
        while let Some(off) = text[from..].find(word) {
            let pos = from + off;
            let b = text[..pos].chars().next_back();
            let a = text[pos + word.len()..].chars().next();
            if b.is_none_or(|c| !(self.is_word(c) || before.contains(&c))) && a.is_none_or(|c| !(self.is_word(c) || after.contains(&c))) {
                return true;
            }
            from = pos + text[pos..].chars().next().map_or(1, char::len_utf8);
        }
        false
    }

    /// A declaration or scope keyword as a whole word (the Python audit's `RESERVED_KW`).
    fn has_reserved(&self, text: &str) -> bool {
        RESERVED.iter().any(|w| self.bounded(text, w, &['.', '\'', '«'], &['\'', '»']))
    }

    /// Python's `repr` of a string.
    fn repr(&self, s: &str) -> String {
        let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
        let mut out = String::with_capacity(s.len() + 2);
        out.push(quote);
        for c in s.chars() {
            match c {
                '\\' => out.push_str("\\\\"),
                '\t' => out.push_str("\\t"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                c if c == quote => {
                    out.push('\\');
                    out.push(c);
                }
                c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                    let _ = write!(out, "\\x{:02x}", c as u32);
                }
                c if c.is_ascii() || self.is_printable(c) => out.push(c),
                c if (c as u32) <= 0xff => {
                    let _ = write!(out, "\\x{:02x}", c as u32);
                }
                c if (c as u32) <= 0xffff => {
                    let _ = write!(out, "\\u{:04x}", c as u32);
                }
                c => {
                    let _ = write!(out, "\\U{:08x}", c as u32);
                }
            }
        }
        out.push(quote);
        out
    }

    fn opt_repr(&self, s: Option<&str>) -> String {
        s.map_or("None".into(), |s| self.repr(s))
    }

    /// Python's `repr` of a value `json.loads` returns. Integers beyond 64 bits are read as
    /// non-integers here and print differently.
    fn repr_value(&self, v: &Value) -> String {
        match v {
            Value::Null => "None".into(),
            Value::Bool(b) => (if *b { "True" } else { "False" }).into(),
            Value::Number(n) if n.is_i64() || n.is_u64() => n.to_string(),
            Value::Number(n) => py_number_repr(&n.to_string()),
            Value::String(s) => self.repr(s),
            Value::Array(items) => format!("[{}]", items.iter().map(|x| self.repr_value(x)).collect::<Vec<_>>().join(", ")),
            Value::Object(m) => {
                format!("{{{}}}", m.iter().map(|(k, x)| format!("{}: {}", self.repr(k), self.repr_value(x))).collect::<Vec<_>>().join(", "))
            }
        }
    }

    fn list_repr<'a>(&self, items: impl IntoIterator<Item = &'a String>) -> String {
        format!("[{}]", items.into_iter().map(|s| self.repr(s)).collect::<Vec<_>>().join(", "))
    }
}

/// Python's `repr` of a non-integer JSON number, from its shortest round-trip digits as
/// serde_json prints them (`1.5`, `100.0`, `1e16`, `-2.5e-7`). Python writes the same digits
/// positionally when the decimal exponent e has -5 < e < 16 and as `d.ddde+XX` otherwise. This
/// is text only; no floating-point value is computed here.
fn py_number_repr(text: &str) -> String {
    let (sign, body) = text.strip_prefix('-').map_or(("", text), |b| ("-", b));
    let (mantissa, shift) = match body.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i64>().unwrap_or(0)),
        None => (body, 0),
    };
    let (int_part, frac_part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let all = format!("{int_part}{frac_part}");
    let leading = all.len() - all.trim_start_matches('0').len();
    let digits = all.trim_start_matches('0').trim_end_matches('0');
    if digits.is_empty() {
        return format!("{sign}0.0");
    }
    let exp = int_part.len() as i64 - leading as i64 - 1 + shift;
    let n = digits.len() as i64;
    if !(-5 < exp && exp < 16) {
        let (lead, rest) = digits.split_at(1);
        let frac = if rest.is_empty() { String::new() } else { format!(".{rest}") };
        let esign = if exp < 0 { '-' } else { '+' };
        return format!("{sign}{lead}{frac}e{esign}{:02}", exp.abs());
    }
    let point = exp + 1;
    if point <= 0 {
        format!("{sign}0.{}{digits}", "0".repeat(point.unsigned_abs() as usize))
    } else if point >= n {
        format!("{sign}{digits}{}.0", "0".repeat((point - n) as usize))
    } else {
        let (whole, frac) = digits.split_at(point as usize);
        format!("{sign}{whole}.{frac}")
    }
}

/// Strip one leading `@[...]` attribute with balanced brackets: `(rest, consumed, unclosed)`.
fn strip_one_attribute(text: &str) -> (&str, bool, bool) {
    let s = py_lstrip(text);
    if !s.starts_with("@[") {
        return (s, false, false);
    }
    let mut depth = 1usize;
    let mut end = s.len();
    for (i, c) in s.char_indices().skip(2) {
        match c {
            '[' => depth += 1,
            ']' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            end = i + 1;
            break;
        }
    }
    if depth > 0 {
        return (s, true, true);
    }
    (py_lstrip(&s[end..]), true, false)
}

/// One open scope: its keyword and, when it has one, its name.
type Scope = (&'static str, Option<String>);

/// The line-by-line state of [`inventory_of`].
struct Scanner<'r> {
    rx: &'r Rx,
    names: Vec<String>,
    stack: Vec<Scope>,
    pending_attr: bool,
    pending_mods: BTreeSet<String>,
}

/// A source line after its attributes and modifiers.
struct Prefixed<'a> {
    rest: &'a str,
    mods: BTreeSet<String>,
    saw_attr: bool,
}

impl<'r> Scanner<'r> {
    fn new(rx: &'r Rx) -> Self {
        Scanner { rx, names: Vec::new(), stack: Vec::new(), pending_attr: false, pending_mods: BTreeSet::new() }
    }

    /// Consume interleaved `@[...]` attributes and modifiers; `None` when an attribute is
    /// unclosed.
    fn consume_prefix<'a>(&self, text: &'a str) -> Option<Prefixed<'a>> {
        let mut p = Prefixed { rest: py_lstrip(text), mods: BTreeSet::new(), saw_attr: false };
        loop {
            let (next, consumed, unclosed) = strip_one_attribute(p.rest);
            if unclosed {
                return None;
            }
            if consumed {
                p.saw_attr = true;
                p.rest = next;
                continue;
            }
            let Some(m) = self.rx.modifier.captures(p.rest).and_then(|c| c.name("mod")) else { break };
            p.mods.insert(m.as_str().to_string());
            p.rest = py_lstrip(&p.rest[m.end()..]);
        }
        Some(p)
    }

    fn line(&mut self, lineno: usize, stripped: &str) -> Check<()> {
        if stripped.is_empty() {
            return Ok(());
        }
        if self.pending_mods.is_empty() {
            if let Some(scope) = self.rx.scope.captures(stripped) {
                return self.scope_command(lineno, stripped, &scope);
            }
        }
        let Some(p) = self.consume_prefix(stripped) else {
            return err(format!("line {lineno}: unclosed attribute in {}", self.rx.repr(stripped)));
        };
        if p.rest.is_empty() && (p.saw_attr || !p.mods.is_empty()) {
            self.pending_attr |= p.saw_attr;
            self.pending_mods.extend(p.mods);
            return Ok(());
        }
        let mods: BTreeSet<String> = self.pending_mods.union(&p.mods).cloned().collect();
        let had_attr = self.pending_attr || p.saw_attr;
        let had_prefix = had_attr || !mods.is_empty();
        self.pending_attr = false;
        self.pending_mods.clear();
        let rest = p.rest;

        if rest == "section" || rest == "mutual" || rest.starts_with("section ") {
            if had_attr {
                let first = rest.split(py_space).next().unwrap_or(rest);
                return err(format!("line {lineno}: dangling attribute before {first}"));
            }
            if let Some(sc) = self.rx.scope.captures(rest) {
                if mods.iter().all(|m| m == "noncomputable" || m == "public") {
                    let name = sc.name("name").map(|m| m.as_str());
                    return if group(&sc, "kw") == "mutual" { self.open_mutual(name, lineno, stripped) } else { self.open_section(name, lineno, stripped) };
                }
            }
        }
        if let Some(head) = self.rx.decl_head.captures(rest) {
            return self.declaration(lineno, stripped, &head, &mods);
        }
        if had_prefix {
            return err(format!(
                "line {lineno}: attributes or modifiers not followed by a supported declaration: {}",
                self.rx.repr(stripped)
            ));
        }
        if self.rx.has_reserved(stripped) {
            return err(format!("line {lineno}: unsupported declaration or scope syntax: {}", self.rx.repr(stripped)));
        }
        Ok(())
    }

    /// A line that is a `namespace`, `section`, `noncomputable section`, `mutual` or `end` command.
    fn scope_command(&mut self, lineno: usize, stripped: &str, scope: &Captures) -> Check<()> {
        let kw = group(scope, "kw");
        let name = scope.name("name").map(|m| m.as_str());
        if scope.name("sec_mod").is_some() && kw != "section" {
            return err(format!("line {lineno}: invalid modifier 'noncomputable' on {kw}"));
        }
        if self.pending_attr {
            return err(format!("line {lineno}: dangling attribute before {kw}"));
        }
        match (kw, name) {
            ("namespace", Some(n)) => self.push_parts("namespace", n, lineno, stripped, "namespace command"),
            ("namespace", None) => err(format!("line {lineno}: invalid namespace command: {}", self.rx.repr(stripped))),
            ("section", _) => self.open_section(name, lineno, stripped),
            ("mutual", _) => self.open_mutual(name, lineno, stripped),
            _ => self.end(name, lineno, stripped),
        }
    }

    fn push_parts(&mut self, kw: &'static str, name: &str, lineno: usize, line: &str, what: &str) -> Check<()> {
        if name.split('.').any(str::is_empty) {
            return err(format!("line {lineno}: invalid {what}: {}", self.rx.repr(line)));
        }
        self.stack.extend(name.split('.').map(|part| (kw, Some(part.to_string()))));
        Ok(())
    }

    fn open_section(&mut self, name: Option<&str>, lineno: usize, line: &str) -> Check<()> {
        match name {
            None => {
                self.stack.push(("section", None));
                Ok(())
            }
            Some(n) => self.push_parts("section", n, lineno, line, "section name"),
        }
    }

    fn open_mutual(&mut self, name: Option<&str>, lineno: usize, line: &str) -> Check<()> {
        if name.is_some() {
            return err(format!("line {lineno}: unexpected name on mutual: {}", self.rx.repr(line)));
        }
        self.stack.push(("mutual", None));
        Ok(())
    }

    fn end(&mut self, name: Option<&str>, lineno: usize, line: &str) -> Check<()> {
        let Some(n) = name else {
            return match self.stack.last() {
                None => err(format!("line {lineno}: unmatched 'end' with empty scope stack")),
                Some((top_kw, Some(top))) => err(format!("line {lineno}: anonymous 'end' cannot close named {top_kw} {}", self.rx.repr(top))),
                Some(_) => {
                    self.stack.pop();
                    Ok(())
                }
            };
        };
        let parts: Vec<&str> = n.split('.').collect();
        if parts.iter().any(|p| p.is_empty()) {
            return err(format!("line {lineno}: invalid end name: {}", self.rx.repr(line)));
        }
        for part in parts.into_iter().rev() {
            let top = self.stack.last().and_then(|(_, t)| t.clone());
            if top.as_deref() != Some(part) {
                return err(format!(
                    "line {lineno}: mismatched 'end {n}': expected {}, got {}",
                    self.rx.opt_repr(top.as_deref()),
                    self.rx.repr(part)
                ));
            }
            self.stack.pop();
        }
        Ok(())
    }

    fn declaration(&mut self, lineno: usize, stripped: &str, head: &Captures, mods: &BTreeSet<String>) -> Check<()> {
        let kw = self.rx.spaces.replace_all(group(head, "kw"), " ").into_owned();
        let tail = py_lstrip(group(head, "tail"));
        if tail.is_empty() {
            return err(format!("line {lineno}: incomplete {kw} declaration: {}", self.rx.repr(stripped)));
        }
        if kw == "instance" && tail.starts_with([':', '(', '[', '{']) {
            if self.rx.has_reserved(tail) {
                return err(format!("line {lineno}: embedded keyword in anonymous instance: {}", self.rx.repr(stripped)));
            }
            return Ok(());
        }
        let Some(m) = self.rx.decl_name.captures(tail) else {
            return err(format!("line {lineno}: malformed {kw} declaration: {}", self.rx.repr(stripped)));
        };
        let name = group(&m, "name");
        if name.starts_with('.') || name.ends_with('.') || name.contains("..") {
            return err(format!("line {lineno}: invalid declaration identifier {}", self.rx.repr(name)));
        }
        if self.rx.has_reserved(group(&m, "after")) {
            return err(format!("line {lineno}: multiple or unsupported commands on one line: {}", self.rx.repr(stripped)));
        }
        if mods.contains("private") {
            return Ok(());
        }
        let prefix: Vec<&str> =
            self.stack.iter().filter(|(k, n)| *k == "namespace" && n.as_deref().is_some_and(|s| !s.is_empty())).filter_map(|(_, n)| n.as_deref()).collect();
        self.names.push(if prefix.is_empty() { name.to_string() } else { format!("{}.{name}", prefix.join(".")) });
        Ok(())
    }

    fn finish(self) -> Check<Vec<String>> {
        if self.pending_attr || !self.pending_mods.is_empty() {
            return err("dangling attributes or modifiers at end of module".into());
        }
        if !self.stack.is_empty() {
            let items: Vec<String> = self.stack.iter().map(|(k, n)| format!("('{k}', {})", self.rx.opt_repr(n.as_deref()))).collect();
            return err(format!("unclosed scope(s) at end of module: [{}]", items.join(", ")));
        }
        Ok(self.names)
    }
}

fn strip(source: &str) -> Check<String> {
    strip_lean_comments(source).map_err(|_| CheckError("unclosed block comment in Lean source".into()))
}

/// Fully qualified names of the named declarations in one module source, in order.
pub fn inventory_of(source: &str) -> Check<Vec<String>> {
    let mut scanner = Scanner::new(rx()?);
    for (idx, raw) in splitlines(&strip(source)?).into_iter().enumerate() {
        scanner.line(idx + 1, py_strip(raw))?;
    }
    scanner.finish()
}

fn module_path(name: &str) -> String {
    format!("lean4/{name}.lean")
}

const TFQM_BUILD: [&str; 3] = ["lean4/lean-toolchain", "lean4/lake-manifest.json", "lean4/lakefile.lean"];
const OMEGA_BUILD: [&str; 3] = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"];
const ARCHIVE_PROJECT: &str = "dag/derivations/integration/tfqm/gleason_build_inputs";
const ARCHIVE_LAKE_SOURCE: &str = "lean4/DerivationSources/Integration/Tfqm/GleasonBuildInputs/lakefile.lean";
const DAG_LAYOUT: &str = "dag/derivation_layout.tsv";

/// New expectations bind the active project. Verification replays the host named in its pins.
fn build_inputs(root: &Path) -> [&'static str; 3] {
    if !root.join("lean4/lakefile.lean").is_file() && root.join("lakefile.toml").is_file() {
        OMEGA_BUILD
    } else {
        TFQM_BUILD
    }
}

fn regular_bytes(root: &Path, relative: &str) -> Check<Option<Vec<u8>>> {
    let path = root.join(relative);
    match std::fs::symlink_metadata(&path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return err(format!("cannot inspect {relative}: {e}")),
        Ok(meta) if !meta.is_file() => return err(format!("expected a regular file: {relative}")),
        Ok(_) => {}
    }
    let physical = path.canonicalize().map_err(|e| CheckError(format!("cannot resolve {relative}: {e}")))?;
    let base = root.canonicalize().map_err(|e| CheckError(format!("cannot resolve audit root: {e}")))?;
    if physical != base.join(relative) {
        return err(format!("unexpected linked directory for {relative}"));
    }
    std::fs::read(path).map(Some).map_err(|e| CheckError(format!("cannot read {relative}: {e}")))
}

/// Omega records the imported Lakefile in both its DAG layout and its Lean receipt moves.
fn imported_lakefile(root: &Path) -> Check<Option<&'static str>> {
    if !root.join("lakefile.toml").is_file() {
        return Ok(None);
    }
    let archive = root.join(ARCHIVE_PROJECT);
    let previous = format!("{ARCHIVE_PROJECT}/lakefile.lean");
    let missing = || CheckError(format!("missing {previous} relocation in {DAG_LAYOUT}"));
    let Some(bytes) = regular_bytes(root, DAG_LAYOUT)? else {
        return if archive.exists() { Err(missing()) } else { Ok(None) };
    };
    let layout = std::str::from_utf8(&bytes).map_err(|e| CheckError(format!("invalid {DAG_LAYOUT}: {e}")))?;
    let mut rows = layout.lines().filter_map(|line| line.split_once('\t')).filter(|(old, _)| *old == previous);
    let Some((_, row)) = rows.next() else {
        return if archive.exists() { Err(missing()) } else { Ok(None) };
    };
    let current = codex_check_common::current_lean_source(ARCHIVE_LAKE_SOURCE);
    let mut fields = row.split('\t');
    let (owner, blob, kind) = (fields.next(), fields.next(), fields.next());
    if rows.next().is_some() || fields.next().is_some() || owner != Some(current) || current == ARCHIVE_LAKE_SOURCE
        || kind != Some("lean-source") || !blob.is_some_and(|id| id.len() == 40 && id.bytes().all(|b| b.is_ascii_hexdigit())) {
        return err(format!("ambiguous or invalid {previous} relocation in {DAG_LAYOUT}"));
    }
    Ok(Some(current))
}

fn archived_input(root: &Path, key: &str, lakefile: &str) -> Check<Vec<u8>> {
    let previous = format!("{ARCHIVE_PROJECT}/{}", key.trim_start_matches("lean4/"));
    let owner = if key == "lean4/lakefile.lean" { lakefile } else { &previous };
    let bytes = regular_bytes(root, owner)?.ok_or_else(|| CheckError(format!("cannot read archived {key} at {owner}")))?;
    let legacy_source = (key == "lean4/lakefile.lean").then_some(ARCHIVE_LAKE_SOURCE);
    for copy in [Some(previous.as_str()), Some(key), legacy_source].into_iter().flatten() {
        if copy != owner && regular_bytes(root, copy)?.is_some_and(|other| other != bytes) {
            return err(format!("conflicting archived project bytes for {key} at {owner} and {copy}"));
        }
    }
    Ok(bytes)
}

// Deserializing named fields rejects competing entries for either original.
#[derive(Default, serde::Deserialize)]
struct SphereMoves {
    #[serde(rename = "lean4/GleasonRealSphere.lean")]
    real: Option<String>,
    #[serde(rename = "fm/lean/GleasonRealSphere.lean")]
    flat_real: Option<String>,
    #[serde(rename = "lean4/GleasonComplexSphere.lean")]
    complex: Option<String>,
    #[serde(rename = "fm/lean/GleasonComplexSphere.lean")]
    flat_complex: Option<String>,
}

/// Receipts keep the historical module keys even when the files move. Read the
/// registered owner; an extant older copy must agree byte for byte.
fn input_bytes(root: &Path, key: &str) -> Check<Vec<u8>> {
    let name = match key {
        "lean4/GleasonRealSphere.lean" => "GleasonRealSphere.lean",
        "lean4/GleasonComplexSphere.lean" => "GleasonComplexSphere.lean",
        _ => return std::fs::read(root.join(key)).map_err(|e| CheckError(format!("cannot read {key}: {e}"))),
    };
    let flat = format!("fm/lean/{name}");
    let canonical = format!("fm/lean/Math/QuantumInfo/{name}");
    let registry = "dag/derivations/lean_receipt_relocations.json";
    let moves: SphereMoves = match regular_bytes(root, registry)? {
        Some(bytes) => serde_json::from_slice(&bytes).map_err(|e| CheckError(format!("invalid {registry}: {e}")))?,
        None => SphereMoves::default(),
    };
    let (original_owner, flat_owner) = if name == "GleasonRealSphere.lean" {
        (moves.real, moves.flat_real)
    } else {
        (moves.complex, moves.flat_complex)
    };
    if [original_owner.as_ref(), flat_owner.as_ref()].into_iter().flatten().any(|target| target != &canonical) {
        return err(format!("unexpected sphere relocation for {key}"));
    }
    let owner = original_owner.as_deref().unwrap_or(key);
    let bytes = regular_bytes(root, owner)?.ok_or_else(|| CheckError(format!("cannot read {key}: missing {owner}")))?;
    for other in [key, flat.as_str(), canonical.as_str()] {
        if other != owner && regular_bytes(root, other)?.is_some_and(|copy| copy != bytes) {
            return err(format!("conflicting sphere source bytes: {owner} and {other}"));
        }
    }
    Ok(bytes)
}

/// A source file as text, with universal newlines.
fn read(root: &Path, rel: &str) -> Check<String> {
    let text = String::from_utf8(input_bytes(root, rel)?).map_err(|e| CheckError(format!("cannot read {rel}: {e}")))?;
    Ok(universal_newlines(&text))
}

/// The declaration inventory of every audited module, in module order.
pub type Inventory = Vec<(String, Vec<String>)>;

pub fn inventory(root: &Path) -> Check<Inventory> {
    let rx = rx()?;
    let mut out = Vec::new();
    for module in MODULES {
        let names = inventory_of(&read(root, &module_path(module))?)?;
        if names.is_empty() {
            return err(format!("empty declaration inventory in {module}"));
        }
        let mut seen = BTreeSet::new();
        let dupes: BTreeSet<&String> = names.iter().filter(|n| !seen.insert(*n)).collect();
        if !dupes.is_empty() {
            return err(format!("duplicate declaration names in {module}: {}", rx.list_repr(dupes)));
        }
        out.push((module.to_string(), names));
    }
    Ok(out)
}

fn all_modules() -> impl Iterator<Item = &'static str> {
    MODULES.into_iter().chain(DEPENDENCIES)
}

pub fn forbidden_tokens(root: &Path) -> Check<Vec<String>> {
    let rx = rx()?;
    let mut hits = Vec::new();
    for module in all_modules() {
        let text = strip(&read(root, &module_path(module))?)?;
        hits.extend(FORBIDDEN_TOKENS.iter().filter(|t| rx.bounded(&text, t, &['.', '\''], &['\''])).map(|t| format!("{module}: {t}")));
    }
    Ok(hits)
}

pub fn unpinned_imports(root: &Path) -> Check<Vec<String>> {
    let rx = rx()?;
    let mut hits = Vec::new();
    for module in all_modules() {
        let text = strip(&read(root, &module_path(module))?)?;
        for raw in splitlines(&text) {
            let Some(imp) = rx.import.captures(raw).and_then(|c| c.name("mod")).map(|m| m.as_str()) else {
                if rx.bounded(raw, "import", &['.', '\'', '«'], &['\'', '»']) {
                    hits.push(format!("{module}: {}", py_strip(raw)));
                }
                continue;
            };
            let top = imp.split('.').next().unwrap_or(imp);
            if EXTERNAL_PACKAGES.contains(&top) || all_modules().any(|x| x == imp) {
                continue;
            }
            hits.push(format!("{module}: {imp}"));
        }
    }
    Ok(hits)
}

pub fn pins(root: &Path) -> Check<Vec<(String, String)>> {
    pins_for_project(root, build_inputs(root))
}

fn pins_for_project(root: &Path, project: [&str; 3]) -> Check<Vec<(String, String)>> {
    let mut result = Vec::new();
    for key in all_modules().map(module_path) {
        let bytes = input_bytes(root, &key)?;
        result.push((key, hex::encode(Sha256::digest(bytes))));
    }
    let archive = if project == TFQM_BUILD { imported_lakefile(root)? } else { None };
    for key in project {
        let bytes = if let Some(lakefile) = archive {
            archived_input(root, key, lakefile)?
        } else {
            input_bytes(root, key)?
        };
        result.push((key.to_owned(), hex::encode(Sha256::digest(bytes))));
    }
    Ok(result)
}

/// Every `#print axioms` report, by declaration, in order of first appearance.
pub fn parse_all_reports(text: &str) -> Check<Vec<(String, Vec<Vec<String>>)>> {
    let rx = rx()?;
    let mut out: Vec<(String, Vec<Vec<String>>)> = Vec::new();
    for c in rx.report.captures_iter(text) {
        let name = c.get(1).map_or("", |m| m.as_str()).to_string();
        let axioms: Vec<String> =
            c.get(2).map_or(vec![], |a| a.as_str().split(',').map(py_strip).filter(|s| !s.is_empty()).map(String::from).collect());
        match out.iter_mut().find(|(n, _)| *n == name) {
            Some((_, v)) => v.push(axioms),
            None => out.push((name, vec![axioms])),
        }
    }
    Ok(out)
}

fn parse_compiler_declarations(rx: &Rx, text: &str) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for c in rx.compiler_decl.captures_iter(text) {
        let (module, name) = (c.get(1).map_or("", |m| m.as_str()), c.get(2).map_or("", |m| m.as_str()));
        out.entry(module.to_string()).or_default().push(name.to_string());
    }
    out
}

fn json_str(s: &str, ascii: bool) -> String {
    let j = Json::Str(s.to_string());
    let t = if ascii { j.dump(false) } else { j.dump_unicode() };
    t.trim_end_matches('\n').to_string()
}

/// The Lean file that prints every audited declaration's axioms and checks the inventory against
/// the compiler's environment.
pub fn emit_text(inv: &Inventory) -> String {
    let mut lines: Vec<String> = MODULES.iter().map(|m| format!("import {m}")).collect();
    lines.push("import Lean".into());
    lines.push(String::new());
    for (module, names) in inv {
        lines.push(format!("-- {module}"));
        lines.extend(names.iter().map(|n| format!("#print axioms {n}")));
        lines.push(String::new());
    }
    let ind_aux: Vec<String> = IND_AUX.iter().map(|s| json_str(s, true)).collect();
    let entries: Vec<String> = inv
        .iter()
        .map(|(module, names)| {
            let lit: Vec<String> = names.iter().map(|n| json_str(n, false)).collect();
            format!("    (`{module}, [{}])", lit.join(", "))
        })
        .collect();
    let tail = [
        "-- Compiler-derived declaration check (independent of source regex parser)".to_string(),
        "open Lean Elab Command in".into(),
        "#eval liftTermElabM do".into(),
        "  let env ← getEnv".into(),
        format!("  let indAux : List String := [{}]", ind_aux.join(", ")),
        "  let expected : List (Name × List String) := [".into(),
        entries.join(",\n"),
        "  ]".into(),
        "  for (modName, want) in expected do".into(),
        "    let some modIdx := env.getModuleIdx? modName | throwError s!\"missing module {modName}\"".into(),
        "    let modData := env.header.moduleData[modIdx.toNat]!".into(),
        "    let mut found : List String := []".into(),
        "    for name in modData.constNames do".into(),
        "      if name.isInternalDetail then continue".into(),
        "      match env.find? name with".into(),
        "      | some (.ctorInfo _) | some (.recInfo _) => continue".into(),
        "      | _ => pure ()".into(),
        "      if env.isProjectionFn name then continue".into(),
        "      if let .str p s := name then".into(),
        "        if let some (.ctorInfo _) := env.find? p then continue".into(),
        "        if indAux.contains s then".into(),
        "          if let some (.inductInfo _) := env.find? p then continue".into(),
        "      let rendered := name.toString (escape := false)".into(),
        "      found := rendered :: found".into(),
        "      IO.println s!\"COMPILER_DECL:{modName}:{rendered}\"".into(),
        "      if !want.contains rendered then".into(),
        "        throwError s!\"compiler declaration missing from audit inventory in {modName}: {rendered}\"".into(),
        "    for w in want do".into(),
        "      if !found.contains w then".into(),
        "        throwError s!\"audit inventory declaration missing from compiler environment in {modName}: {w}\"".into(),
        String::new(),
    ];
    lines.extend(tail);
    lines.join("\n")
}

fn inventory_json(inv: &Inventory) -> Json {
    Json::Obj(inv.iter().map(|(m, n)| (m.clone(), Json::from(n.clone()))).collect())
}

fn inventory_value(inv: &Inventory) -> Value {
    Value::Object(inv.iter().map(|(m, n)| (m.clone(), Value::from(n.clone()))).collect())
}

fn str_list(v: Option<&Value>) -> Option<Vec<String>> {
    v?.as_array()?.iter().map(|x| x.as_str().map(String::from)).collect()
}

/// What `verify` reads from the repository: the pins, the inventory and the source scan.
pub struct Sources {
    pub pins: Vec<(String, String)>,
    pub inventory: Result<Inventory, String>,
    pub scan: Result<(Vec<String>, Vec<String>), String>,
}

impl Sources {
    pub fn read(root: &Path) -> Check<Sources> {
        Self::read_for_project(root, build_inputs(root))
    }

    fn read_for_project(root: &Path, project: [&str; 3]) -> Check<Sources> {
        Ok(Sources {
            pins: pins_for_project(root, project)?,
            inventory: inventory(root).map_err(|e| e.0),
            scan: forbidden_tokens(root).and_then(|f| Ok((f, unpinned_imports(root)?))).map_err(|e| e.0),
        })
    }
}

/// Every reason the Lean output and sources fail the expectation; empty means the audit passes.
pub fn verify(root: &Path, lean_output: &str, expectation: &Value) -> Check<Vec<String>> {
    let historical = expectation.get("pins").and_then(Value::as_object)
        .is_some_and(|pins| TFQM_BUILD.iter().all(|key| pins.contains_key(*key)));
    let project = if historical { TFQM_BUILD } else { build_inputs(root) };
    verify_sources(&Sources::read_for_project(root, project)?, lean_output, expectation)
}

/// [`verify`] on sources already read.
pub fn verify_sources(src: &Sources, lean_output: &str, expectation: &Value) -> Check<Vec<String>> {
    let rx = rx()?;
    let mut errors = Vec::new();
    check_expectation_fields(rx, expectation, &mut errors);
    check_pins(&src.pins, expectation, &mut errors);
    let exp_decls = expectation.get("declarations").and_then(Value::as_object);
    check_expected_declarations(exp_decls, &mut errors);
    match &src.inventory {
        Ok(inv) => {
            if Some(&inventory_value(inv)) != expectation.get("declarations") {
                errors.push("declaration inventory differs from the expectation file (run `update` after review)".into());
            }
        }
        Err(e) => errors.push(format!("inventory error: {e}")),
    }
    check_compiler_declarations(rx, lean_output, exp_decls, &mut errors);
    match &src.scan {
        Ok((forbidden, unpinned)) => {
            errors.extend(forbidden.iter().map(|h| format!("forbidden token: {h}")));
            errors.extend(unpinned.iter().map(|h| format!("unpinned import: {h}")));
        }
        Err(e) => errors.push(format!("source scan error: {e}")),
    }
    if rx.bounded(lean_output, "error", &[], &[]) {
        errors.push("Lean output contains an error line".into());
    }
    check_reports(rx, lean_output, expectation, exp_decls, &mut errors)?;
    Ok(errors)
}

/// The schema, and the fields the Python audit never checked: `modules`, `dependencies` and
/// `allowed_axioms` must not differ from, or widen, the lists in this file.
fn check_expectation_fields(rx: &Rx, expectation: &Value, errors: &mut Vec<String>) {
    let schema = expectation.get("schema_version");
    if schema.and_then(Value::as_str) != Some(SCHEMA) {
        errors.push(format!("expectation schema is {}, want '{SCHEMA}'", schema.map_or("None".into(), |v| rx.repr_value(v))));
    }
    if expectation.get("modules") != Some(&Value::from(MODULES.to_vec())) {
        errors.push("expectation modules differ from the audited modules".into());
    }
    if expectation.get("dependencies") != Some(&Value::from(DEPENDENCIES.to_vec())) {
        errors.push("expectation dependencies differ from the pinned dependencies".into());
    }
    let Some(given) = expectation.get("allowed_axioms") else { return };
    match str_list(Some(given)) {
        None => errors.push("expectation allowed_axioms is not a list of strings".into()),
        Some(list) => {
            let wider: BTreeSet<String> = list.into_iter().filter(|a| !ALLOWED_AXIOMS.contains(&a.as_str())).collect();
            if !wider.is_empty() {
                errors.push(format!("expectation allowed_axioms go beyond {}: {}", ALLOWED_AXIOMS.join(", "), rx.list_repr(&wider)));
            }
        }
    }
}

fn check_pins(current: &[(String, String)], expectation: &Value, errors: &mut Vec<String>) {
    let empty = serde_json::Map::new();
    let exp_pins = expectation.get("pins").and_then(Value::as_object).unwrap_or(&empty);
    for (path, digest) in exp_pins {
        let now = current.iter().find(|(p, _)| p == path).map(|(_, d)| d.as_str());
        if now.is_none() || now != digest.as_str() {
            errors.push(format!("stale source pin: {path}"));
        }
    }
    for (path, _) in current {
        if !exp_pins.contains_key(path) {
            errors.push(format!("unpinned source: {path}"));
        }
    }
}

fn check_expected_declarations(exp_decls: Option<&serde_json::Map<String, Value>>, errors: &mut Vec<String>) {
    let Some(d) = exp_decls.filter(|d| d.len() == MODULES.len() && MODULES.iter().all(|m| d.contains_key(*m))) else {
        errors.push("expectation declarations missing required modules".into());
        return;
    };
    for module in MODULES {
        match str_list(d.get(module)) {
            Some(names) if !names.is_empty() => {
                if names.iter().collect::<BTreeSet<_>>().len() != names.len() {
                    errors.push(format!("duplicate expected declaration names: {module}"));
                }
            }
            _ => errors.push(format!("empty expected declaration inventory: {module}")),
        }
    }
}

fn check_compiler_declarations(rx: &Rx, lean_output: &str, exp_decls: Option<&serde_json::Map<String, Value>>, errors: &mut Vec<String>) {
    let compiler = parse_compiler_declarations(rx, lean_output);
    for module in compiler.keys().filter(|m| !MODULES.contains(&m.as_str())) {
        errors.push(format!("unexpected compiler declaration module: {module}"));
    }
    let Some(d) = exp_decls else { return };
    for module in MODULES {
        let want: BTreeSet<String> = str_list(d.get(module)).unwrap_or_default().into_iter().collect();
        let got_list = compiler.get(module).cloned().unwrap_or_default();
        let got: BTreeSet<String> = got_list.iter().cloned().collect();
        if got.len() != got_list.len() {
            errors.push(format!("duplicate compiler declaration in {module}"));
        }
        if got != want {
            errors.push(format!("compiler declaration inventory differs for {module}"));
        }
    }
}

fn check_reports(
    rx: &Rx,
    lean_output: &str,
    expectation: &Value,
    exp_decls: Option<&serde_json::Map<String, Value>>,
    errors: &mut Vec<String>,
) -> Check<()> {
    let all = parse_all_reports(lean_output)?;
    for (name, entries) in &all {
        let Some((head, rest)) = entries.split_first() else { continue };
        if entries.len() > 1 {
            let first: BTreeSet<&String> = head.iter().collect();
            if rest.iter().any(|o| o.iter().collect::<BTreeSet<_>>() != first) {
                errors.push(format!("contradictory duplicate reports for {name}"));
            } else {
                errors.push(format!("duplicate report for {name}"));
            }
        }
    }
    let reports: BTreeMap<&String, BTreeSet<&String>> = all.iter().map(|(n, e)| (n, e.iter().flatten().collect())).collect();
    // The expectation can narrow the allowlist, never widen it.
    let allowed: BTreeSet<String> = str_list(expectation.get("allowed_axioms"))
        .unwrap_or_else(|| ALLOWED_AXIOMS.iter().map(|s| s.to_string()).collect())
        .into_iter()
        .filter(|a| ALLOWED_AXIOMS.contains(&a.as_str()))
        .collect();
    let mut expected: BTreeSet<String> = BTreeSet::new();
    for names in exp_decls.into_iter().flat_map(|d| d.values()) {
        for name in str_list(Some(names)).unwrap_or_default() {
            expected.insert(name.clone());
            match reports.get(&name) {
                None => errors.push(format!("missing report: {name}")),
                Some(axioms) => {
                    let extra: Vec<&String> = axioms.iter().copied().filter(|a| !allowed.contains(*a)).collect();
                    if !extra.is_empty() {
                        errors.push(format!("unexpected axioms for {name}: {}", rx.list_repr(extra)));
                    }
                }
            }
        }
    }
    for name in reports.keys().filter(|n| !expected.contains(**n)) {
        errors.push(format!("unexpected report: {name}"));
    }
    Ok(())
}

/// The expectation file `update` writes, from the current sources.
pub fn expectation(root: &Path) -> Check<Json> {
    let pins = pins(root)?;
    let toolchain = read(root, build_inputs(root)[0])?;
    Ok(Json::Obj(vec![
        ("schema_version".into(), SCHEMA.into()),
        ("authority_effect".into(), "None".into()),
        ("note".into(), NOTE.into()),
        ("modules".into(), Json::from(MODULES.to_vec())),
        ("dependencies".into(), Json::from(DEPENDENCIES.to_vec())),
        ("allowed_axioms".into(), Json::from(ALLOWED_AXIOMS.to_vec())),
        ("pins".into(), Json::Obj(pins.into_iter().map(|(p, d)| (p, Json::Str(d))).collect())),
        ("declarations".into(), inventory_json(&inventory(root)?)),
        ("lean_toolchain".into(), py_strip(&toolchain).into()),
    ]))
}

/// The `verify` summary: `{"all_passed", "declarations_checked", "errors"}`.
pub fn summary(errors: &[String], expectation: &Value) -> Json {
    let checked: usize = expectation
        .get("declarations")
        .and_then(Value::as_object)
        .map_or(0, |d| d.values().filter_map(Value::as_array).map(Vec::len).sum());
    Json::Obj(vec![
        ("all_passed".into(), Json::Bool(errors.is_empty())),
        ("declarations_checked".into(), Json::from(checked)),
        ("errors".into(), Json::from(errors.to_vec())),
    ])
}

/// The printed form of `inventory`.
pub fn inventory_text(inv: &Inventory) -> String {
    inventory_json(inv).dump_unicode()
}

/// `{"written": path, "declarations": n}` on one line, as the maintainer commands print it.
pub fn written_line(path: &str, count: usize) -> String {
    format!("{{\"written\": {}, \"declarations\": {count}}}\n", json_str(path, true))
}

/// One `lean-audit` command, as read from the command line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Inventory,
    Emit { target: String },
    Verify { lean_output: String, expectation: String },
    Update { lean_output: String, expectation: String },
}

/// Read the arguments after `lean-audit`: the command, its own arguments, and `--root PATH`.
/// A flag's value is the next argument or follows `=` (`--lean-output=PATH`), as in argparse.
/// Returns the command and the root, or the usage error (exit 2).
pub fn parse_args(args: impl IntoIterator<Item = String>) -> Result<(Command, Option<PathBuf>), String> {
    fn value(it: &mut impl Iterator<Item = String>, flag: &str, inline: Option<&str>) -> Result<String, String> {
        inline.map(str::to_string).or_else(|| it.next()).ok_or(format!("{flag} needs a path"))
    }
    let mut it = args.into_iter();
    let (mut cmd, mut positional, mut root, mut lean_output, mut exp) = (None, Vec::new(), None, None, None);
    while let Some(a) = it.next() {
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v)),
            _ => (a.as_str(), None),
        };
        match flag {
            "--root" => root = Some(PathBuf::from(value(&mut it, flag, inline)?)),
            "--lean-output" => lean_output = Some(value(&mut it, flag, inline)?),
            "--expectation" => exp = Some(value(&mut it, flag, inline)?),
            f if f.starts_with('-') => return Err(format!("unknown flag {f:?}")),
            _ if cmd.is_none() => cmd = Some(a),
            _ => positional.push(a),
        }
    }
    let cmd: String = cmd.ok_or("missing lean-audit command")?;
    let extra = |skip: usize| positional.get(skip).map(|p| format!("unexpected argument {p:?}"));
    let command = match cmd.as_str() {
        "inventory" | "emit" => {
            if lean_output.is_some() || exp.is_some() {
                return Err(format!("{cmd} takes no --lean-output or --expectation"));
            }
            if cmd == "inventory" {
                if let Some(e) = extra(0) {
                    return Err(e);
                }
                Command::Inventory
            } else {
                if let Some(e) = extra(1) {
                    return Err(e);
                }
                Command::Emit { target: positional.first().cloned().ok_or("emit needs a TARGET path")? }
            }
        }
        "verify" | "update" => {
            if let Some(e) = extra(0) {
                return Err(e);
            }
            let lean_output = lean_output.ok_or(format!("{cmd} needs --lean-output PATH"))?;
            let expectation = exp.unwrap_or_else(|| EXPECTATION.to_string());
            if cmd == "verify" {
                Command::Verify { lean_output, expectation }
            } else {
                Command::Update { lean_output, expectation }
            }
        }
        other => return Err(format!("unknown lean-audit command {other:?}")),
    };
    Ok((command, root))
}

/// Run one audit command. Returns the text to print and whether it passed.
pub fn run(root: &Path, command: &Command) -> Check<(String, bool)> {
    match command {
        Command::Inventory => Ok((inventory_text(&inventory(root)?), true)),
        Command::Emit { target } => {
            let inv = inventory(root)?;
            let path = Path::new(target);
            if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
                std::fs::create_dir_all(parent).map_err(|e| CheckError(format!("cannot create {}: {e}", parent.display())))?;
            }
            std::fs::write(path, emit_text(&inv)).map_err(|e| CheckError(format!("cannot write {target}: {e}")))?;
            Ok((written_line(target, inv.iter().map(|(_, n)| n.len()).sum()), true))
        }
        Command::Verify { lean_output, expectation: rel } | Command::Update { lean_output, expectation: rel } => {
            let bytes = std::fs::read(lean_output).map_err(|e| CheckError(format!("cannot read {lean_output}: {e}")))?;
            let output = universal_newlines(&String::from_utf8_lossy(&bytes));
            if matches!(command, Command::Update { .. }) {
                update(root, &output, rel)
            } else {
                verify_file(root, &output, rel)
            }
        }
    }
}

fn update(root: &Path, lean_output: &str, rel: &str) -> Check<(String, bool)> {
    if imported_lakefile(root)?.is_some() {
        return err("Omega replays the imported TFQM receipt. Run lean-audit update in the TFQM producer checkout with fresh compiler output.".to_owned());
    }
    let exp = expectation(root)?;
    let errors = verify(root, lean_output, &exp.to_value())?;
    if !errors.is_empty() {
        let j = Json::Obj(vec![("all_passed".into(), Json::Bool(false)), ("errors".into(), Json::from(errors))]);
        return Ok((j.dump_unicode(), false));
    }
    std::fs::write(root.join(rel), exp.dump_unicode()).map_err(|e| CheckError(format!("cannot write {rel}: {e}")))?;
    let count = inventory(root)?.iter().map(|(_, n)| n.len()).sum();
    Ok((written_line(rel, count), true))
}

fn verify_file(root: &Path, lean_output: &str, rel: &str) -> Check<(String, bool)> {
    let path = root.join(rel);
    if !path.is_file() {
        let msg = format!("missing expectation file {rel}");
        return Ok((format!("{{\"all_passed\": false, \"errors\": [{}]}}\n", json_str(&msg, true)), false));
    }
    let text = read(root, rel)?;
    let exp: Value = serde_json::from_str(&text).map_err(|e| CheckError(format!("bad expectation JSON in {rel}: {e}")))?;
    let errors = verify(root, lean_output, &exp)?;
    Ok((summary(&errors, &exp).dump_unicode(), errors.is_empty()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_built_in_patterns_compile() {
        assert!(rx().is_ok());
    }

    /// Expected strings are Python 3.13 `repr` output.
    #[test]
    fn repr_matches_python() {
        let rx = rx().unwrap();
        for (s, want) in [
            ("plain", "'plain'"),
            ("it's", "\"it's\""),
            ("a'b\"c", "'a\\'b\"c'"),
            ("x 'y\\ z", "\"x 'y\\\\ z\""),
            ("tab\there\r\n", "'tab\\there\\r\\n'"),
            ("\u{1f}\u{7f}", "'\\x1f\\x7f'"),
            ("a\u{a0}b", "'a\\xa0b'"),
            ("c\u{200b}d\u{feff}", "'c\\u200bd\\ufeff'"),
            ("f\u{2080} \u{3b9} \u{e9}", "'f\u{2080} \u{3b9} \u{e9}'"),
            ("\u{e0001}", "'\\U000e0001'"),
        ] {
            assert_eq!(rx.repr(s), want, "{s:?}");
        }
    }

    /// Expected strings are Python 3.13 `repr(json.loads(text))` output.
    #[test]
    fn value_repr_matches_python() {
        let rx = rx().unwrap();
        for (text, want) in [
            ("null", "None"),
            ("true", "True"),
            ("false", "False"),
            ("2", "2"),
            ("-7", "-7"),
            ("1.5", "1.5"),
            ("1.0", "1.0"),
            ("1e16", "1e+16"),
            ("1e15", "1000000000000000.0"),
            ("0.0001", "0.0001"),
            ("0.00001", "1e-05"),
            ("-2.5e-7", "-2.5e-07"),
            ("123.456", "123.456"),
            ("-0.0", "-0.0"),
            ("0.5", "0.5"),
            ("1e100", "1e+100"),
            ("123456789012345678", "123456789012345678"),
            ("[\"v1\", null]", "['v1', None]"),
            ("{\"a\": [1, true]}", "{'a': [1, True]}"),
        ] {
            let v: Value = serde_json::from_str(text).unwrap();
            assert_eq!(rx.repr_value(&v), want, "{text}");
        }
    }

    #[test]
    fn python_whitespace_and_word_classes() {
        let rx = rx().unwrap();
        for c in ['\u{1c}', '\u{1d}', '\u{1e}', '\u{1f}', ' ', '\t', '\u{a0}', '\u{3000}'] {
            assert!(py_space(c), "{c:?}");
        }
        for c in ['\u{200b}', '\u{feff}', 'a'] {
            assert!(!py_space(c), "{c:?}");
        }
        // Python's \w takes subscript and superscript digits, and not combining marks or `‿`.
        for c in ['\u{2081}', '\u{b2}', '_', '\u{3b9}', '\u{211d}'] {
            assert!(rx.is_word(c), "{c:?}");
        }
        for c in ['\u{301}', '\u{203f}', '.', '\'', '\u{ab}', '\u{345}'] {
            assert!(!rx.is_word(c), "{c:?}");
        }
    }
}
