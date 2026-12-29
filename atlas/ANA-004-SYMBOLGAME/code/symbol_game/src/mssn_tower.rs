//! MSS-N tower grammar, level activation and the pinned stage table.
//!
//! AuthorityEffect: None.
//!
//! Moved from the PFP Python modules `mathematics/tower/grammar.py`,
//! `tower/parser.py` (`parse_packet`) and `tower/registry.py` (`STAGES`).
//! The grammar is `packet ::= <> | <word> | op<packet*>` over Sigma36
//! (`0-9a-z`). Two error profiles are kept because the Python callers keep
//! both: `grammar` (the original `grammar.parse`) and `wire` (the stricter
//! `parser.parse_packet`, which also refuses empty input and any character
//! outside Gamma38 before parsing). Positions count characters, as Python does.

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

/// Nesting deeper than this is refused; Python stopped with RecursionError near 1000.
pub const MAX_NESTING_DEPTH: usize = 900;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Packet {
    Diff,
    Atom(String),
    App(Vec<Packet>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Profile {
    Grammar,
    Wire,
}

impl Profile {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "grammar" => Some(Self::Grammar),
            "wire" => Some(Self::Wire),
            _ => None,
        }
    }
}

/// A parse refusal. `kind` is `syntax`, `lexical` or `depth`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub kind: &'static str,
    pub message: String,
    pub reason: String,
    pub position: usize,
}

impl ParseError {
    pub fn to_json(&self) -> Value {
        json!({
            "kind": self.kind,
            "message": self.message,
            "reason": self.reason,
            "position": self.position,
        })
    }
}

pub fn is_sigma36(ch: char) -> bool {
    ch.is_ascii_digit() || ch.is_ascii_lowercase()
}

fn is_gamma38(ch: char) -> bool {
    is_sigma36(ch) || ch == '<' || ch == '>'
}

fn python_hidden(ch: char) -> bool {
    let c = ch as u32;
    ch.is_control()
        || matches!(
            c,
            0xa0 | 0xad
                | 0x1680
                | 0x2000..=0x200f
                | 0x2028..=0x202f
                | 0x205f..=0x2064
                | 0x3000
                | 0xfeff
        )
}

/// The Python `repr()` of a string, for the characters these errors can name.
pub fn py_repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if python_hidden(c) => {
                let v = c as u32;
                if v < 0x100 {
                    out.push_str(&format!("\\x{v:02x}"));
                } else if v < 0x10000 {
                    out.push_str(&format!("\\u{v:04x}"));
                } else {
                    out.push_str(&format!("\\U{v:08x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

struct Messages {
    eof_name: &'static str,
}

fn syntax(message: String, reason: String, position: usize) -> ParseError {
    ParseError {
        kind: "syntax",
        message,
        reason,
        position,
    }
}

fn unclosed(profile: Profile, position: usize) -> ParseError {
    let message = match profile {
        Profile::Grammar => "reached end of input while inside an application",
        Profile::Wire => "Unexpected EOF inside application",
    };
    syntax(
        message.to_owned(),
        "unclosed application".to_owned(),
        position,
    )
}

fn unterminated(profile: Profile, bad: &str, position: usize) -> ParseError {
    match profile {
        Profile::Grammar => syntax(
            format!("expected '>' to close an atom/diff, found {bad}"),
            format!("unterminated atom/diff before {bad}"),
            position,
        ),
        Profile::Wire => syntax(
            format!("Expected '>' to close atom/diff, found {bad}"),
            format!("unterminated atom/diff before {bad}"),
            position,
        ),
    }
}

fn bare(profile: Profile, bad: &str, position: usize) -> ParseError {
    match profile {
        Profile::Grammar => syntax(
            format!(
                "expected a packet ('<...' or 'op<...') but found bare content starting with {bad}"
            ),
            format!("unwrapped/bare content starting with {bad}"),
            position,
        ),
        Profile::Wire => syntax(
            format!("Expected packet starting with '<' or 'op<', found bare {bad}"),
            format!("unwrapped bare content starting with {bad}"),
            position,
        ),
    }
}

fn trailing(profile: Profile, rest: &str, position: usize) -> ParseError {
    let rest = py_repr(rest);
    match profile {
        Profile::Grammar => syntax(
            format!("trailing content after the outer packet: {rest}"),
            "more than one outer packet (parsing law 1 violation)".to_owned(),
            position,
        ),
        Profile::Wire => syntax(
            format!("Trailing content after outer packet: {rest}"),
            "multiple outer packets or trailing garbage".to_owned(),
            position,
        ),
    }
}

fn messages(profile: Profile) -> Messages {
    match profile {
        Profile::Grammar => Messages {
            eof_name: "<end of input>",
        },
        Profile::Wire => Messages { eof_name: "<EOF>" },
    }
}

/// Parse a complete input as exactly one outer packet.
pub fn parse(text: &str, profile: Profile) -> Result<Packet, ParseError> {
    let chars: Vec<char> = text.chars().collect();
    if profile == Profile::Wire {
        if chars.is_empty() {
            return Err(syntax(
                "Input string is empty".to_owned(),
                "empty input".to_owned(),
                0,
            ));
        }
        if let Some((index, ch)) = chars.iter().enumerate().find(|(_, c)| !is_gamma38(**c)) {
            let shown = py_repr(&ch.to_string());
            return Err(ParseError {
                kind: "lexical",
                message: format!("Illegal character {shown}"),
                reason: format!("character {shown} outside wire alphabet Gamma38"),
                position: index,
            });
        }
    }
    let names = messages(profile);
    let bad_at = |pos: usize| -> String {
        match chars.get(pos) {
            Some(c) => py_repr(&c.to_string()),
            None => py_repr(names.eof_name),
        }
    };
    let n = chars.len();
    let mut pos = 0usize;
    let mut frames: Vec<Vec<Packet>> = Vec::new();
    let mut pending: Option<Packet> = None;
    loop {
        if let Some(done) = pending.take() {
            match frames.last_mut() {
                None => {
                    if pos < n {
                        let rest: String = chars[pos..].iter().collect();
                        return Err(trailing(profile, &rest, pos));
                    }
                    return Ok(done);
                }
                Some(frame) => frame.push(done),
            }
        } else if chars[pos..].starts_with(&['o', 'p', '<']) {
            pos += 3;
            frames.push(Vec::new());
            if frames.len() > MAX_NESTING_DEPTH {
                return Err(ParseError {
                    kind: "depth",
                    message: format!("nesting deeper than {MAX_NESTING_DEPTH} applications"),
                    reason: "nesting depth limit".to_owned(),
                    position: pos,
                });
            }
        } else if chars.get(pos) == Some(&'<') {
            pos += 1;
            let start = pos;
            while pos < n && is_sigma36(chars[pos]) {
                pos += 1;
            }
            if chars.get(pos) != Some(&'>') {
                return Err(unterminated(profile, &bad_at(pos), pos));
            }
            let word: String = chars[start..pos].iter().collect();
            pos += 1;
            pending = Some(if word.is_empty() {
                Packet::Diff
            } else {
                Packet::Atom(word)
            });
            continue;
        } else {
            return Err(bare(profile, &bad_at(pos), pos));
        }
        // Inside the innermost application: close it or read the next child.
        if pos >= n {
            return Err(unclosed(profile, pos));
        }
        if chars[pos] == '>' {
            pos += 1;
            let children = frames.pop().unwrap_or_default();
            pending = Some(Packet::App(children));
        }
    }
}

/// The canonical wire text of a packet; `serialize(parse(x)) == x` for valid `x`.
pub fn serialize(packet: &Packet) -> String {
    let mut out = String::new();
    let mut stack: Vec<(&Packet, usize)> = vec![(packet, 0)];
    while let Some((node, next)) = stack.pop() {
        match node {
            Packet::Diff => out.push_str("<>"),
            Packet::Atom(word) => {
                out.push('<');
                out.push_str(word);
                out.push('>');
            }
            Packet::App(children) => {
                if next == 0 {
                    out.push_str("op<");
                }
                if next < children.len() {
                    stack.push((node, next + 1));
                    stack.push((&children[next], 0));
                } else {
                    out.push('>');
                }
            }
        }
    }
    out
}

/// The JSON form the Python adapter decodes: `diff`, `atom` with `w`, `app` with `c`.
pub fn to_json(packet: &Packet) -> Value {
    match packet {
        Packet::Diff => json!({"t": "diff"}),
        Packet::Atom(word) => json!({"t": "atom", "w": word}),
        Packet::App(children) => {
            json!({"t": "app", "c": children.iter().map(to_json).collect::<Vec<_>>()})
        }
    }
}

/// Is the packet legal at MSS level `level`? Only levels 0 and 1 are declared.
pub fn is_active_at_level(packet: &Packet, level: i64) -> Result<bool, String> {
    match level {
        0 => Ok(matches!(packet, Packet::Diff)),
        1 => {
            let mut stack = vec![packet];
            while let Some(node) = stack.pop() {
                match node {
                    Packet::Diff => {}
                    Packet::Atom(word) => {
                        if !word.chars().all(|c| c == '0' || c == '1') {
                            return Ok(false);
                        }
                    }
                    Packet::App(children) => stack.extend(children.iter()),
                }
            }
            Ok(true)
        }
        other => Err(undeclared_level(&other.to_string())),
    }
}

pub fn undeclared_level(level: &str) -> String {
    format!(
        "no declared active alphabet for level {level} (only level 0 and level 1 are modeled \
         by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
    )
}

/// The MSS-N stage table, pinned by its SHA-256 (row N is level N).
pub const STAGE_TABLE: &str =
    include_str!("../../../../omega_engine_pfp/infrastructure/reach/data/stages.tsv");
pub const STAGE_TABLE_SHA256: &str =
    "3cdcabe424ac12a11d70db3dfd697239f8a6f93b98f059cacf511553e14698e7";
const STAGE_HEADER: &str =
    "level|title|capability_a|capability_b|local_verification_obligation|counterexample";
pub const STAGE_COUNT: usize = 101;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StageRow {
    pub level: usize,
    pub title: String,
    pub capability_a: String,
    pub capability_b: String,
    pub obligation: String,
    pub counterexample: String,
}

/// Parse and check the pinned table: digest, header, six fields, levels 0..=100.
pub fn stage_rows() -> Result<Vec<StageRow>, String> {
    let digest = hex::encode(Sha256::digest(STAGE_TABLE.as_bytes()));
    if digest != STAGE_TABLE_SHA256 {
        return Err(format!(
            "STAGE_TABLE_PIN: digest {digest} differs from the pin"
        ));
    }
    if STAGE_TABLE.contains('\r') {
        return Err("STAGE_TABLE_FORMAT: the stage table must be LF-only".to_owned());
    }
    let mut lines = STAGE_TABLE.lines();
    if lines.next() != Some(STAGE_HEADER) {
        return Err("STAGE_TABLE_FORMAT: unexpected header".to_owned());
    }
    let mut rows = Vec::with_capacity(STAGE_COUNT);
    for (expected, line) in lines.enumerate() {
        let fields: Vec<&str> = line.split('|').collect();
        if fields.len() != 6 || fields[0] != expected.to_string() {
            return Err(format!("STAGE_TABLE_FORMAT: row {expected} is malformed"));
        }
        rows.push(StageRow {
            level: expected,
            title: fields[1].to_owned(),
            capability_a: fields[2].to_owned(),
            capability_b: fields[3].to_owned(),
            obligation: fields[4].to_owned(),
            counterexample: fields[5].to_owned(),
        });
    }
    if rows.len() != STAGE_COUNT {
        return Err(format!(
            "STAGE_TABLE_FORMAT: expected {STAGE_COUNT} rows, found {}",
            rows.len()
        ));
    }
    Ok(rows)
}

pub fn stages_json() -> Result<Value, String> {
    let rows = stage_rows()?;
    Ok(json!({
        "schema": "omega.pfp.tower_stages.v1",
        "table_sha256": STAGE_TABLE_SHA256,
        "stages": rows.iter().map(|row| json!({
            "level": row.level,
            "title": row.title,
            "capability_a": row.capability_a,
            "capability_b": row.capability_b,
            "obligation": row.obligation,
            "counterexample": row.counterexample,
        })).collect::<Vec<_>>(),
    }))
}

#[cfg(test)]
#[path = "mssn_tower_tests.rs"]
mod tests;
