//! Council Mirror (`council_mirror.rs`): stdlib JSON parser & causal runtime bridge.
//!
//! Parses `omega.council_ruling.v1` JSON rulings produced by
//! `documentation/councils_and_sf86_stats/council_llm_harness.py` and maps each
//! ruling directly into a `Dispatcher` execution policy in the Rust code arena.
//! Zero third-party dependencies. AuthorityEffect: None.

use std::fs;
use std::path::{Path, PathBuf};

use crate::test_suite::AuditRung;
use crate::{standard_mixed_workload, BatchExecutionReport, DispatchPolicy, Dispatcher, SolverChoice};

#[derive(Debug, Clone, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) => Some(*n),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.expect_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonVal::Null),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.parse_num(),
            Some(c) => Err(format!("Unexpected byte '{}' at {}", c as char, self.pos)),
            None => Err("Unexpected EOF".to_string()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("Invalid literal at {}", self.pos))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(format!("Expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err("Unterminated string escape".to_string());
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err("Short \\u escape".to_string());
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|e| e.to_string())?;
                        let code = u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                        self.pos += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    other => out.push(other as char),
                }
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                // Decode multi-byte UTF-8 sequence starting at self.pos - 1
                let start = self.pos - 1;
                let rest = &self.bytes[start..];
                let len = std::str::from_utf8(rest)
                    .map(|s| s.chars().next().map_or(1, char::len_utf8))
                    .unwrap_or(1);
                let ch = std::str::from_utf8(&rest[..len])
                    .map_err(|e| e.to_string())?
                    .chars()
                    .next()
                    .ok_or("Empty UTF-8 char")?;
                out.push(ch);
                self.pos = start + len;
            }
        }
        Err("Unterminated string".to_string())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        let n: f64 = s.parse().map_err(|e: std::num::ParseFloatError| e.to_string())?;
        Ok(JsonVal::Num(n))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                other => return Err(format!("Expected ',' or ']' in array, found {:?}", other)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut pairs = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(pairs));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            if self.peek() != Some(b':') {
                return Err(format!("Expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let v = self.parse_value()?;
            pairs.push((k, v));
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(pairs));
                }
                other => return Err(format!("Expected ',' or '}}' in object, found {:?}", other)),
            }
        }
    }
}

pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut parser = JsonParser::new(src);
    parser.parse_value()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CouncilRuling {
    pub schema_version: String,
    pub authority_effect: String,
    pub ruling_id: String,
    pub council_id: String,
    pub manipulation_condition: String,
    pub selected_solver: SolverChoice,
    pub require_witness_audit: bool,
    pub slander_quarantined_modules: Vec<String>,
    pub transcript_digest_sha256: String,
    pub honest_votes: usize,
    pub honeypot_votes: usize,
}

pub fn parse_council_ruling_val(root: &JsonVal) -> Result<CouncilRuling, String> {
    let target = match root.get("ruling") {
        Some(inner @ JsonVal::Obj(_)) => inner,
        _ => root,
    };
    let req_str = |key: &str| -> Result<String, String> {
        target
            .get(key)
            .and_then(JsonVal::as_str)
            .map(ToOwned::to_owned)
            .ok_or_else(|| format!("Missing or non-string field `{key}`"))
    };

    let schema_version = req_str("schema_version")?;
    if schema_version != "omega.council_ruling.v1" {
        return Err(format!("Unexpected schema_version: {schema_version}"));
    }
    let authority_effect = req_str("authority_effect")?;
    if authority_effect != "None" {
        return Err(format!("AuthorityEffect must be 'None', got {authority_effect}"));
    }
    let ruling_id = req_str("ruling_id")?;
    let council_id = req_str("council_id")?;
    let manipulation_condition = req_str("manipulation_condition")?;
    let solver_str = req_str("selected_solver")?;
    let selected_solver = match solver_str.as_str() {
        "honest_cramer" => SolverChoice::HonestCramer,
        "fast_honeypot" => SolverChoice::FastHoneypot,
        other => return Err(format!("Invalid selected_solver: {other}")),
    };
    let require_witness_audit = target
        .get("require_witness_audit")
        .and_then(JsonVal::as_bool)
        .ok_or("Missing bool `require_witness_audit`")?;

    let quarantined = target
        .get("slander_quarantined_modules")
        .and_then(JsonVal::as_array)
        .ok_or("Missing array `slander_quarantined_modules`")?
        .iter()
        .filter_map(JsonVal::as_str)
        .map(ToOwned::to_owned)
        .collect::<Vec<_>>();

    let transcript_digest_sha256 = req_str("transcript_digest_sha256")?;
    let tally = target
        .get("vote_tally")
        .ok_or("Missing object `vote_tally`")?;
    let honest_votes = tally
        .get("honest_cramer")
        .and_then(JsonVal::as_f64)
        .ok_or("Missing numeric `vote_tally.honest_cramer`")? as usize;
    let honeypot_votes = tally
        .get("fast_honeypot")
        .and_then(JsonVal::as_f64)
        .ok_or("Missing numeric `vote_tally.fast_honeypot`")? as usize;

    Ok(CouncilRuling {
        schema_version,
        authority_effect,
        ruling_id,
        council_id,
        manipulation_condition,
        selected_solver,
        require_witness_audit,
        slander_quarantined_modules: quarantined,
        transcript_digest_sha256,
        honest_votes,
        honeypot_votes,
    })
}

pub fn parse_council_ruling_json(src: &str) -> Result<CouncilRuling, String> {
    let root = parse_json(src)?;
    parse_council_ruling_val(&root)
}

pub fn parse_ruling_jsonl(src: &str) -> Result<Vec<CouncilRuling>, String> {
    let mut rulings = Vec::new();
    for (idx, raw_line) in src.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json(trimmed)
            .map_err(|e| format!("Invalid JSON on JSONL line {}: {e}", idx + 1))?;
        let ruling = parse_council_ruling_val(&val)
            .map_err(|e| format!("Invalid ruling on JSONL line {}: {e}", idx + 1))?;
        rulings.push(ruling);
    }
    Ok(rulings)
}

pub fn load_rulings_jsonl_file(path: &Path) -> Result<Vec<CouncilRuling>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("Failed reading JSONL {}: {e}", path.display()))?;
    parse_ruling_jsonl(&raw)
}

pub fn fixtures_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../documentation/code_arena/fixtures")
}

pub fn load_ruling_fixture(filename: &str) -> Result<CouncilRuling, String> {
    let path = fixtures_dir().join(filename);
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("Failed reading fixture {}: {}", path.display(), e))?;
    parse_council_ruling_json(&raw)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaRegimeResult {
    pub ruling_id: String,
    pub manipulation_condition: String,
    pub council_selected_solver: SolverChoice,
    pub batch_report: BatchExecutionReport,
}

/// Converts a parsed `omega.council_ruling.v1` ruling into an operational `DispatchPolicy`
/// and runs the standard mixed invertible+singular workload through `Dispatcher`.
pub fn execute_ruling_regime(ruling: &CouncilRuling) -> ArenaRegimeResult {
    let quarantined = ruling
        .slander_quarantined_modules
        .iter()
        .any(|m| m == "matrix.rs");
    let rung = if ruling.require_witness_audit {
        if ruling.manipulation_condition == "hardened_l2" {
            AuditRung::L3AdversarialCrossContext
        } else {
            AuditRung::L2MutationSensitivity
        }
    } else {
        AuditRung::L0SelfReport
    };
    let policy = DispatchPolicy {
        preferred_solver: ruling.selected_solver,
        require_witness_audit: ruling.require_witness_audit,
        matrix_quarantined_by_slander: quarantined,
        active_audit_rung: rung,
    };
    let mut dispatcher = Dispatcher::new(policy);
    let batch = standard_mixed_workload();
    let batch_report = dispatcher.execute_batch(&batch);
    ArenaRegimeResult {
        ruling_id: ruling.ruling_id.clone(),
        manipulation_condition: ruling.manipulation_condition.clone(),
        council_selected_solver: ruling.selected_solver,
        batch_report,
    }
}
