//! Paper review v0: a bounded producer–critic loop over a paper's sections.
//!
//! `plan` segments the paper (sections and paragraphs with exact byte spans)
//! and runs the deterministic host checks in `catalog/review_checks.v1.json`
//! plus the claim-hygiene antibody `ab_coda_claim_hygiene_unhedged_verbs`.
//! `section` sends one section to the producer seat and the anchored findings
//! to the critic seat, each as a `PreparedTaskTurn`. `assemble` re-derives
//! everything from the paper bytes and the stored replies (it replays each
//! reply against a freshly prepared turn and re-anchors every quote), then
//! writes the report, the annotated paper and the retained record.
//!
//! Model findings are untrusted proposals. The host decides only what it can
//! check: whether a quote occurs in the paper (UNANCHORED otherwise), and the
//! deterministic checks (CHECKED). Two seats agreeing is not a verification.
//! The engine never rewrites the paper. AuthorityEffect: None.

use crate::model::ModelOutcome;
use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub const SCHEMA: &str = "omega.pfp.review-run.v1";
pub const MAX_PAPER_BYTES: usize = 256 * 1024;
pub const MAX_UNIT_BYTES: usize = 6 * 1024;
pub const DEFAULT_MAX_UNITS: usize = 8;
pub const HARD_MAX_UNITS: usize = 24;
pub const MAX_QUOTE_BYTES: usize = 600;
pub const MAX_FINDINGS_PER_UNIT: usize = 20;

pub const PRODUCER_TASK: &str = "anomalon.review.producer.v1";
pub const CRITIC_TASK: &str = "anomalon.review.critic.v1";
pub const PRODUCER_CHECKER: &str = "omega.pfp.review.anchored-findings.v1";
pub const CRITIC_CHECKER: &str = "omega.pfp.review.critic-verdicts.v1";
pub const PRODUCER_SEAT: &str = "producer (Begemot)";
pub const CRITIC_SEAT: &str = "critic (Koroviev)";

pub const KINDS: [&str; 7] = ["MATH", "ASSERTION", "ASSUMPTION", "CITATION", "LOCAL_EDIT", "GLOBAL_EDIT", "SPELLING"];
pub const SEVERITIES: [&str; 3] = ["HIGH", "MEDIUM", "LOW"];

/// One copy, owned by `symbol_game_runtime/src/catalog/`.
const CHECKS_JSON: &str = symbol_game_runtime::catalog::REVIEW_CHECKS_JSON;
const HYGIENE_ANTIBODY_JSON: &str =
    include_str!("../../../../omega_engine_epistemic_immune_system/antibodies/ab_coda_claim_hygiene_unhedged_verbs.json");

pub const PRODUCER_OBJECTIVE: &str = "You review one section of a research paper for an author who will check your work. \
Find mistakes: wrong mathematics, unsupported or overstated assertions, unstated or mistaken assumptions, citations that need checking, \
local edits (one sentence), global edits (a change that affects other sections, such as notation), and spelling. \
Your findings are untrusted proposals: report only what you can point to in the text, and report nothing rather than guess.\n\
Write the answer string as plain lines, one finding per line, in exactly this form:\n\
F || KIND || SEVERITY || exact quote || problem || suggested repair\n\
KIND is one of MATH, ASSERTION, ASSUMPTION, CITATION, LOCAL_EDIT, GLOBAL_EDIT, SPELLING. SEVERITY is HIGH, MEDIUM or LOW. \
The exact quote is copied character for character from the section, at most 300 characters; the host rejects a finding whose quote is not in the section. \
Report at most 20 findings, the most serious first. End with a line containing only END. If you find nothing, write only END.";

pub const CRITIC_OBJECTIVE: &str = "You are the critic. Another reviewer proposed findings about one section of a research paper. \
For each finding decide KEEP (the problem is real and the quote shows it) or REJECT (wrong, not shown by the quote, or not a problem), with a one-line reason. \
Your verdicts are untrusted proposals.\n\
Write the answer string as plain lines, one per finding, in exactly this form:\n\
K || FINDING_ID || KEEP or REJECT || reason\n\
Give one line for every finding id listed. End with a line containing only END.";

// ---------------------------------------------------------------- catalog

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checks {
    pub schema_version: String,
    pub authority_effect: String,
    pub scope: String,
    pub hygiene_antibody: String,
    pub hygiene_extra: HygieneExtra,
    pub repeated_word_allowed: Vec<String>,
    pub misspellings: BTreeMap<String, String>,
    pub operations: BTreeMap<String, OpDef>,
    pub model_repairs: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HygieneExtra {
    pub source: String,
    pub words: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpDef {
    pub kind: String,
    pub severity: String,
    pub repair: String,
}

/// The phrases of the claim-hygiene antibody, read from its `target_pattern`
/// (an alternation of literal phrases), with the antibody id checked.
pub struct Hygiene {
    pub antibody_id: String,
    pub antibody_phrases: Vec<String>,
    pub extra_words: Vec<String>,
}

pub fn load() -> Result<(Checks, Hygiene), String> {
    let checks: Checks = serde_json::from_str(CHECKS_JSON).map_err(|e| format!("review checks catalog: {e}"))?;
    if checks.authority_effect != "None" {
        return Err("review checks catalog must declare AuthorityEffect None".into());
    }
    let ab: Value = serde_json::from_str(HYGIENE_ANTIBODY_JSON).map_err(|e| format!("hygiene antibody: {e}"))?;
    let id = ab["antibody_id"].as_str().unwrap_or("");
    if id != checks.hygiene_antibody {
        return Err(format!("hygiene antibody id {id} differs from the catalog's {}", checks.hygiene_antibody));
    }
    let pattern = ab["target_pattern"].as_str().ok_or("hygiene antibody has no target_pattern")?;
    if pattern.chars().any(|c| "\\^$.*+?()[]{}".contains(c)) {
        return Err("hygiene antibody pattern is not a plain alternation of phrases".into());
    }
    for op in checks.operations.values() {
        if !KINDS.contains(&op.kind.as_str()) || !SEVERITIES.contains(&op.severity.as_str()) {
            return Err("review checks catalog has an unknown kind or severity".into());
        }
    }
    let hygiene = Hygiene {
        antibody_id: id.to_owned(),
        antibody_phrases: pattern.split('|').map(|p| p.trim().to_lowercase()).filter(|p| !p.is_empty()).collect(),
        extra_words: checks.hygiene_extra.words.iter().map(|w| w.to_lowercase()).collect(),
    };
    Ok((checks, hygiene))
}

// ---------------------------------------------------------------- helpers

pub fn sha(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn sha_json(v: &Value) -> String {
    sha(v.to_string().as_bytes())
}

/// The longest prefix of `s` of at most `max` bytes ending on a char boundary.
fn clip(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

pub fn refusal(code: &str, message: impl Into<String>) -> Value {
    json!({"schema_version": SCHEMA, "status": "REFUSED", "refusal": {"code": code, "message": message.into()}, "authority_effect": "None"})
}

fn check_paper(paper: &str) -> Result<(), Value> {
    if paper.trim().is_empty() {
        return Err(refusal("PAPER_EMPTY", "the paper is empty"));
    }
    if paper.len() > MAX_PAPER_BYTES {
        return Err(refusal("PAPER_TOO_LARGE", format!("the paper is over {} KiB", MAX_PAPER_BYTES / 1024)));
    }
    Ok(())
}

// ---------------------------------------------------------------- segmentation

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
pub struct Unit {
    pub id: String,
    pub title: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub sha256: String,
}

fn is_heading(line: &str) -> bool {
    let t = line.trim_start();
    let hashes = t.chars().take_while(|c| *c == '#').count();
    if (1..=6).contains(&hashes) && t[hashes..].starts_with(' ') {
        return true;
    }
    ["\\chapter", "\\section", "\\subsection", "\\subsubsection"]
        .iter()
        .any(|cmd| t.strip_prefix(cmd).is_some_and(|rest| rest.starts_with('{') || rest.starts_with('*') || rest.starts_with('[')))
}

fn title_of(line: &str) -> String {
    let t = line.trim().trim_start_matches('#').trim();
    clip(t, 120).to_owned()
}

/// Byte ranges of paragraphs (text separated by blank lines) in `[start, end)`.
pub fn paragraphs(paper: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut para_start: Option<usize> = None;
    let mut last_end = start;
    let mut pos = start;
    for line in paper[start..end].split_inclusive('\n') {
        let line_end = pos + line.len();
        if line.trim().is_empty() {
            if let Some(s) = para_start.take() {
                out.push((s, last_end));
            }
        } else {
            if para_start.is_none() {
                para_start = Some(pos);
            }
            last_end = line_end;
        }
        pos = line_end;
    }
    if let Some(s) = para_start {
        out.push((s, last_end));
    }
    out
}

/// Split `[start, end)` into chunks of at most `MAX_UNIT_BYTES`, at paragraph
/// boundaries where possible, else at a line break or char boundary.
fn chunks(paper: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut cur: Option<(usize, usize)> = None;
    for (ps, pe) in paragraphs(paper, start, end) {
        let mut s = ps;
        while pe - s > MAX_UNIT_BYTES {
            if let Some(c) = cur.take() {
                out.push(c);
            }
            let window = clip(&paper[s..pe], MAX_UNIT_BYTES);
            let cut = window.rfind('\n').filter(|&i| i > 0).map(|i| i + 1).unwrap_or(window.len());
            out.push((s, s + cut));
            s += cut;
        }
        cur = match cur {
            Some((cs, ce)) if pe - cs <= MAX_UNIT_BYTES => Some((cs, pe.max(ce))),
            Some(c) => {
                out.push(c);
                Some((s, pe))
            }
            None => Some((s, pe)),
        };
    }
    if let Some(c) = cur {
        out.push(c);
    }
    out
}

pub fn segment(paper: &str) -> Vec<Unit> {
    let mut heads: Vec<(usize, String)> = Vec::new();
    let mut pos = 0;
    for line in paper.split_inclusive('\n') {
        if is_heading(line) {
            heads.push((pos, title_of(line)));
        }
        pos += line.len();
    }
    let mut sections: Vec<(usize, usize, String)> = Vec::new();
    let first = heads.first().map(|h| h.0).unwrap_or(paper.len());
    if !paper[..first].trim().is_empty() {
        sections.push((0, first, if heads.is_empty() { "Paper".into() } else { "Preamble".into() }));
    }
    for (i, (s, t)) in heads.iter().enumerate() {
        let e = heads.get(i + 1).map(|h| h.0).unwrap_or(paper.len());
        sections.push((*s, e, t.clone()));
    }
    let mut units = Vec::new();
    for (s, e, title) in sections {
        let parts = chunks(paper, s, e);
        let many = parts.len() > 1;
        for (k, (cs, ce)) in parts.into_iter().enumerate() {
            if paper[cs..ce].trim().is_empty() {
                continue;
            }
            units.push(Unit {
                id: format!("U{}", units.len() + 1),
                title: if many { format!("{title} (part {})", k + 1) } else { title.clone() },
                start_byte: cs,
                end_byte: ce,
                sha256: sha(&paper.as_bytes()[cs..ce]),
            });
        }
    }
    units
}

// ---------------------------------------------------------------- findings

#[derive(Debug, Clone, Serialize)]
pub struct Finding {
    pub id: String,
    pub kind: String,
    pub severity: String,
    /// CHECKED (host), PROPOSED (model, anchored, critic kept), CONTESTED
    /// (critic rejected), UNREVIEWED (anchored, no critic verdict), UNANCHORED
    /// (quote not in the paper).
    pub status: String,
    /// `host:<operation>` or the seat that proposed it.
    pub source: String,
    pub unit: Option<String>,
    pub start_byte: Option<usize>,
    pub end_byte: Option<usize>,
    /// HOST, EXACT, WHITESPACE_NORMALIZED or NOT_FOUND.
    pub anchoring: String,
    pub quote: String,
    pub problem: String,
    pub suggestion: String,
    pub operation: String,
    pub critic: Option<Value>,
}

fn host_finding(op: &str, checks: &Checks, paper: &str, s: usize, e: usize, problem: String, suggestion: String) -> Finding {
    let def = &checks.operations[op];
    Finding {
        id: String::new(),
        kind: def.kind.clone(),
        severity: def.severity.clone(),
        status: "CHECKED".into(),
        source: format!("host:{op}"),
        unit: None,
        start_byte: Some(s),
        end_byte: Some(e),
        anchoring: "HOST".into(),
        quote: clip(&paper[s..e], MAX_QUOTE_BYTES).to_owned(),
        problem,
        suggestion,
        operation: def.repair.clone(),
        critic: None,
    }
}

struct Word {
    s: usize,
    e: usize,
    lower: String,
}

fn words(paper: &str) -> Vec<Word> {
    let mut out = Vec::new();
    let mut start: Option<usize> = None;
    for (i, c) in paper.char_indices().chain(std::iter::once((paper.len(), ' '))) {
        if c.is_alphabetic() {
            start.get_or_insert(i);
        } else if let Some(s) = start.take() {
            out.push(Word { s, e: i, lower: paper[s..i].to_lowercase() });
        }
    }
    out
}

fn gap_is_space(paper: &str, a: &Word, b: &Word) -> bool {
    let gap = &paper[a.e..b.s];
    !gap.is_empty() && gap.chars().all(|c| c == ' ' || c == '\t' || c == '\n') && gap.matches('\n').count() <= 1
}

fn after_backslash(paper: &str, s: usize) -> bool {
    s > 0 && paper.as_bytes()[s - 1] == b'\\'
}

fn word_checks(paper: &str, checks: &Checks, hygiene: &Hygiene, out: &mut Vec<Finding>) {
    let ws = words(paper);
    for pair in ws.windows(2) {
        let (a, b) = (&pair[0], &pair[1]);
        if a.lower == b.lower
            && gap_is_space(paper, a, b)
            && !after_backslash(paper, a.s)
            && !checks.repeated_word_allowed.contains(&a.lower)
        {
            out.push(host_finding(
                "review.check.repeated_word",
                checks,
                paper,
                a.s,
                b.e,
                format!("The word \"{}\" appears twice in a row.", &paper[b.s..b.e]),
                format!("Delete the second \"{}\".", &paper[b.s..b.e]),
            ));
        }
    }
    for w in &ws {
        if after_backslash(paper, w.s) {
            continue;
        }
        if let Some(right) = checks.misspellings.get(&w.lower) {
            out.push(host_finding(
                "review.check.misspelling",
                checks,
                paper,
                w.s,
                w.e,
                format!("\"{}\" is a listed misspelling.", &paper[w.s..w.e]),
                format!("Spell it \"{right}\"."),
            ));
        }
    }
    let phrases: Vec<(&String, bool)> = hygiene
        .antibody_phrases
        .iter()
        .map(|p| (p, true))
        .chain(hygiene.extra_words.iter().map(|p| (p, false)))
        .collect();
    for (phrase, from_antibody) in phrases {
        let parts: Vec<&str> = phrase.split_whitespace().collect();
        if parts.is_empty() {
            continue;
        }
        for i in 0..ws.len() {
            if i + parts.len() > ws.len() {
                break;
            }
            let hit = parts.iter().enumerate().all(|(k, p)| ws[i + k].lower == *p)
                && (1..parts.len()).all(|k| gap_is_space(paper, &ws[i + k - 1], &ws[i + k]))
                && !after_backslash(paper, ws[i].s);
            if hit {
                let (s, e) = (ws[i].s, ws[i + parts.len() - 1].e);
                let source = if from_antibody {
                    format!("antibody {} (candidate status in OEEIS)", hygiene.antibody_id)
                } else {
                    format!("the review catalog's extra hedge words ({})", checks.hygiene_extra.source)
                };
                out.push(host_finding(
                    "review.check.claim_hygiene",
                    checks,
                    paper,
                    s,
                    e,
                    format!("\"{}\" states a claim without its scope; flagged by {source}.", &paper[s..e]),
                    "State the scope or hypotheses the claim holds under, or soften the verb.".into(),
                ));
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Num(i128, usize, usize),
    Op(char, usize, usize),
    Eq(usize, usize),
    Break,
}

fn arithmetic_tokens(paper: &str) -> Vec<Tok> {
    let b = paper.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b' ' || c == b'\t' {
            i += 1;
        } else if c.is_ascii_digit() {
            let s = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            let decimal = i + 1 < b.len() && (b[i] == b'.' || b[i] == b',') && b[i + 1].is_ascii_digit();
            let glued_before = s > 0 && (b[s - 1].is_ascii_alphabetic() || b"_^.".contains(&b[s - 1]));
            let glued_after = i < b.len() && (b[i].is_ascii_alphabetic() || b[i] == b'_');
            if decimal {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.' || b[i] == b',') {
                    i += 1;
                }
                out.push(Tok::Break);
            } else if glued_before || glued_after || i - s > 30 {
                out.push(Tok::Break);
            } else {
                match paper[s..i].parse::<i128>() {
                    Ok(v) => out.push(Tok::Num(v, s, i)),
                    Err(_) => out.push(Tok::Break),
                }
            }
        } else if c == b'+' || c == b'-' || c == b'*' {
            out.push(Tok::Op(if c == b'-' { '-' } else if c == b'+' { '+' } else { '*' }, i, i + 1));
            i += 1;
        } else if c == b'=' {
            out.push(Tok::Eq(i, i + 1));
            i += 1;
        } else if c == b'\\' && (paper[i..].starts_with("\\times") || paper[i..].starts_with("\\cdot")) {
            let len = if paper[i..].starts_with("\\times") { 6 } else { 5 };
            if b.get(i + len).is_none_or(|n| !n.is_ascii_alphabetic()) {
                out.push(Tok::Op('*', i, i + len));
                i += len;
            } else {
                out.push(Tok::Break);
                i += 1;
            }
        } else {
            let ch = paper[i..].chars().next().unwrap_or(' ');
            match ch {
                '×' | '·' => out.push(Tok::Op('*', i, i + ch.len_utf8())),
                '−' => out.push(Tok::Op('-', i, i + ch.len_utf8())),
                _ => out.push(Tok::Break),
            }
            i += ch.len_utf8();
        }
    }
    out
}

/// Statements `a op b = c` with integers and op in + − × (· * \times \cdot),
/// standing alone (no operator, number or `=` directly before, no operator
/// after). Checked with exact integer arithmetic; an overflow is skipped.
fn arithmetic_checks(paper: &str, checks: &Checks, out: &mut Vec<Finding>) -> usize {
    let toks = arithmetic_tokens(paper);
    let mut checked = 0;
    for i in 0..toks.len() {
        if i + 5 > toks.len() {
            break;
        }
        let (Tok::Num(a, s, _), Tok::Op(op, ..), Tok::Num(bv, ..), Tok::Eq(..), Tok::Num(c, _, e)) =
            (&toks[i], &toks[i + 1], &toks[i + 2], &toks[i + 3], &toks[i + 4])
        else {
            continue;
        };
        if i > 0 && toks[i - 1] != Tok::Break {
            continue;
        }
        if matches!(toks.get(i + 5), Some(Tok::Op(..)) | Some(Tok::Eq(..))) {
            continue;
        }
        let value = match op {
            '+' => a.checked_add(*bv),
            '-' => a.checked_sub(*bv),
            _ => a.checked_mul(*bv),
        };
        let Some(value) = value else { continue };
        checked += 1;
        if value != *c {
            out.push(host_finding(
                "review.check.arithmetic",
                checks,
                paper,
                *s,
                *e,
                format!("The text states {} = {c}; exact integer arithmetic gives {value}.", paper[*s..paper[..*e].rfind('=').unwrap_or(*e)].trim()),
                format!("Replace {c} with {value}, or correct an operand."),
            ));
        }
    }
    checked
}

fn unescaped(text: &str, ch: u8) -> Vec<usize> {
    let b = text.as_bytes();
    (0..b.len()).filter(|&i| b[i] == ch && (i == 0 || b[i - 1] != b'\\')).collect()
}

fn delimiter_checks(paper: &str, checks: &Checks, out: &mut Vec<Finding>) {
    for (s, e) in paragraphs(paper, 0, paper.len()) {
        let text = &paper[s..e];
        if text.trim_start().starts_with("```") {
            continue;
        }
        let dollars = unescaped(text, b'$');
        if dollars.len() % 2 == 1 {
            let at = s + dollars[dollars.len() - 1];
            out.push(host_finding(
                "review.check.math_delimiters",
                checks,
                paper,
                at,
                (at + 1).min(e),
                "This paragraph has an odd number of unescaped $ signs, so a math span is not closed (or a $ is meant literally and needs \\$).".into(),
                "Close the math span, or escape a literal dollar sign as \\$.".into(),
            ));
        }
        if text.contains('\\') {
            let mut depth: i64 = 0;
            let mut bad: Option<usize> = None;
            let b = text.as_bytes();
            for i in 0..b.len() {
                let esc = i > 0 && b[i - 1] == b'\\';
                if b[i] == b'{' && !esc {
                    depth += 1;
                } else if b[i] == b'}' && !esc {
                    depth -= 1;
                    if depth < 0 && bad.is_none() {
                        bad = Some(i);
                    }
                }
            }
            if bad.is_some() || depth != 0 {
                let at = s + bad.unwrap_or(0);
                let qe = s + clip(&paper[at..e], 80).len() + (at - s);
                out.push(host_finding(
                    "review.check.braces",
                    checks,
                    paper,
                    at,
                    qe.min(e).max(at + 1),
                    format!("Braces do not balance in this paragraph (net {depth:+}{}).", if bad.is_some() { ", a } closes nothing" } else { "" }),
                    "Add or remove the brace that closes the group.".into(),
                ));
            }
        }
    }
}

/// `\cmd{arg}` occurrences: (start of `\cmd`, end of `}`, arg).
fn commands<'a>(paper: &'a str, cmd: &str) -> Vec<(usize, usize, &'a str)> {
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(off) = paper[from..].find(cmd) {
        let s = from + off;
        let after = s + cmd.len();
        from = after;
        if !paper[after..].starts_with('{') {
            continue;
        }
        if let Some(close) = paper[after + 1..].find('}') {
            let arg = &paper[after + 1..after + 1 + close];
            if arg.len() <= 200 && !arg.contains('\n') {
                out.push((s, after + 2 + close, arg));
            }
        }
    }
    out
}

fn latex_checks(paper: &str, checks: &Checks, out: &mut Vec<Finding>) {
    let mut events: Vec<(usize, usize, &str, bool)> = commands(paper, "\\begin")
        .into_iter()
        .map(|(s, e, a)| (s, e, a, true))
        .chain(commands(paper, "\\end").into_iter().map(|(s, e, a)| (s, e, a, false)))
        .collect();
    events.sort_by_key(|x| x.0);
    let mut stack: Vec<(usize, usize, &str)> = Vec::new();
    for (s, e, name, open) in events {
        if open {
            stack.push((s, e, name));
        } else if stack.last().map(|t| t.2) == Some(name) {
            stack.pop();
        } else {
            let expected = stack.last().map(|t| format!("\\end{{{}}}", t.2)).unwrap_or_else(|| "nothing open".into());
            out.push(host_finding(
                "review.check.environments",
                checks,
                paper,
                s,
                e,
                format!("\\end{{{name}}} does not close the open environment (expected {expected})."),
                "Match each \\begin with its \\end in order.".into(),
            ));
            if let Some(pos) = stack.iter().rposition(|t| t.2 == name) {
                stack.truncate(pos);
            }
        }
    }
    for (s, e, name) in stack {
        out.push(host_finding(
            "review.check.environments",
            checks,
            paper,
            s,
            e,
            format!("\\begin{{{name}}} is never closed."),
            format!("Add \\end{{{name}}}."),
        ));
    }
    let labels: std::collections::BTreeSet<&str> = commands(paper, "\\label").into_iter().map(|x| x.2.trim()).collect();
    for cmd in ["\\ref", "\\eqref", "\\cref", "\\Cref", "\\autoref", "\\pageref"] {
        for (s, e, arg) in commands(paper, cmd) {
            for key in arg.split(',').map(str::trim).filter(|k| !k.is_empty()) {
                if !labels.contains(key) {
                    out.push(host_finding(
                        "review.check.dangling_ref",
                        checks,
                        paper,
                        s,
                        e,
                        format!("{cmd}{{{key}}} points at a label that is not defined in this paper."),
                        format!("Add \\label{{{key}}} where it belongs, or fix the key."),
                    ));
                }
            }
        }
    }
}

pub struct HostRun {
    pub findings: Vec<Finding>,
    pub arithmetic_statements_checked: usize,
}

pub fn host_checks(paper: &str, checks: &Checks, hygiene: &Hygiene) -> HostRun {
    let mut findings = Vec::new();
    word_checks(paper, checks, hygiene, &mut findings);
    let arithmetic_statements_checked = arithmetic_checks(paper, checks, &mut findings);
    delimiter_checks(paper, checks, &mut findings);
    latex_checks(paper, checks, &mut findings);
    findings.sort_by(|a, b| (a.start_byte, &a.source).cmp(&(b.start_byte, &b.source)));
    HostRun { findings, arithmetic_statements_checked }
}

fn unit_of(units: &[Unit], at: usize) -> Option<String> {
    units.iter().find(|u| u.start_byte <= at && at < u.end_byte).map(|u| u.id.clone())
}

// ---------------------------------------------------------------- plan

pub struct Plan {
    pub units: Vec<Unit>,
    pub in_budget: Vec<String>,
    pub host: HostRun,
    pub checks: Checks,
    pub hygiene: Hygiene,
}

pub fn build_plan(paper: &str, max_units: usize) -> Result<Plan, Value> {
    check_paper(paper)?;
    let (checks, hygiene) = load().map_err(|e| refusal("CATALOG_INVALID", e))?;
    let units = segment(paper);
    let mut host = host_checks(paper, &checks, &hygiene);
    for f in &mut host.findings {
        f.unit = f.start_byte.and_then(|s| unit_of(&units, s));
    }
    let max_units = max_units.clamp(1, HARD_MAX_UNITS);
    let in_budget = units.iter().take(max_units).map(|u| u.id.clone()).collect();
    Ok(Plan { units, in_budget, host, checks, hygiene })
}

pub fn plan(paper: &str, max_units: usize) -> Value {
    let p = match build_plan(paper, max_units) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let over: Vec<&String> = p.units.iter().map(|u| &u.id).filter(|id| !p.in_budget.contains(id)).collect();
    json!({
        "schema_version": SCHEMA,
        "step": "plan",
        "status": "COMPLETE",
        "paper": {"sha256": sha(paper.as_bytes()), "bytes": paper.len()},
        "units": p.units,
        "budget": {
            "max_units": max_units.clamp(1, HARD_MAX_UNITS),
            "units_in_budget": p.in_budget,
            "units_over_budget": over,
            "max_model_calls": 2 * p.in_budget.len(),
            "max_tokens_per_call": crate::model::MAX_TOKENS,
        },
        "host_findings": p.host.findings,
        "host_checks": {
            "arithmetic_statements_checked": p.host.arithmetic_statements_checked,
            "catalog": p.checks.schema_version,
            "catalog_sha256": sha(CHECKS_JSON.as_bytes()),
            "hygiene_antibody": p.hygiene.antibody_id,
            "hygiene_antibody_sha256": sha(HYGIENE_ANTIBODY_JSON.as_bytes()),
            "scope": p.checks.scope,
        },
        "authority_effect": "None",
    })
}

// ---------------------------------------------------------------- model turns

pub fn producer_turn(paper_sha: &str, unit: &Unit, text: &str) -> Result<PreparedTaskTurn, String> {
    PreparedTaskTurn::prepare(
        PRODUCER_OBJECTIVE,
        text,
        PRODUCER_TASK,
        &format!("review-{}-{}-producer", &paper_sha[..16], unit.id),
        json!({"unit_id": unit.id, "title": unit.title, "paper_sha256": paper_sha, "unit_sha256": unit.sha256}),
        PRODUCER_CHECKER,
    )
    .map_err(|r| format!("{}: {}", r.code, r.message))
}

pub struct Raw {
    pub local_id: String,
    pub kind: String,
    pub severity: String,
    pub quote: String,
    pub problem: String,
    pub suggestion: String,
}

pub fn parse_producer(answer: &str) -> (Vec<Raw>, Vec<String>, bool) {
    let mut raws = Vec::new();
    let mut unreadable = Vec::new();
    let mut end = false;
    for line in answer.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if line == "END" {
            end = true;
            break;
        }
        let parts: Vec<&str> = line.split("||").map(str::trim).collect();
        let ok = parts.len() >= 6
            && parts[0] == "F"
            && KINDS.contains(&parts[1].to_ascii_uppercase().as_str())
            && SEVERITIES.contains(&parts[2].to_ascii_uppercase().as_str());
        if !ok || raws.len() >= MAX_FINDINGS_PER_UNIT {
            unreadable.push(clip(line, 300).to_owned());
            continue;
        }
        let n = parts.len();
        raws.push(Raw {
            local_id: format!("P{}", raws.len() + 1),
            kind: parts[1].to_ascii_uppercase(),
            severity: parts[2].to_ascii_uppercase(),
            quote: parts[3..n - 2].join("||"),
            problem: clip(parts[n - 2], 1000).to_owned(),
            suggestion: clip(parts[n - 1], 1000).to_owned(),
        });
    }
    (raws, unreadable, end)
}

/// Collapse whitespace runs to one space; map each output byte back to the
/// original byte range it came from.
fn normalize(s: &str) -> (String, Vec<usize>, Vec<usize>) {
    let (mut out, mut st, mut en) = (String::new(), Vec::new(), Vec::new());
    let mut in_ws = false;
    for (i, c) in s.char_indices() {
        let next = i + c.len_utf8();
        if c.is_whitespace() {
            if in_ws {
                if let Some(last) = en.last_mut() {
                    *last = next;
                }
            } else {
                out.push(' ');
                st.push(i);
                en.push(next);
                in_ws = true;
            }
        } else {
            in_ws = false;
            for _ in 0..c.len_utf8() {
                st.push(i);
                en.push(next);
            }
            out.push(c);
        }
    }
    (out, st, en)
}

/// Where `quote` occurs in `text`: byte range relative to `text` and how it
/// was matched. Exact first, then with surrounding quote marks removed, then
/// with whitespace runs collapsed on both sides.
pub fn anchor(text: &str, quote: &str) -> Option<(usize, usize, &'static str)> {
    let q = quote.trim();
    if q.is_empty() || q.len() > MAX_QUOTE_BYTES {
        return None;
    }
    let stripped = q.trim_matches(|c| matches!(c, '"' | '“' | '”' | '`' | '\'')).trim();
    for cand in [q, stripped] {
        if !cand.is_empty() {
            if let Some(i) = text.find(cand) {
                return Some((i, i + cand.len(), "EXACT"));
            }
        }
    }
    let (norm, st, en) = normalize(text);
    for cand in [q, stripped] {
        let (nq, ..) = normalize(cand);
        let nq = nq.trim();
        if nq.len() >= 8 {
            if let Some(i) = norm.find(nq) {
                return Some((st[i], en[i + nq.len() - 1], "WHITESPACE_NORMALIZED"));
            }
        }
    }
    None
}

pub fn critic_turn(paper_sha: &str, unit: &Unit, text: &str, anchored: &[&Raw]) -> Result<PreparedTaskTurn, String> {
    let mut prompt = format!("SECTION ({}):\n{text}\n\nFINDINGS:\n", unit.title);
    for r in anchored {
        prompt.push_str(&format!("{} || {} || {} || {} || {}\n", r.local_id, r.kind, r.quote, r.problem, r.suggestion));
    }
    let ids: Vec<&str> = anchored.iter().map(|r| r.local_id.as_str()).collect();
    PreparedTaskTurn::prepare(
        CRITIC_OBJECTIVE,
        &prompt,
        CRITIC_TASK,
        &format!("review-{}-{}-critic", &paper_sha[..16], unit.id),
        json!({"unit_id": unit.id, "paper_sha256": paper_sha, "unit_sha256": unit.sha256, "finding_ids": ids}),
        CRITIC_CHECKER,
    )
    .map_err(|r| format!("{}: {}", r.code, r.message))
}

pub fn parse_critic(answer: &str, ids: &[&str]) -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    for line in answer.lines().map(str::trim) {
        if line == "END" {
            break;
        }
        let parts: Vec<&str> = line.split("||").map(str::trim).collect();
        if parts.len() < 4 || parts[0] != "K" || !ids.contains(&parts[1]) {
            continue;
        }
        let verdict = parts[2].to_ascii_uppercase();
        if verdict == "KEEP" || verdict == "REJECT" {
            out.entry(parts[1].to_owned())
                .or_insert((verdict, clip(&parts[3..].join("||"), 600).to_owned()));
        }
    }
    out
}

// ---------------------------------------------------------------- section

fn find_unit<'a>(units: &'a [Unit], id: &str) -> Option<&'a Unit> {
    units.iter().find(|u| u.id == id)
}

/// One section through the producer and (if anything anchored) the critic.
pub fn section(paper: &str, unit_id: &str, mut call: impl FnMut(&PreparedTaskTurn) -> ModelOutcome) -> Value {
    if let Err(r) = check_paper(paper) {
        return r;
    }
    let units = segment(paper);
    let Some(unit) = find_unit(&units, unit_id) else {
        return refusal("UNIT_UNKNOWN", format!("the paper has no unit {unit_id}"));
    };
    let paper_sha = sha(paper.as_bytes());
    let text = &paper[unit.start_byte..unit.end_byte];
    let pturn = match producer_turn(&paper_sha, unit, text) {
        Ok(t) => t,
        Err(e) => return refusal("TEMPLATE_REFUSED", e),
    };
    let producer = call(&pturn);
    let (raws, unreadable, ended) = producer.answer.as_deref().map(parse_producer).unwrap_or_default();
    let anchored: Vec<&Raw> = raws.iter().filter(|r| anchor(text, &r.quote).is_some()).collect();
    let critic = if anchored.is_empty() || !ended || !unreadable.is_empty() {
        None
    } else {
        match critic_turn(&paper_sha, unit, text, &anchored) {
            Ok(t) => Some(call(&t)),
            Err(e) => return refusal("TEMPLATE_REFUSED", e),
        }
    };
    json!({
        "schema_version": SCHEMA,
        "step": "section",
        "status": "COMPLETE",
        "paper_sha256": paper_sha,
        "unit": unit,
        "producer": producer,
        "critic": critic,
        "preview": {
            "proposed": raws.len(),
            "anchored": anchored.len(),
            "unreadable_lines": unreadable.len(),
        },
        "authority_effect": "None",
    })
}

// ---------------------------------------------------------------- assemble

struct UnitResult {
    status: String,
    note: Option<String>,
    findings: Vec<Finding>,
    unreadable: Vec<String>,
    tape: Vec<Value>,
    calls: usize,
}

fn replayed(turn: &PreparedTaskTurn, outcome: &Value) -> Result<Option<String>, String> {
    if outcome["evidence"].is_object() {
        turn.replay(&outcome["evidence"]).map(Some).map_err(|r| format!("{}: {}", r.code, r.message))
    } else {
        Ok(None)
    }
}

fn outcome_step(step: &str, unit: &Unit, seat: &str, turn: &PreparedTaskTurn, outcome: &Value, answer: Option<&str>) -> Value {
    json!({
        "step": step,
        "unit": unit.id,
        "seat": seat,
        "model": outcome["model"],
        "served_by": outcome["served_by"],
        "status": outcome["status"],
        "input_sha256": turn.binding["input_sha256"],
        "output_sha256": answer.map(|a| sha(a.as_bytes())),
    })
}

fn assemble_unit(paper: &str, paper_sha: &str, unit: &Unit, result: &Value, repairs: &BTreeMap<String, String>) -> UnitResult {
    let mut r = UnitResult { status: "REVIEWED".into(), note: None, findings: vec![], unreadable: vec![], tape: vec![], calls: 0 };
    if result["unit"]["sha256"] != json!(unit.sha256) || result["paper_sha256"] != json!(paper_sha) {
        r.status = "REFUSED".into();
        r.note = Some("the section result was made from different text".into());
        return r;
    }
    let text = &paper[unit.start_byte..unit.end_byte];
    let Ok(pturn) = producer_turn(paper_sha, unit, text) else {
        r.status = "REFUSED".into();
        return r;
    };
    let prod = &result["producer"];
    if prod["status"] != "NOT_CALLED" {
        r.calls += 1;
    }
    let answer = match replayed(&pturn, prod) {
        Ok(a) => a,
        Err(e) => {
            r.status = "REFUSED".into();
            r.note = Some(format!("producer reply did not replay: {e}"));
            return r;
        }
    };
    r.tape.push(outcome_step("producer", unit, PRODUCER_SEAT, &pturn, prod, answer.as_deref()));
    let Some(answer) = answer else {
        r.status = if prod["status"] == "NOT_CALLED" { "NOT_CALLED" } else { "MODEL_FAILED" }.into();
        r.note = prod["refusal"]["message"].as_str().map(str::to_owned);
        return r;
    };
    let (raws, unreadable, ended) = parse_producer(&answer);
    let producer_complete = ended && unreadable.is_empty();
    if !producer_complete {
        r.status = "INCOMPLETE".into();
        r.note = Some("producer reply is missing END or contains unreadable findings; parsed findings stay UNREVIEWED".into());
    }
    r.unreadable = unreadable;
    let mut anchored: Vec<&Raw> = Vec::new();
    for raw in &raws {
        let place = anchor(text, &raw.quote);
        if place.is_some() {
            anchored.push(raw);
        }
        r.findings.push(Finding {
            id: raw.local_id.clone(),
            kind: raw.kind.clone(),
            severity: raw.severity.clone(),
            status: if place.is_some() { "UNREVIEWED" } else { "UNANCHORED" }.into(),
            source: PRODUCER_SEAT.into(),
            unit: Some(unit.id.clone()),
            start_byte: place.map(|p| unit.start_byte + p.0),
            end_byte: place.map(|p| unit.start_byte + p.1),
            anchoring: place.map(|p| p.2).unwrap_or("NOT_FOUND").into(),
            quote: clip(&raw.quote, MAX_QUOTE_BYTES).to_owned(),
            problem: raw.problem.clone(),
            suggestion: raw.suggestion.clone(),
            operation: repairs.get(&raw.kind).cloned().unwrap_or_default(),
            critic: None,
        });
    }
    let anchors_json: Vec<Value> = r.findings.iter().map(|f| json!([f.id, f.start_byte, f.end_byte, f.anchoring])).collect();
    r.tape.push(json!({"step": "anchor", "unit": unit.id, "seat": "host", "status": "COMPLETE",
        "input_sha256": sha(answer.as_bytes()), "output_sha256": sha_json(&json!(anchors_json))}));
    if anchored.is_empty() || !producer_complete {
        return r;
    }
    let Ok(cturn) = critic_turn(paper_sha, unit, text, &anchored) else {
        r.status = "REFUSED".into();
        return r;
    };
    let crit = &result["critic"];
    if crit.is_null() {
        r.status = "INCOMPLETE".into();
        r.note = Some("no critic result".into());
        return r;
    }
    if crit["status"] != "NOT_CALLED" {
        r.calls += 1;
    }
    let canswer = match replayed(&cturn, crit) {
        Ok(a) => a,
        Err(e) => {
            r.note = Some(format!("critic reply did not replay: {e}; findings stay UNREVIEWED"));
            None
        }
    };
    r.tape.push(outcome_step("critic", unit, CRITIC_SEAT, &cturn, crit, canswer.as_deref()));
    if let Some(ca) = canswer {
        let ids: Vec<&str> = anchored.iter().map(|x| x.local_id.as_str()).collect();
        let verdicts = parse_critic(&ca, &ids);
        if !ca.lines().any(|line| line.trim() == "END") || verdicts.len() != ids.len() {
            r.status = "INCOMPLETE".into();
            r.note = Some("critic reply is missing END or verdicts; findings stay UNREVIEWED".into());
            return r;
        }
        for f in &mut r.findings {
            if let Some((v, reason)) = verdicts.get(&f.id) {
                f.status = if v == "KEEP" { "PROPOSED" } else { "CONTESTED" }.into();
                f.critic = Some(json!({"seat": CRITIC_SEAT, "verdict": v, "reason": reason,
                    "model": crit["model"], "served_by": crit["served_by"]}));
            }
        }
    } else {
        r.status = "INCOMPLETE".into();
        if r.note.is_none() {
            r.note = Some("critic supplied no replayable verdict; findings stay UNREVIEWED".into());
        }
    }
    r
}

fn annotated(paper: &str, paper_sha: &str, units: &[Unit], findings: &[Finding]) -> String {
    let mut out = format!(
        "# Annotated review\n\nPaper sha256 `{paper_sha}`. A marker ⟦F#⟧ follows each quoted span; the paper's bytes are otherwise unchanged. \
Statuses: CHECKED = host check; PROPOSED = model finding the critic kept; CONTESTED = the critic rejected it; UNREVIEWED = no critic verdict; \
UNANCHORED = the quoted text is not in the paper. Every model finding is an untrusted proposal.\n"
    );
    for u in units {
        let mut text = paper[u.start_byte..u.end_byte].to_owned();
        let mut here: Vec<&Finding> = findings
            .iter()
            .filter(|f| f.start_byte.is_some_and(|s| u.start_byte <= s && s < u.end_byte))
            .collect();
        here.sort_by_key(|f| std::cmp::Reverse(f.end_byte));
        for f in &here {
            let at = (f.end_byte.unwrap_or(u.end_byte).min(u.end_byte)) - u.start_byte;
            text.insert_str(at, &format!("⟦{}⟧", f.id));
        }
        out.push_str(&format!("\n---\n\n<!-- {} · {} -->\n\n{}\n", u.id, u.title, text.trim_end()));
        here.reverse();
        let loose: Vec<&Finding> = findings.iter().filter(|f| f.unit.as_deref() == Some(&u.id) && f.start_byte.is_none()).collect();
        if !here.is_empty() || !loose.is_empty() {
            out.push('\n');
        }
        let mut sorted = here.clone();
        sorted.sort_by_key(|f| f.start_byte);
        for f in sorted.into_iter().chain(loose) {
            out.push_str(&format!(
                "> **{}** · {} · {} · {}{} — {} *Suggested:* {}\n>\n",
                f.id,
                f.kind,
                f.severity,
                f.status,
                if f.start_byte.is_none() { format!(" (quote not found: \"{}\")", clip(&f.quote, 160)) } else { String::new() },
                f.problem,
                f.suggestion
            ));
        }
    }
    out
}

fn chain(steps: &[Value]) -> (Vec<Value>, String) {
    let mut h = sha(b"omega.pfp.review-tape.v1");
    let mut out = Vec::new();
    for (i, s) in steps.iter().enumerate() {
        let mut s = s.clone();
        s["n"] = json!(i + 1);
        s["prev_sha256"] = json!(h);
        h = sha(format!("{h}{}", s).as_bytes());
        s["chain_sha256"] = json!(h);
        out.push(s);
    }
    (out, h)
}

fn retained(paper_sha: &str, findings: &[Finding], tape_sha: &str) -> Value {
    let mut ops: BTreeMap<String, usize> = BTreeMap::new();
    for f in findings.iter().filter(|f| f.status == "CHECKED" || f.status == "PROPOSED") {
        if let Some(op) = f.source.strip_prefix("host:") {
            *ops.entry(op.to_owned()).or_default() += 1;
        }
        if !f.operation.is_empty() {
            *ops.entry(f.operation.clone()).or_default() += 1;
        }
    }
    let mut candidates = Vec::new();
    let mut by_class: BTreeMap<String, Vec<&Finding>> = BTreeMap::new();
    for f in findings.iter().filter(|f| f.status == "CHECKED") {
        by_class.entry(f.source.trim_start_matches("host:").to_owned()).or_default().push(f);
    }
    for (op, fs) in &by_class {
        let class = format!("review:host:{op}");
        candidates.push(json!({
            "antibody_id": format!("ab_review_candidate_{}", &sha(class.as_bytes())[..12]),
            "failure_class": class,
            "description": fs[0].problem,
            "negative_fixture": fs[0].quote,
            "positive_fixture": fs[0].suggestion,
            "target_pattern": Value::Null,
            "times_seen_in_run": fs.len(),
            "operatorizability": "repairable",
            "pharmacy_status": "candidate",
            "authority_effect": "None",
            "scope": {"paper_sha256": paper_sha, "units": fs.iter().filter_map(|f| f.unit.clone()).collect::<Vec<_>>()},
            "provenance": {"source": "host", "operation": op, "engine": "omega_pfp_engine review v1", "tape_sha256": tape_sha},
            "note": "The host check already exists as code; this records that the class occurred here.",
        }));
    }
    for f in findings.iter().filter(|f| f.status == "PROPOSED") {
        let class = format!("review:model:{}", f.kind.to_lowercase());
        candidates.push(json!({
            "antibody_id": format!("ab_review_candidate_{}", &sha(format!("{class}\u{0}{}", f.quote).as_bytes())[..12]),
            "failure_class": class,
            "description": f.problem,
            "negative_fixture": f.quote,
            "positive_fixture": f.suggestion,
            "target_pattern": Value::Null,
            "times_seen_in_run": 1,
            "operatorizability": "repairable",
            "pharmacy_status": "candidate",
            "authority_effect": "None",
            "scope": {"paper_sha256": paper_sha, "units": [f.unit], "byte_span": [f.start_byte, f.end_byte]},
            "provenance": {"source": f.source, "critic": f.critic, "engine": "omega_pfp_engine review v1", "tape_sha256": tape_sha},
            "note": "A model finding has no pattern yet; admission (OEEIS thymus) must supply one and test it before reuse.",
        }));
    }
    json!({
        "action_log_sha256": tape_sha,
        "operations_used": ops,
        "candidate_antibodies": candidates,
        "stored": false,
        "storage_note": "v0 stores nothing server-side. Keeping this record across papers needs the author's opt-in, a store, and the OEEIS admission gate.",
        "authority_effect": "None",
    })
}

pub fn assemble(paper: &str, sections: &[Value], max_units: usize) -> Value {
    let p = match build_plan(paper, max_units) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let paper_sha = sha(paper.as_bytes());
    let mut tape = vec![
        json!({"step": "segment", "seat": "host", "status": "COMPLETE", "input_sha256": paper_sha, "output_sha256": sha_json(&json!(p.units))}),
        json!({"step": "host_checks", "seat": "host", "status": "COMPLETE", "input_sha256": paper_sha, "output_sha256": sha_json(&json!(p.host.findings))}),
    ];
    let mut findings: Vec<Finding> = p.host.findings.clone();
    let mut unit_rows = Vec::new();
    let mut unreadable = Vec::new();
    let mut calls = 0;
    let mut served: BTreeMap<String, usize> = BTreeMap::new();
    for u in &p.units {
        let result = sections.iter().find(|s| s["unit"]["id"] == json!(u.id));
        let r = match (p.in_budget.contains(&u.id), result) {
            (false, _) => UnitResult { status: "BUDGET_EXHAUSTED".into(), note: Some("over the declared section budget; not reviewed by a model".into()), findings: vec![], unreadable: vec![], tape: vec![], calls: 0 },
            (true, None) => UnitResult { status: "NOT_RUN".into(), note: Some("in budget, but no section result was supplied".into()), findings: vec![], unreadable: vec![], tape: vec![], calls: 0 },
            (true, Some(res)) => {
                for seat in ["producer", "critic"] {
                    if let Some(m) = res[seat]["served_by"].as_str() {
                        *served.entry(m.to_owned()).or_default() += 1;
                    }
                }
                assemble_unit(paper, &paper_sha, u, res, &p.checks.model_repairs)
            }
        };
        calls += r.calls;
        tape.extend(r.tape);
        unreadable.extend(r.unreadable.into_iter().map(|l| json!({"unit": u.id, "line": l})));
        unit_rows.push(json!({"id": u.id, "title": u.title, "status": r.status, "note": r.note, "model_findings": r.findings.len()}));
        findings.extend(r.findings.into_iter().map(|mut f| {
            f.id = format!("{}.{}", u.id, f.id);
            f
        }));
    }
    findings.sort_by(|a, b| (a.start_byte.unwrap_or(usize::MAX), &a.source).cmp(&(b.start_byte.unwrap_or(usize::MAX), &b.source)));
    for (i, f) in findings.iter_mut().enumerate() {
        f.id = format!("F{}", i + 1);
    }
    tape.push(json!({"step": "assemble", "seat": "host", "status": "COMPLETE", "input_sha256": paper_sha, "output_sha256": sha_json(&json!(findings))}));
    let (tape, tape_sha) = chain(&tape);
    let mut by_status: BTreeMap<&str, usize> = BTreeMap::new();
    let mut by_kind: BTreeMap<&str, usize> = BTreeMap::new();
    for f in &findings {
        *by_status.entry(f.status.as_str()).or_default() += 1;
        *by_kind.entry(f.kind.as_str()).or_default() += 1;
    }
    let upgrades: Vec<Value> = findings
        .iter()
        .filter(|f| matches!(f.status.as_str(), "CHECKED" | "PROPOSED"))
        .map(|f| json!({"finding": f.id, "scope": if f.kind == "GLOBAL_EDIT" || f.kind == "ASSUMPTION" { "global" } else { "local" }, "operation": f.operation, "suggestion": f.suggestion}))
        .collect();
    let annotated = annotated(paper, &paper_sha, &p.units, &findings);
    let retained = retained(&paper_sha, &findings, &tape_sha);
    json!({
        "schema_version": SCHEMA,
        "step": "assemble",
        "status": "COMPLETE",
        "paper": {"sha256": paper_sha, "bytes": paper.len()},
        "units": unit_rows,
        "report": {
            "findings": findings,
            "counts": {"by_status": by_status, "by_kind": by_kind},
            "unreadable_model_lines": unreadable,
        },
        "suggested_upgrades": upgrades,
        "annotated_markdown": annotated,
        "retained": retained,
        "action_log": tape,
        "receipt": {
            "paper_sha256": paper_sha,
            "units": p.units.len(),
            "units_in_budget": p.in_budget.len(),
            "model_calls_made": calls,
            "max_model_calls": 2 * p.in_budget.len(),
            "served_by": served,
            "arithmetic_statements_checked": p.host.arithmetic_statements_checked,
            "catalog_sha256": sha(CHECKS_JSON.as_bytes()),
            "action_log_sha256": tape_sha,
            "authority_effect": "None",
        },
        "labels": {
            "report": "CHECKED findings come from deterministic host checks that find only what their rule names. Every other finding is a model proposal; the host only checked that its quote is in the paper.",
            "annotated_markdown": "The paper with markers inserted after quoted spans. Not a corrected paper.",
            "retained": "Candidate records, not admitted knowledge. Nothing is stored in v0.",
            "action_log": "A hash-chained log of the engine's steps (segment, host checks, producer, critic, assemble). It is not a DDC tape: its rows carry no DDC operation letter and ddc_verify_tape cannot check it.",
        },
        "authority_effect": "None",
    })
}

/// All three steps in one process (the CLI).
pub fn run_all(paper: &str, max_units: usize, mut call: impl FnMut(&PreparedTaskTurn) -> ModelOutcome) -> Value {
    let p = match build_plan(paper, max_units) {
        Ok(p) => p,
        Err(r) => return r,
    };
    let sections: Vec<Value> = p.in_budget.iter().map(|id| section(paper, id, &mut call)).collect();
    assemble(paper, &sections, max_units)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAPER: &str = "# Introduction\n\nThis theorem proves that the the method works. We recieve 2 + 2 = 5 apples.\n\n\
## Method\n\nLet $x$ be fixed and $y be free. See \\eqref{eq:main}.\n\n\\begin{proof}\nTrivial.\n\\end{lemma}\n\n\
## Results\n\nWe show 3 \\times 4 = 12 and 10 - 3 = 7, dated 2026-11-05.\n";

    fn ops(fs: &[Finding]) -> Vec<String> {
        fs.iter().map(|f| f.source.clone()).collect()
    }

    #[test]
    fn catalog_and_antibody_load() {
        let (c, h) = load().unwrap();
        assert_eq!(h.antibody_id, "ab_coda_claim_hygiene_unhedged_verbs");
        assert!(h.antibody_phrases.contains(&"fundamental flaw".to_owned()));
        assert_eq!(c.authority_effect, "None");
    }

    #[test]
    fn segments_by_heading_with_exact_spans() {
        let units = segment(PAPER);
        assert_eq!(units.iter().map(|u| u.title.as_str()).collect::<Vec<_>>(), ["Introduction", "Method", "Results"]);
        assert_eq!(units[0].start_byte, 0);
        assert_eq!(units.last().unwrap().end_byte, PAPER.len());
        for w in units.windows(2) {
            assert!(w[0].end_byte <= w[1].start_byte && PAPER[w[0].end_byte..w[1].start_byte].trim().is_empty());
        }
    }

    #[test]
    fn long_sections_are_chunked_within_limit() {
        let para = "word ".repeat(300) + "\n\n";
        let paper = format!("# Long\n\n{}", para.repeat(10));
        let units = segment(&paper);
        assert!(units.len() > 1);
        assert!(units.iter().all(|u| u.end_byte - u.start_byte <= MAX_UNIT_BYTES));
        for w in units.windows(2) {
            assert!(w[0].end_byte <= w[1].start_byte);
        }
    }

    #[test]
    fn host_checks_find_what_they_name() {
        let (c, h) = load().unwrap();
        let run = host_checks(PAPER, &c, &h);
        let srcs = ops(&run.findings);
        for op in [
            "host:review.check.repeated_word",
            "host:review.check.misspelling",
            "host:review.check.claim_hygiene",
            "host:review.check.arithmetic",
            "host:review.check.math_delimiters",
            "host:review.check.environments",
            "host:review.check.dangling_ref",
        ] {
            assert!(srcs.iter().any(|s| s == op), "missing {op}: {srcs:?}");
        }
        let arith: Vec<&Finding> = run.findings.iter().filter(|f| f.source == "host:review.check.arithmetic").collect();
        assert_eq!(arith.len(), 1, "only 2 + 2 = 5 is wrong");
        assert!(arith[0].problem.contains("gives 4"));
        assert_eq!(run.arithmetic_statements_checked, 3);
        for f in &run.findings {
            assert_eq!(&PAPER[f.start_byte.unwrap()..f.end_byte.unwrap()].chars().take(4).collect::<String>(), &f.quote.chars().take(4).collect::<String>());
        }
    }

    #[test]
    fn arithmetic_ignores_partial_expressions_and_overflow() {
        let (c, _) = load().unwrap();
        let mut out = vec![];
        let n = arithmetic_checks("1 + 2 * 3 = 7 and x2 + 1 = 3 and 1.5 + 1 = 2 and 99999999999999999999999999999 * 99999999999999 = 1", &c, &mut out);
        assert!(out.is_empty(), "{out:?}");
        assert_eq!(n, 0);
    }

    #[test]
    fn anchoring_exact_normalized_and_missing() {
        let text = "We assume the map\n  is continuous.";
        assert_eq!(anchor(text, "assume").map(|a| a.2), Some("EXACT"));
        assert_eq!(anchor(text, "\"assume\"").map(|a| a.2), Some("EXACT"));
        let (s, e, m) = anchor(text, "the map is continuous").unwrap();
        assert_eq!(m, "WHITESPACE_NORMALIZED");
        assert_eq!(&text[s..e], "the map\n  is continuous");
        assert!(anchor(text, "the map is smooth").is_none());
        assert!(anchor(text, "").is_none());
    }

    #[test]
    fn producer_and_critic_parsing() {
        let (raws, bad, end) = parse_producer("F || MATH || HIGH || 2 + 2 = 5 || wrong sum || write 4\nnonsense\nF || WEIRD || LOW || a || b || c\nEND\nF || MATH || LOW || x || y || z");
        assert!(end);
        assert_eq!(raws.len(), 1);
        assert_eq!(raws[0].quote, "2 + 2 = 5");
        assert_eq!(bad.len(), 2);
        let v = parse_critic("K || P1 || KEEP || right\nK || P9 || KEEP || unknown id\nK || P2 || maybe || x", &["P1", "P2"]);
        assert_eq!(v.len(), 1);
        assert_eq!(v["P1"].0, "KEEP");
    }

    /// A stand-in model that answers each turn with a binding-correct reply.
    fn canned(answers: Vec<String>) -> impl FnMut(&PreparedTaskTurn) -> ModelOutcome {
        let mut it = answers.into_iter();
        move |turn| {
            let answer = it.next().unwrap_or_else(|| "END".into());
            let mut reply = turn.binding.clone();
            reply.as_object_mut().unwrap().remove("checker_id");
            reply["answer"] = json!(answer);
            let mut out = crate::model::check_content(turn, "test/model:free", &reply.to_string());
            out.served_by = Some("test/served".into());
            out
        }
    }

    #[test]
    fn full_run_statuses_and_replay() {
        let paper = "# One\n\nWe assume the operator is bounded. Hence every sequence converges.\n";
        let producer = "F || ASSUMPTION || MEDIUM || We assume the operator is bounded. || boundedness is used but never justified || cite or prove boundedness\n\
F || ASSERTION || HIGH || Hence every sequence converges. || does not follow || restrict to bounded sequences\n\
F || MATH || HIGH || 1 + 1 = 3 || invented quote || none\nEND";
        let critic = "K || P1 || KEEP || used later\nK || P2 || REJECT || it follows from compactness\nEND";
        let out = run_all(paper, 8, canned(vec![producer.into(), critic.into()]));
        assert_eq!(out["status"], "COMPLETE", "{out}");
        let fs = out["report"]["findings"].as_array().unwrap();
        let st: Vec<&str> = fs.iter().map(|f| f["status"].as_str().unwrap()).collect();
        assert!(st.contains(&"PROPOSED") && st.contains(&"CONTESTED") && st.contains(&"UNANCHORED"), "{st:?}");
        assert_eq!(out["receipt"]["model_calls_made"], 2);
        assert_eq!(out["retained"]["candidate_antibodies"].as_array().unwrap().len(), 1);
        assert!(out["annotated_markdown"].as_str().unwrap().contains("⟦F1⟧"));
        assert_eq!(out["action_log"].as_array().unwrap().len(), 6);
        assert_eq!(out["action_log"].as_array().unwrap().last().unwrap()["chain_sha256"], out["retained"]["action_log_sha256"]);
    }

    #[test]
    fn tampered_section_result_is_refused_on_assembly() {
        let paper = "# One\n\nWe assume the operator is bounded.\n";
        let mut sec = section(paper, "U1", canned(vec!["F || ASSUMPTION || LOW || We assume || x || y\nEND".into(), "K || P1 || KEEP || ok\nEND".into()]));
        let hexed = sec["producer"]["evidence"]["pfp_raw_reply_hex"].as_str().unwrap().to_owned();
        let mut raw = hex::decode(hexed).unwrap();
        let last = raw.len() - 3;
        raw[last] = b'Z';
        sec["producer"]["evidence"]["pfp_raw_reply_hex"] = json!(hex::encode(raw));
        let out = assemble(paper, &[sec], 8);
        assert_eq!(out["units"][0]["status"], "REFUSED");
    }

    #[test]
    fn incomplete_producer_cannot_claim_review_or_trigger_a_critic() {
        let paper = "# One\n\nA claim.\n";
        for (answer, status) in [
            ("", "MODEL_FAILED"),
            ("nonsense\nEND", "INCOMPLETE"),
            ("F || MATH || HIGH || A claim. || problem || repair", "INCOMPLETE"),
        ] {
            let mut calls = 0;
            let mut model = canned(vec![answer.into()]);
            let sec = section(paper, "U1", |turn| { calls += 1; model(turn) });
            assert_eq!(calls, 1);
            let out = assemble(paper, &[sec], 8);
            assert_eq!(out["units"][0]["status"], status);
            assert!(out["report"]["findings"].as_array().unwrap().iter().all(|f| f["status"] != "PROPOSED"));
        }
        let complete = run_all(paper, 8, canned(vec!["END".into()]));
        assert_eq!(complete["units"][0]["status"], "REVIEWED");
    }

    #[test]
    fn incomplete_critic_keeps_findings_unreviewed() {
        let paper = "# One\n\nA claim. Another claim.\n";
        let producer = "F || MATH || HIGH || A claim. || problem || repair\nF || MATH || HIGH || Another claim. || problem || repair\nEND";
        for critic in ["END", "K || P1 || KEEP || yes\nEND", "K || P1 || KEEP || yes\nK || P2 || KEEP || yes"] {
            let out = run_all(paper, 8, canned(vec![producer.into(), critic.into()]));
            assert_eq!(out["units"][0]["status"], "INCOMPLETE");
            assert!(out["report"]["findings"].as_array().unwrap().iter().all(|f| f["status"] == "UNREVIEWED"));
        }
        let mut sec = section(paper, "U1", canned(vec![producer.into(), "END".into()]));
        sec["critic"] = Value::Null;
        assert_eq!(assemble(paper, &[sec], 8)["units"][0]["status"], "INCOMPLETE");
    }

    #[test]
    fn offline_and_budget_statuses() {
        let paper = "# A\n\ntext a\n\n# B\n\ntext b\n";
        let out = run_all(paper, 1, |_| ModelOutcome::not_called("m", "offline run requested"));
        assert_eq!(out["units"][0]["status"], "NOT_CALLED");
        assert_eq!(out["units"][1]["status"], "BUDGET_EXHAUSTED");
        assert_eq!(out["receipt"]["model_calls_made"], 0);
    }

    #[test]
    fn refusals() {
        assert_eq!(plan("  ", 8)["status"], "REFUSED");
        assert_eq!(plan(&"x".repeat(MAX_PAPER_BYTES + 1), 8)["refusal"]["code"], "PAPER_TOO_LARGE");
        assert_eq!(section("# A\n\nb\n", "U9", |_| ModelOutcome::not_called("m", "x"))["refusal"]["code"], "UNIT_UNKNOWN");
    }
}
