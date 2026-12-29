//! Deposit-consistency rules from the 2026-10-12 review of the MUB(6) deposit. AuthorityEffect: None.
//!
//! Claim-ledger evidence, unconditional prose while a gap is OPEN, relative
//! links, host paths, license declarations, floor assertions on custody
//! counts, session narration, manifest counts in prose and fail-open
//! verifiers. A PASS shows only that the named pattern was not found.
//!
//! The floor-assertion and fail-open rules decide over caller-supplied Python
//! syntax facts, per path:
//! `{"syntax_error": bool, "asserts": [{"line", "text", "ops": [..], "left": O, "right": O}],
//!   "handlers": [{"line", "types": [..] | null, "body": [..]}]}` where
//! `O = {"int": "<decimal>" | null, "names": [..], "attrs": [..], "calls": [..]}`.

use super::text::{
    basename, dirname, join, line_of, normpath, parts, py_str, splitlines, strip, strip_code,
    suffix, take_chars, truthy, walk_objects,
};
use super::*;
use std::collections::{BTreeMap, BTreeSet};

const HYGIENE: &str = "CLAIM_HYGIENE";
const PACKAGING: &str = "PACKAGING";
const PYTHON_CODE: &str = "PYTHON_CODE";
const MAX_FINDINGS: usize = 50;
const MAX_TEXT_BYTES: usize = 3 * 1024 * 1024;
const TEXT_SUFFIXES: [&str; 17] = [
    ".md", ".json", ".yaml", ".yml", ".py", ".rs", ".lean", ".tex", ".txt", ".toml", ".ipynb",
    ".sh", ".ps1", ".cfg", ".ini", ".csv", ".bib",
];

pub static RULES: [Rule; 9] = [
    Rule {
        meta: Meta {
            id: "R_CLAIM_LEDGER_EVIDENCE_RESOLVES",
            name: "Claim-Ledger Evidence Resolves",
            category: HYGIENE,
            severity: Severity::Blocker,
            description: "Every test file, test node, Lean module and Lean declaration cited by a *_claim_ledger.yaml must exist, and the Lean root must sit inside the package.",
        },
        evaluate: claim_ledger,
    },
    Rule {
        meta: Meta {
            id: "R_OPEN_GAP_RESOLUTION_PROSE",
            name: "No Unconditional-Resolution Prose With Open Gaps",
            category: HYGIENE,
            severity: Severity::Blocker,
            description: "When a gap registry lists an OPEN gap, active Markdown outside archive/ and outside files named in superseded_notice.md must not call a result unconditional or resolved.",
        },
        evaluate: open_gap_prose,
    },
    Rule {
        meta: Meta {
            id: "R_DEPOSIT_RELATIVE_LINKS_RESOLVE",
            name: "Relative Links Resolve Inside Package",
            category: PACKAGING,
            severity: Severity::Major,
            description: "Relative links in active Markdown must point at files or directories inside the package.",
        },
        evaluate: relative_links,
    },
    Rule {
        meta: Meta {
            id: "R_NO_ABSOLUTE_HOST_PATHS",
            name: "No Absolute Host Paths",
            category: PACKAGING,
            severity: Severity::Major,
            description: "Text files under 3 MB must not contain C:\\Users\\..., /home/<user>/, /Users/<user>/ or .codex/worktrees.",
        },
        evaluate: host_paths,
    },
    Rule {
        meta: Meta {
            id: "R_LICENSE_DECLARATION_CONSISTENCY",
            name: "License Declarations Consistent",
            category: PACKAGING,
            severity: Severity::Major,
            description: "Licenses named by LICENSE, the paper header, release JSON and build manifests must each be named in README.md, so readers see which license covers text and which covers code.",
        },
        evaluate: license_consistency,
    },
    Rule {
        meta: Meta {
            id: "R_NO_FLOOR_ASSERTIONS_ON_CUSTODY_COUNTS",
            name: "Exact Custody Counts In Tests",
            category: PYTHON_CODE,
            severity: Severity::Major,
            description: "In test files about manifests, archives or releases, `len(x) >= N` style assertions on entry counts let silent additions or losses pass; assert equality with a recorded count.",
        },
        evaluate: floor_assertions,
    },
    Rule {
        meta: Meta {
            id: "R_NO_SESSION_NARRATION_IN_MANUSCRIPT",
            name: "No Session Narration In Manuscript",
            category: HYGIENE,
            severity: Severity::Major,
            description: "Phrases such as 'at the instruction to publish' or 'the user asked' do not belong in a manuscript.",
        },
        evaluate: session_narration,
    },
    Rule {
        meta: Meta {
            id: "R_MANIFEST_COUNT_PROSE_MATCHES",
            name: "Manifest Counts In Prose Match Files",
            category: PACKAGING,
            severity: Severity::Major,
            description: "A stated entry count for a checksum file must equal its number of non-empty, non-comment lines.",
        },
        evaluate: manifest_count_prose,
    },
    Rule {
        meta: Meta {
            id: "R_VERIFIER_NO_FAIL_OPEN",
            name: "Verifiers Fail Closed",
            category: PYTHON_CODE,
            severity: Severity::Blocker,
            description: "In verify*.py outside tests/, an `except` for ImportError, Exception, BaseException or a bare except whose body is only `pass`/`continue` turns a skipped check into a pass.",
        },
        evaluate: verifier_fail_open,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn cap(mut findings: Vec<Finding>) -> Vec<Finding> {
    findings.truncate(MAX_FINDINGS);
    findings
}

fn is_archived(path: &str) -> bool {
    let p = parts(path);
    p[..p.len().saturating_sub(1)].iter().any(|part| {
        matches!(
            part.to_lowercase().as_str(),
            "archive" | "archives" | "_archive"
        )
    })
}

text::re!(backtick_token, r"`([^`\s]+)`");

fn superseded_paths(ctx: &Package) -> BTreeSet<String> {
    let mut named = BTreeSet::new();
    for path in ctx.list_paths() {
        if basename(path) != "superseded_notice.md" {
            continue;
        }
        named.insert(path.clone());
        for caps in backtick_token().captures_iter(&ctx.read_text(path)) {
            named.insert(caps[1].trim_start_matches(['.', '/']).to_owned());
        }
    }
    named
}

fn active_markdown<'a>(ctx: &'a Package, exempt: &BTreeSet<String>) -> Vec<&'a String> {
    ctx.list_paths()
        .iter()
        .filter(|p| p.ends_with(".md") && !is_archived(p) && !exempt.contains(*p))
        .collect()
}

/// Join `target` to `base`; `None` when the result leaves the package.
fn normalize_inside(base: &str, target: &str) -> Option<String> {
    let joined = if base.is_empty() {
        normpath(target)
    } else {
        normpath(&join(base, target))
    };
    if joined == ".." || joined.starts_with("../") || joined.starts_with('/') {
        return None;
    }
    Some(if joined == "." { String::new() } else { joined })
}

fn path_exists(ctx: &Package, rel: &str) -> bool {
    if rel.is_empty() || ctx.has_file(rel) {
        return true;
    }
    let prefix = format!("{}/", rel.trim_end_matches('/'));
    ctx.list_paths().iter().any(|p| p.starts_with(&prefix))
}

// ---------------------------------------------------------------- 1. ledger

text::re!(claim_ledger_file, r"_claim_ledger\.ya?ml$");
text::re!(
    lean_decl,
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)[ \t]+([\w.'!?]+)"
);

fn lean_declarations(text: &str) -> BTreeSet<String> {
    lean_decl()
        .captures_iter(text)
        .map(|c| c[1].rsplit('.').next().unwrap_or("").to_owned())
        .collect()
}

fn yaml_to_json(value: serde_yaml::Value) -> Value {
    use serde_yaml::Value as Y;
    match value {
        Y::Null => Value::Null,
        Y::Bool(b) => Value::Bool(b),
        Y::Number(n) => {
            serde_json::from_str(&n.to_string()).unwrap_or_else(|_| Value::String(n.to_string()))
        }
        Y::String(s) => Value::String(s),
        Y::Sequence(items) => Value::Array(items.into_iter().map(yaml_to_json).collect()),
        Y::Mapping(map) => {
            let mut out = Map::new();
            for (k, v) in map {
                let key = match yaml_to_json(k) {
                    Value::String(s) => s,
                    other => py_str(&other),
                };
                out.insert(key, yaml_to_json(v));
            }
            Value::Object(out)
        }
        Y::Tagged(tagged) => yaml_to_json(tagged.value),
    }
}

struct LeanSource<'a> {
    ctx: &'a Package,
    inside: Option<String>,
    outside: Option<std::path::PathBuf>,
}

impl<'a> LeanSource<'a> {
    fn new(ctx: &'a Package, ledger: &str, root: Option<&str>) -> Self {
        let Some(root) = root else {
            return LeanSource {
                ctx,
                inside: Some(String::new()),
                outside: None,
            };
        };
        let ledger_dir = dirname(ledger);
        let inside = normalize_inside(ledger_dir, root);
        let outside = match (&inside, ctx.directory()) {
            (None, Some(dir)) => {
                let raw = dir.join(ledger_dir).join(root);
                Some(std::fs::canonicalize(&raw).unwrap_or(raw))
            }
            _ => None,
        };
        LeanSource {
            ctx,
            inside,
            outside,
        }
    }

    fn read_module(&self, module: &str) -> Option<String> {
        let rel = format!("{}.lean", module.replace('.', "/"));
        if let Some(inside) = &self.inside {
            let mut candidates = vec![if inside.is_empty() {
                rel.clone()
            } else {
                join(inside, &rel)
            }];
            if inside.is_empty() {
                candidates.push(join("lean4", &rel));
            }
            return candidates
                .into_iter()
                .find(|c| self.ctx.has_file(c))
                .map(|c| self.ctx.read_text(&c));
        }
        let path = self.outside.as_ref()?.join(&rel);
        if path.is_file() {
            return std::fs::read(path)
                .ok()
                .map(|b| String::from_utf8_lossy(&b).into_owned());
        }
        None
    }
}

/// Python iteration over a JSON value: list items, or the characters of a string.
fn py_iter(value: &Value) -> Vec<Value> {
    match value {
        Value::Array(items) => items.clone(),
        Value::String(s) => s.chars().map(|c| Value::String(c.to_string())).collect(),
        Value::Object(map) => map.keys().map(|k| Value::String(k.clone())).collect(),
        _ => Vec::new(),
    }
}

fn claim_ledger(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let ledgers = ctx.find_files(claim_ledger_file());
    if ledgers.is_empty() {
        return Ok(pass(json!({ "ledgers": 0 })));
    }
    let mut findings = Vec::new();
    for ledger in &ledgers {
        findings.extend(check_ledger(m, ctx, ledger));
    }
    if findings.is_empty() {
        return Ok(pass(json!({ "ledgers": ledgers.len() })));
    }
    let count = findings.len();
    Ok(fail(
        cap(findings),
        json!({ "ledgers": ledgers.len(), "findings": count }),
    ))
}

fn check_ledger(m: &Meta, ctx: &Package, ledger: &str) -> Vec<Finding> {
    let data = match serde_yaml::from_str::<serde_yaml::Value>(&ctx.read_text(ledger)) {
        Ok(v) => yaml_to_json(v),
        Err(e) => return vec![Finding::new(m, format!("Ledger does not parse: {e}")).at(ledger)],
    };
    let Value::Object(data) = data else {
        return vec![Finding::new(m, "Ledger root is not a mapping.").at(ledger)];
    };
    let root = data.get("lean4_root");
    let source = LeanSource::new(ctx, ledger, root.and_then(Value::as_str));
    let mut findings = Vec::new();
    if source.inside.is_none() {
        findings.push(
            Finding::new(
                m,
                format!(
                    "lean4_root `{}` leaves the package; a downloaded deposit cannot replay the Lean evidence.",
                    root.map(py_str).unwrap_or_default()
                ),
            )
            .at(ledger)
            .fix("Vendor the cited Lean modules into the package, or mark the claims as monorepo-only."),
        );
    }
    let claims = data
        .get("claims")
        .filter(|v| truthy(v))
        .map(py_iter)
        .unwrap_or_default();
    for claim in claims {
        if let Value::Object(claim) = claim {
            findings.extend(check_claim(m, ctx, &source, ledger, &claim));
        }
    }
    findings
}

text::re!(scheme, r"(?i)^[a-z][a-z0-9+.-]*:");

fn check_claim(
    m: &Meta,
    ctx: &Package,
    source: &LeanSource,
    ledger: &str,
    claim: &Map<String, Value>,
) -> Vec<Finding> {
    let claim_id = claim.get("id").map_or_else(|| "<no id>".to_owned(), py_str);
    let mut findings = Vec::new();
    let evidence = claim.get("code_evidence").filter(|v| truthy(v));
    let tests = match evidence {
        Some(Value::Object(e)) => e
            .get("tests")
            .filter(|v| truthy(v))
            .map(py_iter)
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    for reference in tests {
        let Value::String(reference) = reference else {
            continue;
        };
        let (file, node) = match reference.split_once("::") {
            Some((f, n)) => (f, n),
            None => (reference.as_str(), ""),
        };
        if !ctx.has_file(file) {
            findings.push(
                Finding::new(
                    m,
                    format!("{claim_id}: test file `{file}` is not in the package."),
                )
                .at(ledger)
                .fix("Point the claim at an existing test or drop the reference."),
            );
            continue;
        }
        let node_name = if node.is_empty() {
            ""
        } else {
            node.rsplit("::")
                .next()
                .unwrap_or("")
                .split('[')
                .next()
                .unwrap_or("")
        };
        if !node_name.is_empty() {
            let pattern = regex::Regex::new(&format!(
                r"(?m)^\s*(?:async\s+)?def\s+{}\s*\(",
                regex::escape(node_name)
            ))
            .expect("escaped pattern");
            if !pattern.is_match(&ctx.read_text(file)) {
                findings.push(
                    Finding::new(
                        m,
                        format!("{claim_id}: test node `{node_name}` is not defined in `{file}`."),
                    )
                    .at(ledger)
                    .fix("Use the test function name that exists."),
                );
            }
        }
    }
    if let Some(Value::Object(lean)) = claim.get("lean4") {
        let module = lean.get("module").and_then(Value::as_str).unwrap_or("");
        if !module.is_empty() {
            match source.read_module(module) {
                None => findings.push(
                    Finding::new(
                        m,
                        format!("{claim_id}: Lean module `{module}` was not found under the declared Lean root."),
                    )
                    .at(ledger)
                    .fix("Correct the module name or the ledger's lean4_root."),
                ),
                Some(text) => {
                    let declared = lean_declarations(&text);
                    let theorems = lean.get("theorems").filter(|v| truthy(v)).map(py_iter).unwrap_or_default();
                    for theorem in theorems {
                        if let Value::String(theorem) = theorem {
                            if !declared.contains(theorem.rsplit('.').next().unwrap_or("")) {
                                findings.push(
                                    Finding::new(
                                        m,
                                        format!("{claim_id}: `{theorem}` is not declared in Lean module `{module}`."),
                                    )
                                    .at(ledger)
                                    .fix("Cite a declaration that exists in that module."),
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    findings
}

// ---------------------------------------------------------------- 2. open gaps

text::re!(gap_registry, r"gap_registry[^/]*\.json$");
text::re!(
    unconditional,
    r"(?i)\bunconditional(?:ly)?\b[^.\n]*\b(?:resolved|established|mechani[sz]ed|derived|proved|proven|discharged|settled)\b|\b(?:resolved|established|mechani[sz]ed|derived|proved|proven|discharged|settled)\b[^.\n]*\bunconditional(?:ly)?\b|\bresolved in the negative\b"
);
text::re!(
    negation,
    r"(?i)\b(?:not|no longer|withdrawn|superseded|retracted|does not|is open|remains open|historical)\b"
);

fn open_gaps(ctx: &Package) -> Vec<String> {
    let mut opened = Vec::new();
    for path in ctx.find_files(gap_registry()) {
        let Ok(data) = serde_json::from_str::<Value>(&ctx.read_text(path)) else {
            continue;
        };
        for node in walk_objects(&data) {
            let status = node.get("status").map_or_else(String::new, py_str);
            if status.to_uppercase() == "OPEN" {
                let id = ["id", "gap_id", "name"]
                    .iter()
                    .filter_map(|k| node.get(*k))
                    .find(|v| truthy(v))
                    .map_or_else(|| "?".to_owned(), py_str);
                opened.push(id);
            }
        }
    }
    opened
}

fn open_gap_prose(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let gaps = open_gaps(ctx);
    if gaps.is_empty() {
        return Ok(pass(json!({ "open_gaps": 0 })));
    }
    let sorted: Vec<String> = gaps
        .into_iter()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let listed: Vec<String> = sorted.iter().map(|g| format!("'{g}'")).collect();
    let listed = format!("[{}]", listed.join(", "));
    let mut findings = Vec::new();
    for path in active_markdown(ctx, &superseded_paths(ctx)) {
        let text = strip_code(&ctx.read_text(path));
        for (i, line) in splitlines(&text).into_iter().enumerate() {
            if unconditional().is_match(line) && !negation().is_match(line) {
                findings.push(
                    Finding::new(
                        m,
                        format!(
                            "Unconditional-resolution wording while gaps {listed} are OPEN: {}",
                            take_chars(strip(line), 160)
                        ),
                    )
                    .at(path.as_str())
                    .line(i + 1)
                    .fix("State the premise, or list the file in superseded_notice.md if its bytes are pinned."),
                );
            }
        }
    }
    let details = json!({ "open_gaps": sorted });
    if findings.is_empty() {
        return Ok(pass(details));
    }
    Ok(fail(cap(findings), details))
}

// ---------------------------------------------------------------- 3. links

text::re!(md_link, r#"\[[^\]\n]*\]\(([^)\s]+)(?:\s+"[^"]*")?\)"#);

fn link_targets(text: &str) -> Vec<(usize, String)> {
    let stripped = strip_code(text);
    let mut out = Vec::new();
    for caps in text::find_with_lookbehind(md_link(), &stripped, |c| c != Some('!')) {
        let target = caps[1].trim_matches(['<', '>']);
        if scheme().is_match(target) || target.starts_with('#') {
            continue;
        }
        let start = caps.get(0).expect("group 0").start();
        out.push((
            line_of(&stripped, start),
            target.split('#').next().unwrap_or("").to_owned(),
        ));
    }
    out
}

fn relative_links(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for md in active_markdown(ctx, &BTreeSet::new()) {
        let base = dirname(md);
        for (line, target) in link_targets(&ctx.read_text(md)) {
            if target.is_empty() {
                continue;
            }
            match normalize_inside(base, &target) {
                None => findings.push(
                    Finding::new(m, format!("Link `{target}` leaves the package."))
                        .at(md.as_str())
                        .line(line)
                        .fix("Write the path as code text and say it lives in the source repository."),
                ),
                Some(rel) if !path_exists(ctx, &rel) => findings.push(
                    Finding::new(m, format!("Link `{target}` does not resolve."))
                        .at(md.as_str())
                        .line(line)
                        .fix("Fix the path or remove the link."),
                ),
                Some(_) => {}
            }
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(cap(findings), json!({ "broken_links": count })))
}

// ---------------------------------------------------------------- 4. host paths

text::re!(
    host_path,
    r"[A-Za-z]:(?:\\\\|\\|/)Users(?:\\\\|\\|/)[A-Za-z0-9_.-]+|/home/[a-z_][a-z0-9_-]*/|/Users/[A-Za-z][A-Za-z0-9_.-]*/|\.codex(?:\\\\|\\|/)+worktrees"
);

fn host_paths(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        let name = basename(path);
        if !TEXT_SUFFIXES.contains(&suffix(path).to_lowercase().as_str())
            || matches!(name, "SHA256SUMS" | "MANIFEST.sha256")
        {
            continue;
        }
        let data = ctx.read_bytes(path);
        if data.len() > MAX_TEXT_BYTES {
            continue;
        }
        let text = String::from_utf8_lossy(data);
        if let Some(found) = host_path().find(&text) {
            let count = host_path().find_iter(&text).count();
            findings.push(
                Finding::new(
                    m,
                    format!(
                        "Absolute host path `{}` ({count} occurrence(s)).",
                        found.as_str()
                    ),
                )
                .at(path.as_str())
                .line(line_of(&text, found.start()))
                .fix("Replace the prefix with a repository-relative path such as `<repo>/...`."),
            );
        }
    }
    if findings.is_empty() {
        return Ok(pass(no_details()));
    }
    let count = findings.len();
    Ok(fail(cap(findings), json!({ "files": count })))
}

// ---------------------------------------------------------------- 5. licenses

text::re!(
    spdx_apache,
    r"(?i)Apache-2\.0|Apache License,?\s+(?:Version\s+)?2\.0"
);
text::re!(
    spdx_cc,
    r"(?i)CC[- ]BY[- ]4\.0|Creative Commons Attribution 4\.0"
);
text::re!(spdx_mit_name, r#"\bMIT License\b|"MIT""#);
text::re!(spdx_mit_word, r"\bMIT\b");
text::re!(spdx_bsd, r"(?i)BSD-3-Clause|BSD 3-Clause");
text::re!(
    release_json,
    r"(^|/)(zenodo[^/]*\.json|release_manifest\.json)$"
);
text::re!(build_manifest, r"(^|/)(Cargo\.toml|pyproject\.toml)$");
text::re!(license_assignment, r"^\s*license\s*=");

/// `\bMIT\b(?=\s*$)` under MULTILINE: whitespace then a line end.
fn mit_at_line_end(text: &str) -> bool {
    spdx_mit_word().find_iter(text).any(|m| {
        let rest = &text[m.end()..];
        let ws: String = rest.chars().take_while(|c| text::is_space(*c)).collect();
        ws.contains('\n') || ws.len() == rest.len()
    })
}

fn spdx_in(text: &str) -> BTreeSet<&'static str> {
    let mut found = BTreeSet::new();
    if spdx_apache().is_match(text) {
        found.insert("Apache-2.0");
    }
    if spdx_cc().is_match(text) {
        found.insert("CC-BY-4.0");
    }
    if spdx_mit_name().is_match(text) || mit_at_line_end(text) {
        found.insert("MIT");
    }
    if spdx_bsd().is_match(text) {
        found.insert("BSD-3-Clause");
    }
    found
}

fn readme_names(readme: &str, spdx: &str) -> bool {
    match spdx {
        "Apache-2.0" => spdx_apache().is_match(readme),
        "CC-BY-4.0" => spdx_cc().is_match(readme),
        "MIT" => spdx_mit_word().is_match(readme),
        _ => spdx_bsd().is_match(readme),
    }
}

fn license_sources(ctx: &Package) -> BTreeMap<String, BTreeSet<&'static str>> {
    let mut sources = BTreeMap::new();
    if ctx.has_file("LICENSE") {
        let text = ctx.read_text("LICENSE");
        sources.insert(
            "LICENSE".to_owned(),
            spdx_in(
                &splitlines(&text)[..]
                    .iter()
                    .take(5)
                    .copied()
                    .collect::<Vec<_>>()
                    .join("\n"),
            ),
        );
    }
    for path in ["paper.md", "papers/paper.md"] {
        if ctx.has_file(path) {
            let text = ctx.read_text(path);
            let header: Vec<&str> = splitlines(&text)
                .into_iter()
                .take(40)
                .filter(|l| l.to_lowercase().contains("license"))
                .collect();
            sources.insert(path.to_owned(), spdx_in(&header.join("\n")));
        }
    }
    for path in ctx.find_files(release_json()) {
        let Ok(data) = serde_json::from_str::<Value>(&ctx.read_text(path)) else {
            continue;
        };
        let mut values = Vec::new();
        for node in walk_objects(&data) {
            for key in ["license", "manuscript_license"] {
                if let Some(v) = node.get(key).filter(|v| truthy(v)) {
                    values.push(py_str(v));
                }
            }
        }
        sources.insert(path.to_owned(), spdx_in(&values.join("\n")));
    }
    for path in ctx.find_files(build_manifest()) {
        let text = ctx.read_text(path);
        let lines: Vec<&str> = splitlines(&text)
            .into_iter()
            .filter(|l| license_assignment().is_match(l))
            .collect();
        sources.insert(path.to_owned(), spdx_in(&lines.join("\n")));
    }
    sources.retain(|_, v| !v.is_empty());
    sources
}

fn license_consistency(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let sources = license_sources(ctx);
    if sources.is_empty() {
        return Ok(pass(json!({ "licenses": [] })));
    }
    let readme = if ctx.has_file("README.md") {
        ctx.read_text("README.md")
    } else {
        String::new()
    };
    let mut findings = Vec::new();
    for (source, ids) in &sources {
        for spdx in ids {
            if !readme_names(&readme, spdx) {
                findings.push(
                    Finding::new(
                        m,
                        format!("`{source}` declares {spdx}, but README.md does not name it."),
                    )
                    .at("README.md")
                    .fix(
                        "Add a license table to README.md that maps each material to its license.",
                    ),
                );
            }
        }
    }
    Ok(verdict(findings, json!({ "licenses": sources })))
}

// ---------------------------------------------------------------- 6. floor asserts

text::re!(test_file, r"(^|/)test_[^/]*\.py$");
text::re!(
    custody_test_file,
    r"(?i)(manifest|archive|release|custody|checksum|sha256)"
);
text::re!(custody_name, r"(?i)(count|entries|lines|members|files)");

fn syntax_facts<'a>(facts: &'a Facts, path: &str) -> Result<&'a Map<String, Value>, RuleRefusal> {
    facts
        .python_syntax
        .get(path)
        .and_then(Value::as_object)
        .ok_or_else(|| RuleRefusal {
            code: "PAPER_RULES_SYNTAX_FACTS_MISSING",
            message: format!("no Python syntax facts were supplied for {path}"),
        })
}

fn strings(value: Option<&Value>) -> Vec<&str> {
    value
        .and_then(Value::as_array)
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default()
}

fn is_large_int(operand: &Value) -> bool {
    let Some(digits) = operand.get("int").and_then(Value::as_str) else {
        return false;
    };
    let digits = digits.trim_start_matches('0');
    !digits.starts_with('-') && (digits.len() > 2 || digits.parse::<u32>().is_ok_and(|v| v >= 10))
}

fn mentions_custody(operand: &Value) -> bool {
    strings(operand.get("calls")).contains(&"len")
        || strings(operand.get("names"))
            .iter()
            .any(|n| custody_name().is_match(n))
        || strings(operand.get("attrs"))
            .iter()
            .any(|n| custody_name().is_match(n))
}

fn floor_assertions(m: &Meta, ctx: &Package, facts: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.find_files(test_file()) {
        if is_archived(path) || !custody_test_file().is_match(basename(path)) {
            continue;
        }
        let file = syntax_facts(facts, path)?;
        if file
            .get("syntax_error")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            continue;
        }
        for item in file
            .get("asserts")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let ops = strings(item.get("ops"));
            if ops.len() != 1 || !matches!(ops[0], "GtE" | "LtE" | "Gt" | "Lt") {
                continue;
            }
            let (left, right) = (&item["left"], &item["right"]);
            if (is_large_int(right) && mentions_custody(left))
                || (is_large_int(left) && mentions_custody(right))
            {
                let text = item.get("text").and_then(Value::as_str).unwrap_or("");
                let line = item.get("line").and_then(Value::as_u64).unwrap_or(0) as usize;
                findings.push(
                    Finding::new(m, format!("Floor assertion on a custody count: `{text}`."))
                        .at(path)
                        .line(line)
                        .fix("Record the exact count in the release manifest and assert equality with it."),
                );
            }
        }
    }
    Ok(verdict(cap(findings), no_details()))
}

// ---------------------------------------------------------------- 7. narration

text::re!(
    narration,
    r"(?i)\bat the (?:user'?s |author'?s )?instruction\b|\bpublish the changes and stop\b|\bas (?:you|the user) (?:asked|requested)\b|\bthe user (?:asked|requested|instructed)\b|\bin this (?:chat|session|conversation)\b|\bI (?:was|have been) (?:asked|instructed)\b"
);

fn session_narration(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut manuscripts: Vec<&str> = ctx
        .list_paths()
        .iter()
        .filter(|p| basename(p) == "paper.md" && !is_archived(p))
        .map(String::as_str)
        .collect();
    if let Some(primary) = ctx.primary_markdown() {
        if !manuscripts.contains(&primary) {
            manuscripts.push(primary);
        }
    }
    let mut findings = Vec::new();
    for path in manuscripts {
        let text = strip_code(&ctx.read_text(path));
        for found in narration().find_iter(&text) {
            findings.push(
                Finding::new(m, format!("Session narration: `{}`.", found.as_str()))
                    .at(path)
                    .line(line_of(&text, found.start()))
                    .fix("State what was run and its result; drop who asked for it."),
            );
        }
    }
    Ok(verdict(cap(findings), no_details()))
}

// ---------------------------------------------------------------- 8. counts

text::re!(
    count_prose,
    r"`?((?:[\w.-]+/)*(?:[\w.-]+\.sha256|SHA256SUMS))`?\s+(?:contains|has|holds|lists)\s+(\d[\d,]*)\s+(?:entries|lines|files|members)"
);

fn resolve_checksum<'a>(ctx: &'a Package, name: &'a str) -> Option<&'a str> {
    if name.contains('/') {
        return ctx.has_file(name).then_some(name);
    }
    let matches: Vec<&String> = ctx
        .list_paths()
        .iter()
        .filter(|p| basename(p) == name)
        .collect();
    (matches.len() == 1).then(|| matches[0].as_str())
}

fn entry_count(text: &str) -> usize {
    splitlines(text)
        .into_iter()
        .filter(|l| !strip(l).is_empty() && !text::lstrip(l).starts_with('#'))
        .count()
}

fn manifest_count_prose(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for md in active_markdown(ctx, &BTreeSet::new()) {
        let text = ctx.read_text(md);
        for caps in count_prose().captures_iter(&text) {
            let name = caps.get(1).expect("group 1").as_str();
            let Some(target) = resolve_checksum(ctx, name) else {
                continue;
            };
            let digits = caps[2].replace(',', "");
            let stated = digits.trim_start_matches('0');
            let stated = if stated.is_empty() { "0" } else { stated };
            let actual = entry_count(&ctx.read_text(target));
            if stated != actual.to_string() {
                findings.push(
                    Finding::new(
                        m,
                        format!("Prose says `{name}` has {stated} entries; it has {actual}."),
                    )
                    .at(md.as_str())
                    .line(line_of(&text, caps.get(0).expect("group 0").start()))
                    .fix("Update the stated count."),
                );
            }
        }
    }
    Ok(verdict(cap(findings), no_details()))
}

// ---------------------------------------------------------------- 9. fail-open

text::re!(verify_file, r"(^|/)verify[^/]*\.py$");

fn verifier_fail_open(m: &Meta, ctx: &Package, facts: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.find_files(verify_file()) {
        if is_archived(path) || format!("/{path}").contains("/tests/") {
            continue;
        }
        let file = syntax_facts(facts, path)?;
        if file
            .get("syntax_error")
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            continue;
        }
        for handler in file
            .get("handlers")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let body = strings(handler.get("body"));
            if !body
                .iter()
                .all(|k| matches!(*k, "Pass" | "Continue" | "Expr:Constant"))
            {
                continue;
            }
            let names: BTreeSet<&str> = match handler.get("types") {
                Some(Value::Array(_)) => strings(handler.get("types")).into_iter().collect(),
                _ => ["<bare>"].into_iter().collect(),
            };
            if names.iter().any(|n| {
                matches!(
                    *n,
                    "Exception"
                        | "BaseException"
                        | "ImportError"
                        | "ModuleNotFoundError"
                        | "<bare>"
                )
            }) {
                let listed: Vec<&str> = names.into_iter().collect();
                let line = handler.get("line").and_then(Value::as_u64).unwrap_or(0) as usize;
                findings.push(
                    Finding::new(
                        m,
                        format!("Silent `except {}` in a verifier.", listed.join(", ")),
                    )
                    .at(path)
                    .line(line)
                    .fix("Record an error, or require an explicit skip flag and print SKIPPED."),
                );
            }
        }
    }
    Ok(verdict(cap(findings), no_details()))
}
