//! Level Engine gate, freeze, pin, preflight, injection and Lean-audit
//! decisions. AuthorityEffect: None.
//!
//! Ports of the verdicts the Python operations package computed in `gate.py`,
//! `freeze.py`, `vendor.py`, `preflight.py`, `inject.py`, `lean_build.py` and
//! `lean_audit.py`. Python runs the subprocesses (git, pytest, coverage, lake)
//! and lists the files; every comparison, digest, threshold and summary is
//! decided here. Each operation takes one JSON payload and answers one JSON
//! value; a refusal keeps the Python code.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use regex::Regex;
use serde_json::{json, Map, Value};

use super::pyjson::{self, Refusal};
use super::pyval::{py_bool, py_eq, py_int, py_str, py_str_opt};

pub const MIN_TESTS: i64 = 90;
pub const COVERAGE_MIN_PERCENT: i64 = 95;
pub const EMBARGO_DIGEST: &str = "f71756beac69fb9b2c3181331ed56f99db6f7adf472dfe9d0d0be1e3cdb346a4";
const FORBIDDEN_LEAN: &str =
    r"(?m)\bsorry\b|\badmit\b|\bunsafe\b|\bpartial\b|\bnative_decide\b|^\s*axiom\s";
const FORBIDDEN_SEALED: &str =
    r"\b(build_tree|closure_challenge_orbits|automorphisms|pair_orbits)\b";
const AXIOM_LINE: &str =
    r"'(?P<name>[^']+)' (?:depends on axioms: \[(?P<ax>[^\]]*)\]|does not depend on any axioms)";

type Out = Result<Value, Refusal>;

fn bad(detail: impl Into<String>) -> Refusal {
    Refusal::new("LEVEL_ENGINE_CHECK_PAYLOAD", detail)
}

fn get<'a>(p: &'a Value, key: &str) -> Result<&'a Value, Refusal> {
    p.get(key)
        .ok_or_else(|| bad(format!("payload.{key} is required")))
}

fn text<'a>(p: &'a Value, key: &str) -> Result<&'a str, Refusal> {
    get(p, key)?
        .as_str()
        .ok_or_else(|| bad(format!("payload.{key} must be text")))
}

fn int(p: &Value, key: &str) -> Result<BigInt, Refusal> {
    py_int(get(p, key)?).ok_or_else(|| bad(format!("payload.{key} must be an integer")))
}

fn array<'a>(p: &'a Value, key: &str) -> Result<&'a Vec<Value>, Refusal> {
    get(p, key)?
        .as_array()
        .ok_or_else(|| bad(format!("payload.{key} must be a list")))
}

fn strings(p: &Value, key: &str) -> Result<Vec<String>, Refusal> {
    Ok(array(p, key)?.iter().map(py_str).collect())
}

fn read(path: &Path) -> Result<Vec<u8>, Refusal> {
    std::fs::read(path)
        .map_err(|e| Refusal::new("LEVEL_ENGINE_READ", format!("{}: {e}", path.display())))
}

fn read_text(path: &Path) -> Result<String, Refusal> {
    String::from_utf8(read(path)?)
        .map_err(|e| Refusal::new("LEVEL_ENGINE_READ", format!("{}: {e}", path.display())))
}

fn hex_bytes(value: &Value) -> Result<Vec<u8>, Refusal> {
    let s = value
        .as_str()
        .ok_or_else(|| bad("bytes travel as hex text"))?;
    if s.len() % 2 != 0 {
        return Err(bad("odd hex length"));
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| bad("bad hex")))
        .collect()
}

fn regex(pattern: &str) -> Regex {
    Regex::new(pattern).expect("a fixed pattern compiles")
}

/// `100 * a / b` rounded half to even at two decimals, as Python's `:.2f` prints it.
pub fn percent_text(a: &BigInt, b: &BigInt) -> String {
    let b = if b.is_zero() {
        BigInt::from(1)
    } else {
        b.clone()
    };
    let num = a * BigInt::from(10_000);
    let (mut q, r) = (&num / &b, &num % &b);
    let twice = r.abs() * 2;
    if twice > b.abs() || (twice == b.abs() && (&q % 2) != BigInt::zero()) {
        q += 1;
    }
    let neg = q.is_negative();
    let q = q.abs();
    let whole = &q / 100;
    let frac = &q % 100;
    format!("{}{whole}.{frac:0>2}", if neg { "-" } else { "" })
}

fn at_least_percent(a: &BigInt, b: &BigInt, min: i64) -> bool {
    let b = if b.is_zero() {
        BigInt::from(1)
    } else {
        b.clone()
    };
    a * BigInt::from(100) >= &b * BigInt::from(min)
}

/// The number of tests a `pytest --collect-only -q` run reports.
pub fn collected(stdout: &str) -> i64 {
    let total = regex(r"(\d+) tests? collected");
    if let Some(last) = total.captures_iter(stdout).last() {
        return last[1].parse().unwrap_or(0);
    }
    regex(r"(?m)^\S+\.py: (\d+)$")
        .captures_iter(stdout)
        .filter_map(|c| c[1].parse::<i64>().ok())
        .sum()
}

fn op_tests(p: &Value) -> Out {
    let codes_ok = array(p, "codes")?
        .iter()
        .all(|c| py_int(c) == Some(BigInt::zero()));
    let count = int(p, "count")?;
    let totals = get(p, "totals")?;
    let (cl, ns) = (
        int(totals, "covered_lines")?,
        int(totals, "num_statements")?,
    );
    let (cb, nb) = (
        int(totals, "covered_branches")?,
        int(totals, "num_branches")?,
    );
    let line_ok = at_least_percent(&cl, &ns.clone().max(BigInt::from(1)), COVERAGE_MIN_PERCENT);
    let branch_ok = at_least_percent(&cb, &nb.clone().max(BigInt::from(1)), COVERAGE_MIN_PERCENT);
    let message = format!(
        "  collected {count} tests (minimum {MIN_TESTS}); line {}% (minimum {COVERAGE_MIN_PERCENT}.0); branch {}% (minimum {COVERAGE_MIN_PERCENT}.0)",
        percent_text(&cl, &ns.max(BigInt::from(1))),
        percent_text(&cb, &nb.max(BigInt::from(1)))
    );
    let passed = codes_ok && count >= BigInt::from(MIN_TESTS) && line_ok && branch_ok;
    Ok(json!({"passed": passed, "lines": [message]}))
}

fn all_zero(p: &Value, key: &str) -> Result<bool, Refusal> {
    Ok(match p.get(key) {
        None => true,
        Some(_) => array(p, key)?
            .iter()
            .all(|c| py_int(c) == Some(BigInt::zero())),
    })
}

fn op_lean_tokens(p: &Value) -> Out {
    let pattern = regex(FORBIDDEN_LEAN);
    let mut lines = Vec::new();
    for path in strings(p, "files")? {
        let path = PathBuf::from(path);
        if pattern.is_match(&read_text(&path)?) {
            let name = path
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            lines.push(format!("  FORBIDDEN TOKEN: {name}"));
        }
    }
    let passed = lines.is_empty() && all_zero(p, "codes")?;
    Ok(json!({"passed": passed, "lines": lines}))
}

fn walk(base: &Path, dir: &Path, out: &mut BTreeMap<String, Vec<u8>>) -> Result<(), Refusal> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Ok(());
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            walk(base, &path, out)?;
        } else if path.is_file() {
            let rel = path.strip_prefix(base).unwrap_or(&path);
            let rel = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join("/");
            out.insert(rel, read(&path)?);
        }
    }
    Ok(())
}

fn tree(base: &Path, dirs: &[String]) -> Result<BTreeMap<String, Vec<u8>>, Refusal> {
    let mut out = BTreeMap::new();
    for d in dirs {
        walk(base, &base.join(d), &mut out)?;
    }
    Ok(out)
}

fn op_records(p: &Value) -> Out {
    let dirs = strings(p, "dirs")?;
    let fresh = tree(Path::new(text(p, "fresh_root")?), &dirs)?;
    let committed = tree(Path::new(text(p, "committed_root")?), &dirs)?;
    let names: BTreeSet<&String> = fresh.keys().chain(committed.keys()).collect();
    let mut lines: Vec<String> = names
        .into_iter()
        .filter(|k| fresh.get(*k) != committed.get(*k))
        .map(|k| format!("  RECORD DRIFT: {k}"))
        .collect();
    let passed = !fresh.is_empty() && lines.is_empty();
    lines.push(format!("  {} records regenerated", fresh.len()));
    Ok(json!({"passed": passed, "lines": lines}))
}

pub fn embargo_digest(list: &Value) -> Result<String, Refusal> {
    Ok(pyjson::sha256_hex(&pyjson::dumps(list)?))
}

fn op_embargo(p: &Value) -> Out {
    let mut ok = true;
    let mut lines = Vec::new();
    if embargo_digest(get(p, "embargo_list")?)? != EMBARGO_DIGEST {
        lines.push("  EMBARGO LIST DRIFT: the pinned digest does not match".to_owned());
        ok = false;
    }
    let pattern = regex(FORBIDDEN_SEALED);
    let sources = strings(p, "sources")?;
    for source in &sources {
        if pattern.is_match(&read_text(Path::new(source))?) {
            lines.push(format!("  EMBARGOED ENTRY POINT NAMED: {source}"));
            ok = false;
        }
    }
    lines.push(format!(
        "  {} sources scanned for embargoed sealed entry points",
        sources.len()
    ));
    Ok(json!({"passed": ok, "lines": lines}))
}

fn op_preflight_step(p: &Value) -> Out {
    let mut ok = true;
    let mut lines = Vec::new();
    for entry in array(p, "inputs")? {
        let name = py_str(get(entry, "name")?);
        if get(entry, "intake_ok")? != &Value::Bool(true) {
            lines.push(format!(
                "  INTAKE DOES NOT REFUSE THE PROBE BATTERY: {name}"
            ));
            ok = false;
        }
        if let Some(probes) = get(entry, "probes_left_to_target_schema")?.as_object() {
            for (probe, why) in probes {
                lines.push(format!(
                    "  {name}: probe {probe} left to the target schema ({})",
                    py_str(why)
                ));
            }
        }
        lines.push(format!(
            "  {name}: target {}",
            py_str(get(entry, "target")?)
        ));
    }
    for row in array(p, "grade_rows")? {
        let status = py_str(get(row, "status")?);
        if status != "EXPECTED" && status != "UNRESOLVED" {
            lines.push(format!(
                "  STATUS {status}: {}",
                py_str(get(row, "challenge_id")?)
            ));
            ok = false;
        }
    }
    Ok(json!({"passed": ok, "lines": lines}))
}

fn op_hygiene(p: &Value) -> Out {
    let mut total = BigInt::zero();
    let mut lines = Vec::new();
    let counts = array(p, "counts")?;
    for c in counts {
        let (w, f, o) = (int(c, "watch")?, int(c, "firewall")?, int(c, "outside")?);
        if !w.is_zero() || !f.is_zero() || !o.is_zero() {
            lines.push(format!(
                "{}: watch={w} firewall={f} outside={o}",
                py_str(get(c, "path")?)
            ));
        }
        total += w + f + o;
    }
    Ok(
        json!({"passed": total.is_zero(), "total": total.to_string(), "lines": lines,
              "summary": format!("{} files scanned, {total} hits (count only)", counts.len())}),
    )
}

fn op_summary(p: &Value) -> Out {
    let mut lines = Vec::new();
    let mut all = true;
    for row in array(p, "results")? {
        let pair = row
            .as_array()
            .filter(|r| r.len() == 2)
            .ok_or_else(|| bad("a result is [name, ok]"))?;
        let ok = pair[1] == Value::Bool(true);
        all &= ok;
        lines.push(format!(
            "  {}  {}",
            if ok { "PASS" } else { "FAIL" },
            py_str(&pair[0])
        ));
    }
    Ok(json!({"exit": if all { 0 } else { 1 }, "lines": lines}))
}

fn short(s: &str) -> &str {
    &s[..s.len().min(8)]
}

fn op_freeze_imported(p: &Value) -> Out {
    let name = text(p, "name")?;
    let source = text(p, "source")?;
    if get(p, "present")? != &Value::Bool(true) {
        return Ok(
            json!({"ok": false, "lines": [format!("  {name}: NOT CHECKABLE: the source repository {source} is absent")]}),
        );
    }
    let (pr, sp, rec) = (
        text(p, "predictions")?,
        text(p, "specs")?,
        text(p, "records")?,
    );
    let anc = get(p, "ancestors")?;
    let flag = |k: &str| anc.get(k) == Some(&Value::Bool(true));
    let order = flag("predictions_specs")
        && flag("specs_records")
        && pr != sp
        && sp != rec
        && flag("records_head");
    let mut lines = Vec::new();
    let mut same = true;
    let files = array(p, "files")?;
    if !files
        .iter()
        .any(|f| f.get("expect") == Some(&Value::Bool(true)))
    {
        lines.push(format!(
            "  {name}: NO FROZEN EXPECTATIONS LISTED AT THE SOURCE HEAD"
        ));
        same = false;
    }
    for f in files {
        let rel = py_str(get(f, "rel")?);
        let shown = match get(f, "shown_hex")? {
            Value::Null => None,
            v => Some(hex_bytes(v)?),
        };
        let local = std::fs::read(text(f, "local")?).ok();
        if shown.is_none() || local.is_none() || shown != local {
            lines.push(format!(
                "  {name}: FROZEN FILE DIFFERS FROM THE SOURCE: {rel}"
            ));
            same = false;
        }
    }
    let base = Path::new(source)
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    lines.push(format!(
        "  {name}: predictions {} < specs {} < first records {} in {base}: {}",
        short(pr),
        short(sp),
        short(rec),
        py_bool(order)
    ));
    Ok(json!({"ok": order && same, "lines": lines}))
}

fn op_freeze_local(p: &Value) -> Out {
    let rel = text(p, "rel")?;
    let added = strings(p, "added")?;
    let Some(first) = added.last() else {
        return Ok(
            json!({"ok": false, "lines": [format!("  {rel}: NOT CHECKABLE: not committed")]}),
        );
    };
    let leaks = strings(p, "touched")?.iter().any(|t| {
        format!("/{t}").contains("/bundles/") || format!("/{t}").contains("/bindings/generated/")
    });
    let later = !array(p, "later")?.is_empty();
    Ok(json!({"ok": !leaks && later, "lines": [format!(
        "  {rel}: frozen at {}, no record in that commit: {}; records after it: {}",
        short(first), py_bool(!leaks), py_bool(later))]}))
}

fn op_vendor(p: &Value) -> Out {
    let name = text(p, "name")?;
    let pin = get(p, "pin")?;
    if get(p, "present")? != &Value::Bool(true) {
        return Ok(
            json!({"problems": [format!("{name}: vendored clone missing at {}", py_str_opt(pin.get("path")))]}),
        );
    }
    let mut problems = Vec::new();
    let (head, tree) = (text(p, "head")?, text(p, "tree")?);
    let commit = py_str_opt(pin.get("commit"));
    let pinned_tree = py_str_opt(pin.get("tree"));
    if head != commit {
        problems.push(format!("{name}: HEAD {head} != pinned {commit}"));
    }
    if tree != pinned_tree {
        problems.push(format!("{name}: tree {tree} != pinned {pinned_tree}"));
    }
    if !text(p, "dirty")?.is_empty() {
        problems.push(format!("{name}: vendored clone has tracked modifications"));
    }
    Ok(json!({"problems": problems}))
}

/// The checker's answer: `(verdict, code)`, `ERROR` for anything unreadable.
fn op_checker_output(p: &Value) -> Out {
    let error = json!(["ERROR", null]);
    let Some(stdout) = p.get("stdout_hex").filter(|v| !v.is_null()) else {
        return Ok(error);
    };
    let Ok(stdout) = String::from_utf8(hex_bytes(stdout)?) else {
        return Ok(error);
    };
    let Ok(out) = serde_json::from_str::<Value>(&stdout) else {
        return Ok(error);
    };
    let raw = out.get("verdict").filter(|_| out.is_object());
    let shown = py_str_opt(raw);
    let verdict = match shown.as_str() {
        "PASS" => "ACCEPT".to_owned(),
        "REFUSED" => "REFUSE".to_owned(),
        other => other.to_owned(),
    };
    if int(p, "returncode")? != BigInt::zero()
        || !out.is_object()
        || (verdict != "ACCEPT" && verdict != "REFUSE")
    {
        return Ok(error);
    }
    let code = match out.get("code") {
        None | Some(Value::Null) => Value::Null,
        Some(c) => json!(py_str(c)),
    };
    Ok(json!([verdict, code]))
}

/// The listed files whose bytes differ from the expected bytes (or are missing).
fn op_drifted(p: &Value) -> Out {
    let mut drifted = Vec::new();
    for f in array(p, "files")? {
        let path = text(f, "path")?;
        let want = hex_bytes(get(f, "hex")?)?;
        if std::fs::read(path).ok().as_deref() != Some(want.as_slice()) {
            drifted.push(path.to_owned());
        }
    }
    Ok(json!(drifted))
}

/// SHA-256 (bare hex) of each blob, in order.
fn op_digests(p: &Value) -> Out {
    let blobs = array(p, "blobs_hex")?;
    let digests = blobs
        .iter()
        .map(|b| hex_bytes(b).map(|bytes| pyjson::sha256_hex(&bytes)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!(digests))
}

fn op_file_digest(p: &Value) -> Out {
    Ok(json!(pyjson::sha256_tag(&read(Path::new(text(
        p, "path"
    )?))?)))
}

fn op_checker_pin(p: &Value) -> Out {
    let path = PathBuf::from(text(p, "path")?);
    if pyjson::sha256_tag(&read(&path)?) != text(p, "sha256")? {
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        return Err(Refusal::new(
            "RR-PIN",
            format!("{name} does not match its pin"),
        ));
    }
    Ok(json!(true))
}

fn op_checker_bar(p: &Value) -> Out {
    for row in array(p, "verdicts")? {
        let pair = row
            .as_array()
            .filter(|r| r.len() == 2)
            .ok_or_else(|| bad("a bar row is [name, verdict]"))?;
        if pair[1] != json!("REFUSE") {
            return Err(Refusal::new(
                "CHECKER_BELOW_BAR",
                format!(
                    "the checker does not refuse the {} payload",
                    py_str(&pair[0])
                ),
            ));
        }
    }
    Ok(json!(true))
}

fn op_preflight_rows(p: &Value) -> Out {
    if get(p, "pinned")? != &Value::Bool(true) {
        return Ok(json!({"rows": [], "target": "NEEDS_TARGET_CHECKER"}));
    }
    let mut rows = Vec::new();
    for f in array(p, "fixtures")? {
        let id = py_str(get(f, "id")?);
        let verdict = get(f, "verdict")?;
        if verdict == "ERROR" {
            rows.push(format!("ERROR:{id}"));
        } else if !py_eq(Some(verdict), f.get("native_verdict")) {
            rows.push(format!("DISAGREEMENT:{id}"));
        }
    }
    let target = if rows.is_empty() {
        "AGREES"
    } else {
        "DISAGREES"
    };
    Ok(json!({"rows": rows, "target": target}))
}

fn op_inject_row(p: &Value) -> Out {
    let code = text(p, "expected_code")?;
    let injected = int(p, "exit_injected")?;
    let recovered = int(p, "exit_recovered")?;
    Ok(json!({
        "fired": !injected.is_zero() && text(p, "injected_output")?.contains(code),
        "recovered": recovered.is_zero() && !text(p, "recovered_output")?.contains(code),
    }))
}

fn op_inject_summary(p: &Value) -> Out {
    let all = array(p, "rows")?.iter().all(|r| {
        r.get("fired") == Some(&Value::Bool(true)) && r.get("recovered") == Some(&Value::Bool(true))
    });
    Ok(json!({"exit": if all { 0 } else { 1 }}))
}

/// SHA-256 of each listed file under a root; with `expected`, whether they match it.
fn op_file_hashes(p: &Value) -> Out {
    let root = PathBuf::from(text(p, "root")?);
    let mut hashes = Map::new();
    for rel in strings(p, "paths")? {
        let digest = pyjson::sha256_hex(&read(&root.join(&rel))?);
        hashes.insert(rel, json!(digest));
    }
    let hashes = Value::Object(hashes);
    let matches = p.get("expected").map(|e| py_eq(Some(e), Some(&hashes)));
    Ok(json!({"hashes": hashes, "matches": matches}))
}

fn op_lean_receipt(p: &Value) -> Out {
    let previous = get(p, "previous")?;
    let stale = !py_eq(previous.get("returncode"), Some(&json!(0)))
        || previous.get("sources_stable") != Some(&Value::Bool(true))
        || !py_eq(previous.get("toolchain"), p.get("toolchain"))
        || !py_eq(previous.get("sources"), p.get("sources"));
    if stale {
        return Err(Refusal::new(
            "LEAN_BUILD_STALE",
            "the successful build must match the current source bytes",
        ));
    }
    Ok(json!(true))
}

/// Parse a `#print axioms` log, check the census and the policy, render the report.
fn op_lean_audit(p: &Value) -> Out {
    let pattern = regex(AXIOM_LINE);
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut duplicates: Vec<String> = Vec::new();
    for line in text(p, "log")?.lines() {
        if let Some(c) = pattern.captures(line) {
            let name = c["name"].to_owned();
            let mut axioms: Vec<String> = match c.name("ax") {
                Some(ax) if !ax.as_str().is_empty() => ax
                    .as_str()
                    .split(',')
                    .map(|a| a.trim().to_owned())
                    .collect(),
                _ => Vec::new(),
            };
            axioms.sort();
            if found.contains_key(&name) {
                duplicates.push(name.clone());
            }
            found.insert(name, axioms);
        }
    }
    let census = strings(p, "census")?;
    let policy: BTreeSet<String> = strings(p, "policy")?.into_iter().collect();
    let rc = int(p, "returncode")?;
    let want: BTreeSet<&String> = census.iter().collect();
    let missing: Vec<&String> = want
        .iter()
        .copied()
        .filter(|n| !found.contains_key(*n))
        .collect();
    let extra: Vec<&String> = found.keys().filter(|n| !want.contains(n)).collect();
    let mut lines = Vec::new();
    if !rc.is_zero() {
        lines.push(format!("AXIOM REPORT DID NOT ELABORATE (exit {rc})"));
    }
    for name in &missing {
        lines.push(format!("CENSUS: {name} has no axiom report"));
    }
    for name in extra.iter().copied().chain(duplicates.iter()) {
        lines.push(format!(
            "CENSUS: {name} is reported but not declared, or twice"
        ));
    }
    let mut outside = Map::new();
    for (name, axioms) in &found {
        let out: Vec<&String> = axioms.iter().filter(|a| !policy.contains(*a)).collect();
        if !out.is_empty() {
            lines.push(format!(
                "RR-AXIOM: {name} depends on {}",
                out.iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
            outside.insert(name.clone(), json!(out));
        }
    }
    let ok = rc.is_zero()
        && missing.is_empty()
        && extra.is_empty()
        && duplicates.is_empty()
        && outside.is_empty();
    let rendered: Vec<String> = found
        .iter()
        .map(|(n, a)| {
            format!(
                "{n}: {}",
                if a.is_empty() {
                    "(none)".to_owned()
                } else {
                    a.join(", ")
                }
            )
        })
        .collect();
    let report = rendered.join("\n") + "\n";
    if !report.is_ascii() {
        return Err(Refusal::new(
            "LEAN_REPORT_NOT_ASCII",
            "the axiom report must be ASCII",
        ));
    }
    Ok(
        json!({"ok": ok, "lines": lines, "report": report, "report_sha256": pyjson::sha256_hex(report.as_bytes()),
              "found": found, "missing": missing, "extra": extra, "duplicates": duplicates,
              "outside_policy": outside, "declarations": found.len(), "census": census.len(),
              "policy": policy}),
    )
}

/// Whether the canonical report may be written, or is drifted.
fn op_lean_canonical(p: &Value) -> Out {
    let ok = get(p, "ok")? == &Value::Bool(true);
    let write = get(p, "write")? == &Value::Bool(true);
    let report = text(p, "report")?;
    if write && ok {
        return Ok(json!({"ok": true, "write": true, "lines": []}));
    }
    let same = std::fs::read(text(p, "canonical")?).ok().as_deref() == Some(report.as_bytes());
    if same {
        return Ok(json!({"ok": ok, "write": false, "lines": []}));
    }
    Ok(json!({"ok": false, "write": false,
              "lines": ["AXIOM REPORT DRIFT: the canonical axioms.txt does not match the fresh report"]}))
}

/// Run one named check.
pub fn evaluate(op: &str, payload: &Value) -> Out {
    match op {
        "collected" => Ok(json!(collected(text(payload, "stdout")?))),
        "tests" => op_tests(payload),
        "lean_tokens" => op_lean_tokens(payload),
        "records" => op_records(payload),
        "embargo" => op_embargo(payload),
        "embargo_digest" => Ok(json!(embargo_digest(get(payload, "embargo_list")?)?)),
        "preflight_step" => op_preflight_step(payload),
        "hygiene" => op_hygiene(payload),
        "summary" => op_summary(payload),
        "freeze_imported" => op_freeze_imported(payload),
        "freeze_local" => op_freeze_local(payload),
        "vendor" => op_vendor(payload),
        "checker_output" => op_checker_output(payload),
        "file_digest" => op_file_digest(payload),
        "digests" => op_digests(payload),
        "drifted" => op_drifted(payload),
        "checker_pin" => op_checker_pin(payload),
        "checker_bar" => op_checker_bar(payload),
        "preflight_rows" => op_preflight_rows(payload),
        "inject_row" => op_inject_row(payload),
        "inject_summary" => op_inject_summary(payload),
        "file_hashes" => op_file_hashes(payload),
        "lean_receipt" => op_lean_receipt(payload),
        "lean_audit" => op_lean_audit(payload),
        "lean_canonical" => op_lean_canonical(payload),
        other => Err(Refusal::new("UNKNOWN_LEVEL_ENGINE_CHECK", other.to_owned())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn percentages_round_like_python() {
        let p = |a: i64, b: i64| percent_text(&BigInt::from(a), &BigInt::from(b));
        assert_eq!(p(1, 8), "12.50");
        assert_eq!(p(1, 800), "0.12");
        assert_eq!(p(2, 3), "66.67");
        assert_eq!(p(0, 0), "0.00");
        let out = evaluate("tests", &json!({"codes": [0], "count": 90,
            "totals": {"covered_lines": 95, "num_statements": 100, "covered_branches": 94, "num_branches": 100}})).unwrap();
        assert_eq!(out["passed"], json!(false));
        assert_eq!(out["lines"][0], json!("  collected 90 tests (minimum 90); line 95.00% (minimum 95.0); branch 94.00% (minimum 95.0)"));
    }

    #[test]
    fn collection_counts() {
        assert_eq!(collected("a\n12 tests collected in 0.1s\n"), 12);
        assert_eq!(collected("x/test_a.py: 3\nx/test_b.py: 4\n"), 7);
        assert_eq!(collected("1 test collected\n"), 1);
    }

    #[test]
    fn forbidden_lean_tokens() {
        let pattern = regex(FORBIDDEN_LEAN);
        assert!(pattern.is_match("theorem t : True := by sorry"));
        assert!(pattern.is_match("x\n  axiom foo : Nat\n"));
        assert!(!pattern.is_match("-- the axiomatic view\nsorryless"));
    }

    #[test]
    fn checker_output_mapping() {
        let run = |rc: i64, out: &str| {
            evaluate(
                "checker_output",
                &json!({"returncode": rc, "stdout_hex": hex(out.as_bytes())}),
            )
            .unwrap()
        };
        assert_eq!(run(0, r#"{"verdict": "PASS"}"#), json!(["ACCEPT", null]));
        assert_eq!(
            run(0, r#"{"verdict": "REFUSED", "code": 7}"#),
            json!(["REFUSE", "7"])
        );
        assert_eq!(run(1, r#"{"verdict": "PASS"}"#), json!(["ERROR", null]));
        assert_eq!(run(0, "not json"), json!(["ERROR", null]));
        assert_eq!(
            evaluate(
                "checker_output",
                &json!({"returncode": 0, "stdout_hex": null})
            )
            .unwrap(),
            json!(["ERROR", null])
        );
    }

    #[test]
    fn lean_audit_census_and_policy() {
        let log = "'A.x' depends on axioms: [propext, Quot.sound]\n'A.y' does not depend on any axioms\n'A.z' depends on axioms: [sorryAx]\n";
        let out = evaluate(
            "lean_audit",
            &json!({"log": log, "census": ["A.x", "A.y", "A.w"],
            "policy": ["propext", "Quot.sound", "Classical.choice"], "returncode": 0}),
        )
        .unwrap();
        assert_eq!(out["ok"], json!(false));
        assert_eq!(out["missing"], json!(["A.w"]));
        assert_eq!(out["extra"], json!(["A.z"]));
        assert_eq!(out["outside_policy"], json!({"A.z": ["sorryAx"]}));
        assert_eq!(
            out["report"],
            json!("A.x: Quot.sound, propext\nA.y: (none)\nA.z: sorryAx\n")
        );
    }

    #[test]
    fn freeze_vendor_inject_and_summary() {
        let local = evaluate(
            "freeze_local",
            &json!({"rel": "r", "added": ["bbbbbbbbbb", "aaaaaaaaaa"],
            "touched": ["x/bundles/y.json"], "later": ["c"]}),
        )
        .unwrap();
        assert_eq!(local["ok"], json!(false));
        assert_eq!(
            local["lines"][0],
            json!(
                "  r: frozen at aaaaaaaa, no record in that commit: False; records after it: True"
            )
        );
        let vendor = evaluate(
            "vendor",
            &json!({"name": "V", "pin": {"commit": "c", "tree": "t", "path": "p"},
            "present": true, "head": "c", "tree": "u", "dirty": ""}),
        )
        .unwrap();
        assert_eq!(vendor["problems"], json!(["V: tree u != pinned t"]));
        let row = evaluate("inject_row", &json!({"expected_code": "RR-PIN", "exit_injected": 1,
            "injected_output": "PIN FAIL (RR-PIN)", "exit_recovered": 0, "recovered_output": "PIN OK"})).unwrap();
        assert_eq!(row, json!({"fired": true, "recovered": true}));
        let summary =
            evaluate("summary", &json!({"results": [["a", true], ["b", false]]})).unwrap();
        assert_eq!(summary["exit"], json!(1));
        assert_eq!(
            evaluate("checker_bar", &json!({"verdicts": [["empty", "ACCEPT"]]}))
                .unwrap_err()
                .code,
            "CHECKER_BELOW_BAR"
        );
        let rows = evaluate(
            "preflight_rows",
            &json!({"pinned": true, "fixtures": [
            {"id": "a", "verdict": "ACCEPT", "native_verdict": "ACCEPT"},
            {"id": "b", "verdict": "ERROR", "native_verdict": "ACCEPT"},
            {"id": "c", "verdict": "REFUSE", "native_verdict": "ACCEPT"}]}),
        )
        .unwrap();
        assert_eq!(
            rows,
            json!({"rows": ["ERROR:b", "DISAGREEMENT:c"], "target": "DISAGREES"})
        );
    }

    #[test]
    fn digests_and_drift() {
        let digests = evaluate("digests", &json!({"blobs_hex": ["", "6162"]})).unwrap();
        assert_eq!(
            digests,
            json!([
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
                "fb8e20fc2e4c3f248c60c39bd652f3c1347298bb977b8b4d5903b85055620603"
            ])
        );
        let dir = std::env::temp_dir().join(format!("level_engine_drift_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("a.lean");
        std::fs::write(&file, b"ab").unwrap();
        let path = file.to_string_lossy().into_owned();
        let missing = dir.join("b.lean").to_string_lossy().into_owned();
        let drifted = evaluate(
            "drifted",
            &json!({"files": [{"path": path, "hex": "6162"}, {"path": missing, "hex": ""}]}),
        )
        .unwrap();
        assert_eq!(drifted, json!([missing]));
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
