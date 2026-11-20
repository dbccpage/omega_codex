//! Operational check: exact-code mutation census and anti-hollow probe battery.
//!
//! OPERATIONAL. A meta-check over checks that refuse with codes. It makes no formal claim.
//!
//! Convention.
//! - A check declares a closed registry of refusal codes and one entry point that takes a
//!   JSON payload and returns the codes it refuses with (empty when it accepts).
//! - Its injections are data: `{code, name, payload}`. The census itself feeds each payload
//!   to the entry point. `exact: false` may be set when other refusals cascade from the same
//!   defect; such an entry covers its code only if the code is among those returned, and is
//!   listed as inexact.
//! - A check may opt into the probe battery by giving a positive payload and the expected
//!   code per probe (`empty`, `verdict`, or a probe id).
//!
//! The census. For each target: the registry must exist and be a non-empty list of distinct
//! non-empty strings; the injections must exist and be non-empty; every registered code must
//! have at least one injection refused with exactly that code; an injection naming an
//! unregistered code, refused with another set of codes, or failing to run, is refused.
//!
//! Probe battery: empty_object, empty_list, null, lists_emptied, flags_for_data, verdict_only
//! and data_plus_verdict, derived from the positive here, never supplied by the producer. A
//! probe equal to the positive is marked PROBE-IDENTICAL-TO-POSITIVE and not run. Each other
//! probe must be refused with its expected code among the codes returned, and with registered
//! codes only.
//!
//! Difference from the Python census this replaces. There, an injection was a callable in
//! the test file, and a profiler hook checked that the codes it returned had been returned by
//! a function of the script under test (refusal CENSUS_CODE_NOT_FROM_SCRIPT). Rust has no
//! such hook. Here an injection cannot return codes at all: it is a payload, and the only
//! codes the census sees come from the target's entry point. That refusal code is therefore
//! gone from the registry. What this does not check, as before: that a code was returned for
//! the injected defect rather than for another reason; an entry point that returns every code
//! on every input would cover its registry (the probe battery, where declared, catches that
//! on the verdict probes only).
//!
//! Limits of this crate's binary. Targets are Rust values, so the census can only run on
//! targets linked into the program. This crate links one: the census itself. The other wave D
//! checks live in crates this one may not depend on; they are not censused here.
//!
//! Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120, reach/INJECTIONS.md, codes.py,
//! targets.py (probe_battery, same_payload) and receipt.py K6. Not ported: the per-clause
//! one-edit bite rule.

use crate::pyjson::J;
use codex_check_common::repo_root;

pub const PROBE_INAPPLICABLE: &str = "PROBE-IDENTICAL-TO-POSITIVE";
pub const EMPTY_PROBES: [&str; 4] = ["empty_object", "empty_list", "null", "lists_emptied"];
pub const VERDICT_PROBES: [&str; 3] = ["flags_for_data", "verdict_only", "data_plus_verdict"];

pub const REFUSAL_CODES: [&str; 10] = [
    "CENSUS_EMPTY_TARGETS",
    "CENSUS_NO_REGISTRY",
    "CENSUS_REGISTRY_MALFORMED",
    "CENSUS_NO_TEST_FILE",
    "CENSUS_NO_INJECTIONS",
    "CENSUS_UNCOVERED_CODE",
    "CENSUS_UNREGISTERED_CODE",
    "CENSUS_WRONG_REASON",
    "CENSUS_INJECTION_ERROR",
    "CENSUS_HOLLOW_CHECKER",
];

/// Payload in, refusal codes out; `Err` when the check could not run on the payload.
pub type Entry = Box<dyn Fn(&J) -> Result<Vec<String>, String>>;

pub struct Injection {
    /// The code this corrupted input must be refused with. `None` models a malformed entry.
    pub code: Option<String>,
    pub name: String,
    pub exact: bool,
    pub payload: J,
}

impl Injection {
    pub fn new(code: &str, name: &str, payload: J) -> Injection {
        Injection { code: Some(code.to_string()), name: name.to_string(), exact: true, payload }
    }
    pub fn inexact(mut self) -> Injection {
        self.exact = false;
        self
    }
}

pub struct Probe {
    pub positive: J,
    /// probe id, or "empty" / "verdict", to the code expected for it.
    pub codes: Vec<(String, String)>,
}

pub struct Target {
    pub name: String,
    /// `None` when the check declares no registry.
    pub registry: Option<Vec<String>>,
    pub entry: Entry,
    /// `None` when the check has no injection table at all (the old "no test file").
    pub injections: Option<Vec<Injection>>,
    pub probe: Option<Probe>,
}

// ---------------------------------------------------------------- probe battery

fn emptied(value: &J) -> J {
    match value {
        J::Obj(items) => J::Obj(items.iter().map(|(k, v)| (k.clone(), emptied(v))).collect()),
        J::Arr(_) => J::Arr(Vec::new()),
        other => other.clone(),
    }
}

fn flagged(value: &J) -> J {
    match value {
        J::Obj(items) => J::Obj(items.iter().map(|(k, v)| (k.clone(), flagged(v))).collect()),
        _ => J::Bool(true),
    }
}

/// Same payload: objects as mappings, lists in order, scalars by kind and value.
pub fn same_payload(a: &J, b: &J) -> bool {
    a.py_eq(b)
}

/// (probe id, payload, expected code or PROBE_INAPPLICABLE).
pub fn probe_battery(positive: &J, probe_codes: &[(String, String)]) -> Result<Vec<(String, J, String)>, String> {
    let lookup = |key: &str| probe_codes.iter().find(|(k, _)| k == key).map(|(_, v)| v.clone());
    let expected = |pid: &str| -> Result<String, String> {
        lookup(pid)
            .or_else(|| lookup(if EMPTY_PROBES.contains(&pid) { "empty" } else { "verdict" }))
            .ok_or_else(|| format!("no expected code for probe {pid}"))
    };
    let mut battery = vec![
        ("empty_object", J::Obj(Vec::new())),
        ("empty_list", J::Arr(Vec::new())),
        ("null", J::Null),
        ("lists_emptied", emptied(positive)),
        ("flags_for_data", flagged(positive)),
        ("verdict_only", crate::jobj! { "verified" => true }),
    ];
    if let J::Obj(_) = positive {
        let mut with_verdict = positive.clone();
        with_verdict.set("verified", true);
        battery.push(("data_plus_verdict", with_verdict));
    }
    battery
        .into_iter()
        .map(|(pid, payload)| {
            let exp = if same_payload(&payload, positive) { PROBE_INAPPLICABLE.to_string() } else { expected(pid)? };
            Ok((pid.to_string(), payload, exp))
        })
        .collect()
}

fn sorted_set(codes: Vec<String>) -> Vec<String> {
    let mut c = codes;
    c.sort();
    c.dedup();
    c
}

fn run_battery(target: &Target, probe: &Probe, registry: &[String]) -> (Vec<J>, Vec<J>) {
    let (mut rows, mut refusals) = (Vec::new(), Vec::new());
    let battery = match probe_battery(&probe.positive, &probe.codes) {
        Ok(b) => b,
        Err(e) => {
            refusals.push(crate::jobj! { "code" => "CENSUS_HOLLOW_CHECKER", "probe" => "battery", "detail" => e });
            return (rows, refusals);
        }
    };
    for (pid, payload, expected) in battery {
        if expected == PROBE_INAPPLICABLE {
            rows.push(crate::jobj! { "probe" => &pid, "observed" => "INAPPLICABLE", "code" => PROBE_INAPPLICABLE });
            continue;
        }
        // a failure to run is a kept row, never a pass
        let got = match (target.entry)(&payload) {
            Ok(codes) => sorted_set(codes),
            Err(e) => vec![format!("EXCEPTION:{e}")],
        };
        rows.push(crate::jobj! { "probe" => &pid, "expected" => &expected, "codes" => got.clone() });
        if !got.contains(&expected) || got.iter().any(|c| !registry.contains(c)) {
            refusals.push(crate::jobj! {
                "code" => "CENSUS_HOLLOW_CHECKER", "probe" => &pid, "expected" => &expected, "observed" => got,
            });
        }
    }
    (rows, refusals)
}

// ---------------------------------------------------------------- census

fn registry_defect(registry: &[String]) -> Option<&'static str> {
    let mut distinct = registry.to_vec();
    distinct.sort();
    distinct.dedup();
    if registry.is_empty() || registry.iter().any(|c| c.is_empty()) || distinct.len() != registry.len() {
        return Some("REFUSAL_CODES must be a non-empty list of distinct non-empty strings");
    }
    None
}

pub fn census_target(target: &Target) -> J {
    let rel = &target.name;
    let mut refusals: Vec<J> = Vec::new();
    let mut out = crate::jobj! { "script" => rel };
    let finish = |mut out: J, refusals: Vec<J>| {
        out.set("refusals", J::Arr(refusals));
        out
    };
    let Some(registry) = &target.registry else {
        refusals.push(crate::jobj! { "code" => "CENSUS_NO_REGISTRY", "script" => rel });
        return finish(out, refusals);
    };
    if let Some(detail) = registry_defect(registry) {
        refusals.push(crate::jobj! { "code" => "CENSUS_REGISTRY_MALFORMED", "script" => rel, "detail" => detail });
        return finish(out, refusals);
    }
    out.set("registry", registry.clone());
    let Some(injections) = &target.injections else {
        refusals.push(crate::jobj! { "code" => "CENSUS_NO_TEST_FILE", "script" => rel });
        return finish(out, refusals);
    };
    if injections.is_empty() {
        refusals.push(crate::jobj! { "code" => "CENSUS_NO_INJECTIONS", "script" => rel });
        return finish(out, refusals);
    }
    let mut covered: Vec<(String, Vec<String>)> = Vec::new();
    let mut inexact: Vec<J> = Vec::new();
    for inj in injections {
        let name = &inj.name;
        let Some(code) = inj.code.as_ref().filter(|c| registry.contains(c)) else {
            refusals.push(crate::jobj! {
                "code" => "CENSUS_UNREGISTERED_CODE", "script" => rel, "injection" => name, "declared" => inj.code.clone(),
            });
            continue;
        };
        let got = match (target.entry)(&inj.payload) {
            Ok(codes) => sorted_set(codes),
            Err(e) => {
                refusals.push(crate::jobj! {
                    "code" => "CENSUS_INJECTION_ERROR", "script" => rel, "injection" => name, "detail" => e,
                });
                continue;
            }
        };
        let only = got.len() == 1 && got[0] == *code;
        if only || (!inj.exact && got.contains(code)) {
            match covered.iter_mut().find(|(c, _)| c == code) {
                Some(slot) => slot.1.push(name.clone()),
                None => covered.push((code.clone(), vec![name.clone()])),
            }
            if !only {
                inexact.push(crate::jobj! { "injection" => name, "code" => code, "observed" => got });
            }
        } else {
            refusals.push(crate::jobj! {
                "code" => "CENSUS_WRONG_REASON", "script" => rel, "injection" => name, "declared" => code, "observed" => got,
            });
        }
    }
    for code in registry {
        if !covered.iter().any(|(c, _)| c == code) {
            refusals.push(crate::jobj! { "code" => "CENSUS_UNCOVERED_CODE", "script" => rel, "uncovered" => code });
        }
    }
    out.set("covered", J::Obj(covered.into_iter().map(|(c, names)| (c, J::from(names))).collect()));
    out.set("inexact", J::Arr(inexact));
    if let Some(probe) = &target.probe {
        let (rows, probe_refusals) = run_battery(target, probe, registry);
        out.set("probe_battery", J::Arr(rows));
        refusals.extend(probe_refusals);
    }
    finish(out, refusals)
}

pub fn run_census(targets: &[Target]) -> J {
    if targets.is_empty() {
        return crate::jobj! {
            "refusals" => J::Arr(vec![crate::jobj! { "code" => "CENSUS_EMPTY_TARGETS" }]),
            "targets" => J::Arr(Vec::new()),
        };
    }
    let rows: Vec<J> = targets.iter().map(census_target).collect();
    let refusals: Vec<J> = rows.iter().flat_map(|r| r["refusals"].as_arr().unwrap_or(&[]).to_vec()).collect();
    crate::jobj! { "refusals" => J::Arr(refusals), "targets" => J::Arr(rows) }
}

/// The distinct refusal codes of a report, sorted.
pub fn codes(report: &J) -> Vec<String> {
    sorted_set(
        report["refusals"].as_arr().unwrap_or(&[]).iter().filter_map(|r| r["code"].as_str().map(String::from)).collect(),
    )
}

// ---------------------------------------------------------------- the census as its own target

/// A toy check: "both" gives A and B; an object with `verified` gives B; anything without a
/// non-empty list under `rows` gives A; otherwise nothing.
pub fn toy_check(payload: &J) -> Vec<String> {
    if payload.as_str() == Some("both") {
        return vec!["A".into(), "B".into()];
    }
    if payload.has("verified") {
        return vec!["B".into()];
    }
    match payload["rows"].as_arr() {
        Some(rows) if !rows.is_empty() => Vec::new(),
        _ => vec!["A".into()],
    }
}

fn good_toy_injections() -> Vec<J> {
    vec![
        crate::jobj! { "code" => "A", "name" => "empty", "payload" => J::Obj(Vec::new()) },
        crate::jobj! { "code" => "B", "name" => "verdict", "payload" => crate::jobj! { "verified" => true } },
    ]
}

/// Build a toy target from a specification and census it; the codes the census refuses with.
///
/// Specification keys, all optional: `no_targets` (true: census an empty target list),
/// `registry` (list of codes, or null for none; default A, B), `injections` (list of
/// {code, name, payload, exact?, raises?}, or null for none at all; default one good
/// injection per code), `probe` (null for no battery; default: the battery runs), `checker`
/// ("toy", "accepts_everything" or "ignores_verdict_with_data"; default "toy").
pub fn toy_census(spec: &J) -> Result<Vec<String>, String> {
    if spec["no_targets"] == J::Bool(true) {
        return Ok(codes(&run_census(&[])));
    }
    let registry = match spec.get("registry") {
        None => Some(vec!["A".to_string(), "B".to_string()]),
        Some(J::Null) => None,
        Some(J::Arr(items)) => Some(items.iter().map(|c| c.as_str().unwrap_or("").to_string()).collect()),
        Some(_) => return Err("registry must be a list or null".into()),
    };
    let injection_rows = match spec.get("injections") {
        None => Some(good_toy_injections()),
        Some(J::Null) => None,
        Some(J::Arr(items)) => Some(items.clone()),
        Some(_) => return Err("injections must be a list or null".into()),
    };
    let injections = injection_rows.map(|rows| {
        rows.iter()
            .enumerate()
            .map(|(i, row)| Injection {
                code: row["code"].as_str().map(String::from),
                name: row["name"].as_str().map(String::from).unwrap_or_else(|| i.to_string()),
                exact: row["exact"] != J::Bool(false),
                payload: if row["raises"] == J::Bool(true) { J::s("__raise__") } else { row["payload"].clone() },
            })
            .collect()
    });
    let checker = spec["checker"].as_str().unwrap_or("toy").to_string();
    let entry: Entry = Box::new(move |payload: &J| {
        if payload.as_str() == Some("__raise__") {
            return Err("boom".to_string());
        }
        Ok(match checker.as_str() {
            "accepts_everything" => Vec::new(),
            // looks at the verdict only when the data are missing
            "ignores_verdict_with_data" if payload["rows"].as_arr().is_some_and(|r| !r.is_empty()) => Vec::new(),
            _ => toy_check(payload),
        })
    });
    let probe = match spec.get("probe") {
        Some(J::Null) => None,
        _ => Some(Probe {
            positive: crate::jobj! { "rows" => vec![1, 2] },
            codes: vec![("empty".into(), "A".into()), ("verdict".into(), "B".into()), ("flags_for_data".into(), "A".into())],
        }),
    };
    let target = Target { name: "check_toy".into(), registry, entry, injections, probe };
    Ok(codes(&run_census(&[target])))
}

/// The census as a target of itself: its registry, `toy_census` as entry point, and one toy
/// specification per code.
pub fn self_target() -> Target {
    let with_extra = |extra: J| {
        let mut rows = good_toy_injections();
        rows.push(extra);
        crate::jobj! { "injections" => J::Arr(rows) }
    };
    let injections = vec![
        Injection::new("CENSUS_EMPTY_TARGETS", "no_targets", crate::jobj! { "no_targets" => true }),
        Injection::new("CENSUS_NO_REGISTRY", "registry_absent", crate::jobj! { "registry" => J::Null }),
        Injection::new("CENSUS_REGISTRY_MALFORMED", "duplicate_code", crate::jobj! { "registry" => vec!["A", "A"] }),
        Injection::new("CENSUS_NO_TEST_FILE", "injections_absent", crate::jobj! { "injections" => J::Null }),
        Injection::new("CENSUS_NO_INJECTIONS", "empty_injections", crate::jobj! { "injections" => J::Arr(Vec::new()) }),
        Injection::new(
            "CENSUS_UNCOVERED_CODE",
            "code_b_uncovered",
            crate::jobj! { "injections" => J::Arr(vec![good_toy_injections().remove(0)]) },
        ),
        Injection::new(
            "CENSUS_UNREGISTERED_CODE",
            "code_c_unregistered",
            with_extra(crate::jobj! { "code" => "C", "name" => "c", "payload" => J::Obj(Vec::new()) }),
        ),
        Injection::new(
            "CENSUS_WRONG_REASON",
            "b_refused_as_a",
            with_extra(crate::jobj! { "code" => "B", "name" => "w", "payload" => J::Obj(Vec::new()) }),
        ),
        Injection::new(
            "CENSUS_INJECTION_ERROR",
            "injection_raises",
            with_extra(crate::jobj! { "code" => "A", "name" => "x", "raises" => true }),
        ),
        Injection::new(
            "CENSUS_HOLLOW_CHECKER",
            "verdict_ignored_when_data_present",
            crate::jobj! { "checker" => "ignores_verdict_with_data" },
        ),
    ];
    Target {
        name: "check_mutation_census".into(),
        registry: Some(REFUSAL_CODES.iter().map(|c| c.to_string()).collect()),
        entry: Box::new(toy_census),
        injections: Some(injections),
        probe: None,
    }
}

/// The targets linked into this program, by name.
pub fn linked_targets() -> Vec<Target> {
    vec![self_target()]
}

fn rs_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for item in rd.flatten() {
        let path = item.path();
        if path.is_dir() {
            rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// Reported, not refused: the check binaries under code/rust/src/checks/*/src/bin named
/// `check_*.rs`, and the source files under code/rust/src/checks/*/src that declare a constant
/// named REFUSAL_CODES. This is a text scan; it does not pair a binary with a registry.
pub fn inventory() -> J {
    let root = repo_root();
    let mut files = Vec::new();
    if let Ok(rd) = std::fs::read_dir(root.join("code/rust/src/checks")) {
        for item in rd.flatten() {
            rs_files(&item.path().join("src"), &mut files);
        }
    }
    let rel = |p: &std::path::Path| {
        p.strip_prefix(&root).unwrap_or(p).components().map(|c| c.as_os_str().to_string_lossy()).collect::<Vec<_>>().join("/")
    };
    let declaration = ["const ", "REFUSAL_CODES"].concat();
    let mut binaries = Vec::new();
    let mut declaring = Vec::new();
    for f in &files {
        let r = rel(f);
        let name = f.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        if r.contains("/src/bin/") && name.starts_with("check_") {
            binaries.push(r.clone());
        }
        if std::fs::read_to_string(f).is_ok_and(|t| t.contains(&declaration)) {
            declaring.push(r);
        }
    }
    binaries.sort();
    declaring.sort();
    crate::jobj! { "check_binaries" => binaries, "declaring_refusal_codes" => declaring }
}

/// `args`: names of linked targets (default: all linked targets). Returns the exit code.
pub fn main(args: &[String]) -> i32 {
    let mut linked = linked_targets();
    let targets: Vec<Target> = if args.is_empty() {
        linked
    } else {
        args.iter()
            .map(|name| match linked.iter().position(|t| t.name == *name) {
                Some(i) => linked.remove(i),
                // a name that is not linked here has no registry this program can read
                None => Target { name: name.clone(), registry: None, entry: Box::new(|_| Ok(Vec::new())), injections: None, probe: None },
            })
            .collect()
    };
    let mut report = run_census(&targets);
    report.set("inventory", inventory());
    report.set("label", "OPERATIONAL");
    report.set("refusal_codes", codes(&report));
    println!("{}", report.dumps(Some(1), true));
    let refused = report["refusals"].as_arr().is_some_and(|r| !r.is_empty());
    println!("{}", if refused { "REFUSED" } else { "PASS" });
    refused as i32
}
