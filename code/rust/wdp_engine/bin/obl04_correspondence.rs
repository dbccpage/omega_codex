//! OBL-04: Rust-to-Lean correspondence for the observation-cost pilot.
//! AuthorityEffect: None. A pass says the Rust solver and verifier agree with the
//! proved Lean model on every member of the declared family; it is not a proof
//! about any instance outside it.
//!
//! ```text
//! obl04_correspondence --lean-package DIR --pin PIN --record OUT [--lake PATH] [--lean-stream FILE]
//! ```
//!
//! Paths are relative to the current directory (the repository root when the
//! evidence gate runs it). The program
//!
//! 1. checks that the vendored and executed `PricedObservation.lean` files match the pin;
//! 2. builds and runs the Lean evaluator `obl04_eval` (unless `--lean-stream` names
//!    a stream that an earlier run wrote, which is for local mutation runs only);
//! 3. enumerates the same families here, independently, and for each instance runs
//!    `observation_cost::solve` and `verify_certificate_json`;
//! 4. writes a deterministic record and exits 0 when every comparison agrees.
//!
//! **Relation.** States `x` of the Lean instance are Rust state `x` (label `s<x>`),
//! instrument `i` is Rust instrument `i` (name `i<i>`), report, question and outcome
//! values are their decimal labels (only label equality is used on either side, A4).
//! A Rust price or value `r` relates to the Lean natural numerator `v` over `den`
//! when `r * den = v`; Rust `None` relates to Lean `inf`. Subset masks use bit `x`
//! for state `x` and bit `i` for instrument `i` on both sides.
//!
//! **Compared, per instance.** The fixed value; every fixed-table row (cost and
//! sufficiency); the adaptive value; every Bellman row (value and chosen
//! measurement, Rust's least-index tie-break against Lean `pick`); that Rust's
//! fixed suite is a sufficient row of Lean's table whose cost is Lean's optimum
//! and is the least such mask (Rust's own tie rule; Lean claims none); that Rust's
//! infeasible pair is the first Lean bad pair, or absent when Lean has none; and
//! that the Rust verifier accepts a certificate built from the Lean rows alone.
use num_bigint::BigInt;
use num_rational::BigRational;
use engine_wdp::observation_cost::{
    rational_text, solve, verify_certificate_json, Instrument, ObservationCertificate,
    ObservationInstance,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;

const RECORD_SCHEMA: &str = "omega.obl04_correspondence_record.v1";
const MAX_REPORTED: usize = 8;

fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// One instance on the Lean side's terms: natural labels and numerators over `den`.
#[derive(Clone)]
struct Spec {
    family: &'static str,
    den: u64,
    report: Vec<u64>,
    question: Vec<u64>,
    /// `rows[i][x]`: outcome of instrument `i` at state `x`.
    rows: Vec<Vec<u64>>,
    prices: Vec<u64>,
    /// Whether the Lean evaluator printed the Bellman table.
    bellman: bool,
}

fn join<T: ToString>(sep: &str, xs: impl IntoIterator<Item = T>) -> String {
    xs.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(sep)
}

impl Spec {
    fn header(&self) -> Vec<String> {
        vec![
            self.family.to_owned(),
            self.report.len().to_string(),
            self.prices.len().to_string(),
            self.den.to_string(),
            join(",", &self.report),
            join(",", &self.question),
            join("/", self.rows.iter().map(|r| join(".", r))),
            join(",", &self.prices),
        ]
    }

    fn instance(&self) -> Result<ObservationInstance, String> {
        let label = |xs: &[u64]| xs.iter().map(u64::to_string).collect::<Vec<_>>();
        let states = (0..self.report.len()).map(|x| format!("s{x}")).collect();
        let instruments = self.rows.iter().zip(&self.prices).enumerate()
            .map(|(i, (row, &c))| Instrument {
                name: format!("i{i}"),
                outcomes: label(row),
                cost: BigRational::new(BigInt::from(c), BigInt::from(self.den)),
            })
            .collect();
        ObservationInstance::new(states, label(&self.report), label(&self.question), instruments)
            .map_err(|e| format!("instance refused: {e}"))
    }
}

/// Restricted growth strings of length `n`, lexicographic (as `Obl04.rgs`).
fn rgs(n: usize) -> Vec<Vec<u64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for s in &out {
            let top = if s.is_empty() { 1 } else { s.iter().copied().max().unwrap_or(0) + 2 };
            for v in 0..top {
                let mut t = s.clone();
                t.push(v);
                next.push(t);
            }
        }
        out = next;
    }
    out
}

/// All `k`-tuples over `vals`, first entry most significant (as `Obl04.tuples`).
fn tuples(vals: &[u64], k: usize) -> Vec<Vec<u64>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    let rest = tuples(vals, k - 1);
    vals.iter().flat_map(|&v| rest.iter().map(move |t| {
        let mut u = vec![v];
        u.extend(t);
        u
    })).collect()
}

/// Family `F` (`max_n = 3`, `den = 1`) or `H` (`max_n = 2`, `den = 2`), in the
/// evaluator's order.
fn family(name: &'static str, max_n: usize, den: u64) -> Vec<Spec> {
    let mut out = Vec::new();
    for n in 0..=max_n {
        for k in 0..=3 {
            let masks: Vec<u64> = (0..(1u64 << n)).collect();
            for p in rgs(n) {
                for q in rgs(n) {
                    for rows in tuples(&masks, k) {
                        for c in tuples(&[1, 2, 3], k) {
                            out.push(Spec {
                                family: name,
                                den,
                                report: p.clone(),
                                question: q.clone(),
                                rows: rows.iter().map(|&m| (0..n).map(|x| (m >> x) & 1).collect()).collect(),
                                prices: c,
                                bellman: true,
                            });
                        }
                    }
                }
            }
        }
    }
    out
}

/// The named witnesses, transcribed from monograph section 14.6 and
/// `minimum_cost_sufficient_observation.md` (not read from the Lean output).
fn witnesses() -> Vec<Spec> {
    let fano_lines: [[u64; 3]; 7] = [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]];
    vec![
        Spec {
            family: "W.fourState",
            den: 1,
            report: vec![0; 4],
            question: vec![0, 1, 2, 3],
            rows: vec![vec![0, 0, 1, 1], vec![0, 1, 0, 0], vec![0, 0, 0, 1]],
            prices: vec![1, 3, 3],
            bellman: true,
        },
        Spec {
            family: "W.submittedInfeasible",
            den: 1,
            report: vec![0; 8],
            question: vec![1, 1, 2, 2, 3, 3, 4, 4],
            rows: vec![
                vec![0, 1, 0, 1, 0, 0, 1, 1],
                vec![0, 0, 1, 1, 0, 0, 0, 0],
                vec![0, 0, 0, 0, 0, 0, 1, 1],
            ],
            prices: vec![1, 3, 3],
            bellman: true,
        },
        Spec {
            family: "W.fano",
            den: 1,
            report: vec![0; 8],
            question: (0..8).map(|x| u64::from(x != 0)).collect(),
            rows: fano_lines.iter()
                .map(|line| (0..8u64).map(|x| u64::from(x != 0 && line.contains(&(x - 1)))).collect())
                .collect(),
            prices: vec![1; 7],
            bellman: false,
        },
    ]
}

/// A Rust value on the Lean side's terms: `r * den` as a natural, or `inf`.
fn scaled(value: Option<&BigRational>, den: u64) -> String {
    match value {
        None => "inf".to_owned(),
        Some(r) => {
            let s = r * BigRational::from_integer(BigInt::from(den));
            if s.is_integer() { s.to_integer().to_string() } else { format!("nonintegral:{}", rational_text(r)) }
        }
    }
}

/// The fields of a Lean line that Rust reproduces from its own certificate.
fn rust_fields(spec: &Spec, cert: &ObservationCertificate) -> Vec<String> {
    let mut fields = spec.header();
    fields.push(scaled(cert.fixed_value.as_ref(), spec.den));
    fields.push(join(",", cert.fixed_table.iter().map(|(_, c, s)|
        format!("{}:{}", scaled(Some(c), spec.den), u8::from(*s)))));
    if spec.bellman {
        fields.push(scaled(cert.adaptive_value.as_ref(), spec.den));
        fields.push(join(",", cert.adaptive_table.iter().map(|(_, v, c)|
            format!("{}:{}", scaled(v.as_ref(), spec.den), c.map_or("-".to_owned(), |i| i.to_string())))));
    } else {
        fields.push("*".to_owned());
        fields.push("*".to_owned());
    }
    fields
}

const FIELD_NAMES: [&str; 13] = [
    "family", "n", "k", "den", "report", "question", "measurements", "prices",
    "fixed_value", "fixed_table", "adaptive_value", "bellman_table", "bad_pairs",
];

/// Parse `v` (a natural numerator over `den`) or `inf` into a Rust value.
fn lean_value(text: &str, den: u64) -> Result<Option<BigRational>, String> {
    if text == "inf" {
        return Ok(None);
    }
    let v: u64 = text.parse().map_err(|_| format!("bad Lean value {text:?}"))?;
    Ok(Some(BigRational::new(BigInt::from(v), BigInt::from(den))))
}

/// A certificate in the Rust schema built from the Lean rows alone, with
/// Rust's documented choice of fixed suite (least mask among the cheapest
/// sufficient rows) and of infeasible pair (the first bad pair).
fn certificate_from_lean(spec: &Spec, inst: &ObservationInstance, lean: &[&str]) -> Result<Value, String> {
    let den = spec.den;
    let opt = |v: Option<BigRational>| v.map_or(Value::Null, |r| Value::from(rational_text(&r)));
    let fixed_value = lean_value(lean[8], den)?;
    let mut fixed_rows = Vec::new();
    let mut suite: Option<(BigRational, u64)> = None;
    for (mask, row) in lean[9].split(',').enumerate() {
        let (cost, bit) = row.split_once(':').ok_or("bad Lean fixed row")?;
        let cost = lean_value(cost, den)?.ok_or("infinite Lean suite cost")?;
        let sufficient = bit == "1";
        if sufficient && suite.as_ref().is_none_or(|(c, _)| &cost < c) {
            suite = Some((cost.clone(), mask as u64));
        }
        fixed_rows.push(json!({"mask": mask, "cost": rational_text(&cost), "sufficient": sufficient}));
    }
    let mut adaptive_rows = Vec::new();
    for (mask, row) in lean[11].split(',').enumerate() {
        let (value, pick) = row.split_once(':').ok_or("bad Lean Bellman row")?;
        let choice = if pick == "-" { Value::Null } else {
            Value::from(pick.parse::<u64>().map_err(|_| "bad Lean pick")?)
        };
        adaptive_rows.push(json!({"mask": mask, "value": opt(lean_value(value, den)?), "choice": choice}));
    }
    let pair = lean[12].split(',').find(|s| !s.is_empty()).map(|s| {
        let (x, y) = s.split_once('-').unwrap_or(("", ""));
        json!([x.parse::<u64>().unwrap_or(u64::MAX), y.parse::<u64>().unwrap_or(u64::MAX)])
    });
    Ok(json!({
        "schema_version": 1,
        "instance_sha256": inst.instance_sha256(),
        "authority_effect": "None",
        "fixed": {"suite_mask": suite.map(|(_, m)| m), "value": opt(fixed_value), "table": fixed_rows},
        "adaptive": {"value": opt(lean_value(lean[10], den)?), "table": adaptive_rows},
        "infeasible_pair": pair.unwrap_or(Value::Null),
    }))
}

/// Every comparison for one instance; an empty list is agreement.
fn compare(spec: &Spec, lean_line: &str) -> Vec<String> {
    let lean: Vec<&str> = lean_line.split(';').collect();
    if lean.len() != FIELD_NAMES.len() {
        return vec![format!("Lean line has {} fields, expected {}", lean.len(), FIELD_NAMES.len())];
    }
    let header = spec.header();
    let mut out: Vec<String> = header.iter().enumerate().filter(|(i, h)| lean[*i] != h.as_str())
        .map(|(i, h)| format!("{}: Lean {:?}, Rust enumeration {:?}", FIELD_NAMES[i], lean[i], h))
        .collect();
    if !out.is_empty() {
        return out; // the two enumerations disagree; nothing else is comparable
    }
    let inst = match spec.instance() {
        Ok(i) => i,
        Err(e) => return vec![e],
    };
    let cert = solve(&inst);
    let rust = rust_fields(spec, &cert);
    for i in header.len()..rust.len() {
        if lean[i] != rust[i] {
            out.push(format!("{}: Lean {:?}, Rust {:?}", FIELD_NAMES[i], lean[i], rust[i]));
        }
    }
    // Rust's fixed suite against the Lean table.
    let rows: Vec<&str> = lean[9].split(',').collect();
    let cheapest = rows.iter().position(|r| r.ends_with(":1") && r.split(':').next() == Some(lean[8]));
    if cert.fixed_suite_mask.map(|m| m as usize) != cheapest {
        out.push(format!("fixed_suite_mask: Rust {:?}, least cheapest sufficient Lean row {cheapest:?}", cert.fixed_suite_mask));
    }
    // Rust's infeasible pair against the Lean bad pairs (T2, T7).
    let first_bad = lean[12].split(',').find(|s| !s.is_empty()).map(str::to_owned);
    let rust_pair = cert.infeasible_pair.map(|(x, y)| format!("{x}-{y}"));
    if rust_pair != first_bad {
        out.push(format!("infeasible_pair: Rust {rust_pair:?}, first Lean bad pair {first_bad:?}"));
    }
    // The Rust verifier on a certificate made from the Lean rows.
    if spec.bellman {
        match certificate_from_lean(spec, &inst, &lean) {
            Err(e) => out.push(format!("lean_certificate: {e}")),
            Ok(c) => {
                let v = verify_certificate_json(&inst, &c);
                if !v.accepted || v.code != "VERIFIED" {
                    out.push(format!("verify(lean rows): {} {}", v.code, v.detail));
                }
            }
        }
    }
    out
}

struct Args {
    package: PathBuf,
    pin: PathBuf,
    record: PathBuf,
    lake: PathBuf,
    stream: Option<PathBuf>,
}

fn parse_args() -> Result<Args, String> {
    let mut it = std::env::args().skip(1);
    let (mut package, mut pin, mut record, mut lake, mut stream) = (None, None, None, PathBuf::from("lake"), None);
    while let Some(a) = it.next() {
        let v = it.next().ok_or(format!("{a} needs a value"))?;
        match a.as_str() {
            "--lean-package" => package = Some(PathBuf::from(v)),
            "--pin" => pin = Some(PathBuf::from(v)),
            "--record" => record = Some(PathBuf::from(v)),
            "--lake" => lake = PathBuf::from(v),
            "--lean-stream" => stream = Some(PathBuf::from(v)),
            _ => return Err(format!("unknown argument {a}")),
        }
    }
    Ok(Args {
        package: package.ok_or("--lean-package is required")?,
        pin: pin.ok_or("--pin is required")?,
        record: record.ok_or("--record is required")?,
        lake,
        stream,
    })
}

/// Every vendored file must have the bytes the pin names. Vendored paths are
/// relative to the current directory (the repository root).
fn check_pin(pin: &Path) -> Result<Value, String> {
    let record: Value = serde_json::from_slice(&std::fs::read(pin).map_err(|e| format!("{}: {e}", pin.display()))?)
        .map_err(|e| format!("pin: {e}"))?;
    let files = record["lean"]["files"].as_array().filter(|f| !f.is_empty()).ok_or("pin names no files")?;
    let mut checked = Vec::new();
    for file in files {
        let rel = file["vendored_as"].as_str().ok_or("pin file names no vendored_as")?;
        let expected = file["sha256"].as_str().ok_or("pin file names no sha256")?;
        let got = sha256_hex(&std::fs::read(rel).map_err(|e| format!("{rel}: {e}"))?);
        if got != expected {
            return Err(format!("VENDORED_SOURCE_CHANGED {rel} has {got}, pin names {expected}"));
        }
        checked.push(json!({"path": file["path"], "vendored_as": rel, "sha256": got}));
    }
    Ok(json!({
        "repository": record["lean"]["repository"],
        "commit": record["lean"]["commit"],
        "files": checked,
    }))
}

fn evaluator_sources(package: &Path, pin: &Value) -> Result<BTreeMap<String, String>, String> {
    let files = pin["files"].as_array().ok_or("pin names no files")?;
    let mut models = files.iter().filter(|row| {
        row["path"]
            .as_str()
            .and_then(|path| Path::new(path).file_name())
            .is_some_and(|name| name == "PricedObservation.lean")
    });
    let model = models.next().ok_or("pin names no PricedObservation.lean")?;
    if models.next().is_some() {
        return Err("pin names more than one PricedObservation.lean".into());
    }
    let mut hashes = BTreeMap::new();
    let mut names = vec!["PricedObservation.lean", "Obl04Eval.lean", "lean-toolchain"];
    names.extend(
        ["lakefile.toml", "lakefile.lean", "lake-manifest.json"]
            .into_iter()
            .filter(|name| package.join(name).is_file()),
    );
    for name in names {
        let path = package.join(name);
        let data = std::fs::read(&path).map_err(|err| format!("{}: {err}", path.display()))?;
        hashes.insert(name.to_owned(), sha256_hex(&data));
    }
    if model["sha256"].as_str() != hashes.get("PricedObservation.lean").map(String::as_str) {
        return Err("LEAN_PACKAGE_SOURCE_CHANGED: package model differs from the pin".into());
    }
    Ok(hashes)
}

fn run_lean(args: &Args) -> Result<PathBuf, String> {
    let build = Command::new(&args.lake).args(["build", "obl04_eval"]).current_dir(&args.package)
        .output().map_err(|e| format!("lake: {e}"))?;
    if !build.status.success() {
        return Err(format!("LEAN_EVALUATOR_BUILD_FAILED {}: {}", build.status,
            String::from_utf8_lossy(&build.stdout).lines().last().unwrap_or("")));
    }
    let out = std::env::temp_dir().join(format!("obl04_lean_stream_{}.txt", std::process::id()));
    let exe = args.package.join(".lake").join("build").join("bin")
        .join(if cfg!(windows) { "obl04_eval.exe" } else { "obl04_eval" });
    let status = Command::new(&exe).arg(&out).status().map_err(|e| format!("{}: {e}", exe.display()))?;
    if !status.success() {
        return Err(format!("LEAN_EVALUATOR_FAILED {status}"));
    }
    Ok(out)
}

fn decode_stream(bytes: &[u8]) -> Result<Vec<String>, String> {
    BufReader::new(bytes).lines().collect::<std::io::Result<Vec<_>>>()
        .map_err(|error| format!("LEAN_STREAM_INVALID: {error}"))
}

fn main() {
    let args = parse_args().unwrap_or_else(|e| {
        eprintln!("obl04_correspondence: {e}");
        eprintln!("usage: obl04_correspondence --lean-package DIR --pin PIN --record OUT [--lake PATH] [--lean-stream FILE]");
        std::process::exit(2)
    });
    let fail = |why: String| -> ! {
        eprintln!("obl04_correspondence: {why}");
        std::process::exit(1)
    };
    let source = check_pin(&args.pin).unwrap_or_else(|e| fail(e));
    let (stream, executed_sources) = match &args.stream {
        Some(s) => (s.clone(), None),
        None => {
            let before = evaluator_sources(&args.package, &source).unwrap_or_else(|e| fail(e));
            let stream = run_lean(&args).unwrap_or_else(|e| fail(e));
            let after = evaluator_sources(&args.package, &source).unwrap_or_else(|e| fail(e));
            if before != after {
                fail("LEAN_PACKAGE_SOURCE_CHANGED: evaluator inputs changed during the run".into());
            }
            (stream, Some(before))
        }
    };
    let ran_lean = executed_sources.is_some();
    let bytes = std::fs::read(&stream).unwrap_or_else(|e| fail(format!("{}: {e}", stream.display())));
    let stream_sha = sha256_hex(&bytes);
    let lines = decode_stream(&bytes).unwrap_or_else(|error| fail(error));
    if ran_lean {
        let _ = std::fs::remove_file(&stream);
    }
    let mut specs = family("F", 3, 1);
    specs.extend(family("H", 2, 2));
    specs.extend(witnesses());
    let mut counts: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
    let mut mismatches = Vec::new();
    let mut disagreeing = 0u64;
    for (index, spec) in specs.iter().enumerate() {
        let key = if spec.family.starts_with("W.") { spec.family } else { &spec.family[..1] };
        let entry = counts.entry(key).or_insert((0, 0));
        entry.0 += 1;
        let found = match lines.get(index) {
            Some(line) => compare(spec, line),
            None => vec!["Lean stream ended early".to_owned()],
        };
        if found.is_empty() {
            entry.1 += 1;
        } else {
            disagreeing += 1;
            if mismatches.len() < MAX_REPORTED {
                mismatches.push(json!({"index": index, "instance": spec.header().join(";"), "differences": found}));
            }
        }
    }
    let extra = lines.len().saturating_sub(specs.len()) as u64;
    let passed = disagreeing == 0 && extra == 0;
    let families: Vec<Value> = counts.iter().map(|(k, (n, ok))| json!({"family": k, "instances": n, "agree": ok})).collect();
    let record = json!({
        "schema": RECORD_SCHEMA,
        "authority_effect": "None",
        "ticket": "OBL-04",
        "operation": "observation-cost/solve and observation-cost/verify",
        "lean_source": source,
        "executed_evaluator_sources_sha256": executed_sources,
        "relation": "states, instruments and labels by index (labels s<x>, i<i>, decimal values; only label equality is used, A4); a Rust BigRational r relates to the Lean numerator v over den when r * den = v; Rust None relates to Lean inf; masks use bit x for state x and bit i for instrument i",
        "method": "the Lean evaluator obl04_eval (compiled; trusts the Lean compiler) prints the proved model's fixedOpt, cost/sufficientB rows, V/pick rows, adaptiveOpt and separators-empty bad pairs for every member of each family; this program enumerates the same families independently, runs observation_cost::solve and compares every field, checks Rust's fixed-suite and infeasible-pair choices against the Lean rows, and runs verify_certificate_json on a certificate built from the Lean rows",
        "families_declared": {
            "F": "n <= 3 states, k <= 3 instruments, binary outcomes (every 2^n row per instrument), prices in {1,2,3}, den 1, report and question over all equality patterns (restricted growth strings)",
            "H": "as F with n <= 2 and den 2 (prices 1/2, 1, 3/2): the T0 scaling relation",
            "W.fourState": "section 14.6 four-state instance, full tables",
            "W.submittedInfeasible": "COST-E01 submitted table, full tables",
            "W.fano": "COST-P03 Fano covering instance, fixed table only; its Bellman table is not evaluated"
        },
        "families": families,
        "lean_stream_sha256": stream_sha,
        "lean_stream_origin": if ran_lean { "EXECUTED_LEAN" } else { "SUPPLIED_DIAGNOSTIC" },
        "lean_stream_lines": lines.len(),
        "lean_stream_extra_lines": extra,
        "disagreeing_instances": disagreeing,
        "first_mismatches": mismatches,
        "result": if passed { "PASSED" } else { "FAILED" },
        "claim_limits": "agreement on the declared families only; outside them there is bounded test evidence, not proof; the verifier check shows it accepts the proved model's rows, not that it rejects every wrong certificate",
    });
    let mut text = serde_json::to_string_pretty(&record).unwrap_or_default();
    text.push('\n');
    if let Err(e) = std::fs::write(&args.record, text) {
        fail(format!("{}: {e}", args.record.display()));
    }
    println!("obl04_correspondence: {} ({} instances, {disagreeing} disagree)", record["result"].as_str().unwrap_or("?"), specs.len());
    if !passed {
        std::process::exit(1);
    }
}

#[cfg(test)]
mod stream_tests {
    use super::{decode_stream, evaluator_sources, json, sha256_hex};
    use std::fs;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn executed_model_must_match_the_pin() {
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        let package = std::env::temp_dir().join(format!("obl04_pin_{}_{stamp}", std::process::id()));
        fs::create_dir(&package).unwrap();
        fs::write(package.join("PricedObservation.lean"), b"model").unwrap();
        fs::write(package.join("Obl04Eval.lean"), b"evaluator").unwrap();
        fs::write(package.join("lean-toolchain"), b"toolchain").unwrap();
        let source = json!({"files": [{
            "path": "fm/lean/Math/InformationTheory/PricedObservation.lean",
            "sha256": sha256_hex(b"model")
        }]});
        let matching = evaluator_sources(&package, &source);
        fs::write(package.join("PricedObservation.lean"), b"other model").unwrap();
        let substituted = evaluator_sources(&package, &source);
        for name in ["PricedObservation.lean", "Obl04Eval.lean", "lean-toolchain"] {
            fs::remove_file(package.join(name)).unwrap();
        }
        fs::remove_dir(package).unwrap();
        assert_eq!(matching.unwrap()["Obl04Eval.lean"], sha256_hex(b"evaluator"));
        assert!(substituted.unwrap_err().starts_with("LEAN_PACKAGE_SOURCE_CHANGED:"));
    }

    #[test]
    fn complete_stream_retains_every_line() {
        assert_eq!(decode_stream(b"first\nsecond\n").unwrap(), vec!["first", "second"]);
    }

    #[test]
    fn malformed_trailing_bytes_are_not_silently_discarded() {
        let error = decode_stream(b"complete valid prefix\n\xff\n").unwrap_err();
        assert!(error.starts_with("LEAN_STREAM_INVALID:"), "{error}");
    }
}
