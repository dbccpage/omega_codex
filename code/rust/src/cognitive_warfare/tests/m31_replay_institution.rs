#![forbid(unsafe_code)]

use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const DOC: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../dag/derivations/cw_migration/der_10582_replay_institution.md"
));
const BASE: &str = "dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay";
const FILES: [&str; 3] = ["manuscript.md", "positive.json", "negative.json"];

#[derive(Clone, Copy, Debug)]
struct Pin {
    len: usize,
    sha: &'static str,
}
type Pins = BTreeMap<String, [Pin; 3]>;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").join(BASE)
}

fn expected_dirs() -> BTreeSet<String> {
    let mut s = BTreeSet::new();
    for side in ["N", "U"] {
        for i in 1..=15 {
            assert!(s.insert(format!("{side}-INS-{i:02}")));
        }
    }
    s
}

fn pin(cell: &'static str) -> Pin {
    let mut w = cell.split_whitespace();
    let len = w.next().expect("byte length").parse::<usize>().unwrap();
    let sha = w.next().expect("digest");
    assert!(len > 0 && w.next().is_none());
    assert_eq!(sha.len(), 64);
    assert!(sha.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)));
    Pin { len, sha }
}

fn pins() -> Pins {
    let body = DOC.split_once("<!-- M31-PINS-BEGIN -->").unwrap().1
        .split_once("<!-- M31-PINS-END -->").unwrap().0;
    let mut lines = body.trim().lines().map(str::trim);
    assert_eq!(lines.next(), Some("| attempt | manuscript.md | positive.json | negative.json |"));
    assert_eq!(lines.next(), Some("|---|---|---|---|"));
    let mut m = Pins::new();
    for l in lines {
        let c: Vec<_> = l.strip_prefix('|').unwrap().strip_suffix('|').unwrap()
            .split('|').map(str::trim).collect();
        assert_eq!(c.len(), 4, "{l}");
        assert!(m.insert(c[0].to_owned(), [pin(c[1]), pin(c[2]), pin(c[3])]).is_none(),
                "duplicate attempt: {}", c[0]);
    }
    assert_eq!(m.keys().cloned().collect::<BTreeSet<_>>(), expected_dirs());
    m
}

fn identity(raw: &[u8], p: Pin) -> Result<(), &'static str> {
    if raw.len() != p.len { return Err("length"); }
    if format!("{:x}", Sha256::digest(raw)) != p.sha { return Err("digest"); }
    Ok(())
}

fn checked_bytes(id: &str, i: usize, p: Pin) -> Vec<u8> {
    let path = root().join(id).join(FILES[i]);
    assert!(fs::symlink_metadata(&path).unwrap().file_type().is_file(),
            "not a regular file: {}", path.display());
    let raw = fs::read(&path).unwrap();
    identity(&raw, p).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    raw
}

fn manuscript(raw: &[u8]) -> Result<&str, &'static str> {
    let s = std::str::from_utf8(raw).map_err(|_| "utf8")?;
    if !s.starts_with("Claim: ") { return Err("claim"); }
    for marker in ["Admitted evidence:", "Interpretation:", "Confidence:", "Authority"] {
        if !s.contains(marker) { return Err(marker); }
    }
    Ok(s)
}

fn record(raw: &[u8], role: &str) -> Result<Value, &'static str> {
    let v: Value = serde_json::from_slice(raw).map_err(|_| "json")?;
    if v.get("role").and_then(Value::as_str) != Some(role) { return Err("role"); }
    if v.get("mechanism").and_then(Value::as_str).unwrap_or("").trim().is_empty() {
        return Err("mechanism");
    }
    Ok(v)
}

#[test]
fn exact_tree_and_bytes() {
    let m = pins();
    let mut dirs = BTreeSet::new();
    // Other replay families share this parent and are not INS inputs.
    for entry in fs::read_dir(root()).unwrap() {
        let e = entry.unwrap();
        let name = e.file_name().into_string().unwrap();
        if name.starts_with("N-INS") || name.starts_with("U-INS") {
            assert!(e.file_type().unwrap().is_dir(), "{name}: not a regular directory");
            assert!(dirs.insert(name));
        }
    }
    assert_eq!(dirs, expected_dirs());

    let names: BTreeSet<_> = FILES.iter().map(|f| f.to_string()).collect();
    let mut counts = [0usize; 3];
    for (id, row) in &m {
        let mut seen = BTreeSet::new();
        for entry in fs::read_dir(root().join(id)).unwrap() {
            let e = entry.unwrap();
            assert!(e.file_type().unwrap().is_file(), "{id}: non-regular entry");
            assert!(seen.insert(e.file_name().into_string().unwrap()));
        }
        assert_eq!(seen, names, "{id}");
        for i in 0..3 {
            let raw = checked_bytes(id, i, row[i]);
            if i == 0 {
                manuscript(&raw).unwrap_or_else(|e| panic!("{id}/{}: {e}", FILES[i]));
            } else {
                record(&raw, if i == 1 { "positive" } else { "negative" })
                    .unwrap_or_else(|e| panic!("{id}/{}: {e}", FILES[i]));
            }
            counts[i] += 1;
        }
    }
    assert_eq!(counts, [30, 30, 30]);
}

#[test]
fn edition_binary_source_boundary() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/bin/replay_observer_context.rs");
    let source = fs::read_to_string(p).unwrap();
    assert!(!source.trim().is_empty());
    assert!(!source.replace('\\', "/").contains("attempts/replay"));
    // A source-text guard, not a transitive I/O analysis. Do not invoke the binary.
}

struct Case {
    text: String,
    pair: [Value; 2],
}

fn case(m: &Pins, id: &str) -> Case {
    let p = m[id];
    let raw = checked_bytes(id, 0, p[0]);
    let text = manuscript(&raw).unwrap().split_whitespace().collect::<Vec<_>>()
        .join(" ").to_ascii_lowercase();
    Case {
        text,
        pair: [
            record(&checked_bytes(id, 1, p[1]), "positive").unwrap(),
            record(&checked_bytes(id, 2, p[2]), "negative").unwrap(),
        ],
    }
}

// Narrow parsers for quantities in these byte-pinned manuscripts.
fn nat(s: &str) -> usize {
    match s {
        "two" => 2, "three" => 3, "five" => 5, "sixteen" => 16,
        _ => s.parse().unwrap_or_else(|_| panic!("not a count: {s}")),
    }
}
fn before(s: &str, anchor: &str) -> usize {
    let left = s.split_once(anchor).unwrap_or_else(|| panic!("missing: {anchor}")).0;
    nat(left.split_whitespace().last().unwrap())
}
fn after(s: &str, anchor: &str) -> usize {
    let right = s.split_once(anchor).unwrap_or_else(|| panic!("missing: {anchor}")).1;
    nat(right.split(|c: char| !c.is_ascii_alphanumeric()).find(|w| !w.is_empty()).unwrap())
}

type Voice = [bool; 2];
const TRACK: Voice = [false, true];
fn sensitive(v: Voice) -> bool { v[0] != v[1] }
fn warranted(v: Voice, t: bool) -> bool { v[t as usize] == t && sensitive(v) }

fn vote(vs: &[Voice], t: bool) -> Option<bool> {
    let ones = vs.iter().filter(|v| v[t as usize]).count();
    match ones.cmp(&(vs.len() - ones)) {
        Ordering::Less => Some(false),
        Ordering::Greater => Some(true),
        Ordering::Equal => None,
    }
}

fn field<'a>(o: &'a Map<String, Value>, keys: &[&str]) -> Option<&'a Value> {
    keys.iter().find_map(|k| o.get(*k))
}
fn bit(v: &Value) -> Option<bool> {
    match v {
        Value::Bool(b) => Some(*b),
        _ => match v.as_u64() {
            Some(0) => Some(false), Some(1) => Some(true), _ => None,
        },
    }
}

// Most-significant position first; the same convention applies to all three words.
fn word(v: &Value, n: usize) -> usize {
    if let Some(a) = v.as_array() {
        assert_eq!(a.len(), n, "bit-vector width: {v}");
        return a.iter().fold(0, |w, x| (w << 1) | bit(x).expect("bit") as usize);
    }
    if let Some(s) = v.as_str() {
        assert_eq!(s.len(), n, "bit-string width");
        assert!(s.bytes().all(|b| b == b'0' || b == b'1'));
        return usize::from_str_radix(s, 2).unwrap();
    }
    let w = usize::try_from(v.as_u64().expect("nonnegative bit word")).unwrap();
    assert!(w < 1usize << n);
    w
}

// Do not turn absent sensitivity into either true or false.
fn n01_rows<'a>(v: &'a Value, inherited: Option<&'a Value>, n: usize,
                rows: &mut Vec<(usize, usize, usize)>) {
    match v {
        Value::Object(o) => {
            let t = field(o, &["target", "target_bits", "tar"]).or(inherited);
            let r = field(o, &["report", "report_bits", "rep"]);
            let s = field(o, &["sensitivity", "sensitive", "sensitivity_flags",
                               "sensitivity_bits", "sensitive_bits", "sensitivity_mask", "sen"]);
            if let (Some(r), Some(s)) = (r, s) {
                rows.push((word(t.expect("N-INS-01 target"), n), word(r, n), word(s, n)));
            }
            for x in o.values() { n01_rows(x, t, n, rows); }
        }
        Value::Array(a) => for x in a { n01_rows(x, inherited, n, rows); },
        _ => {}
    }
}

fn warrants_word(n: usize, t: usize, r: usize, mask: usize) -> usize {
    let mut result = 0;
    for i in 0..n {
        let actual = ((t >> i) & 1) != 0;
        let observed = ((r >> i) & 1) != 0;
        let other = (((r ^ mask) >> i) & 1) != 0;
        let mut table = [observed; 2];
        table[(!actual) as usize] = other;
        if warranted(table, actual) { result |= 1usize << i; }
    }
    result
}

#[test]
fn n01_two_bit_counterfactuals() {
    let c = case(&pins(), "N-INS-01");
    let n = before(&c.text, "-bit report and sensitivity combinations");
    assert_eq!(n, 2);
    let size = 1usize << n;
    let all = size - 1;
    assert_eq!(size * size, after(&c.text, "script sweeps all "));
    let mut truth_only_counterexample = false;
    for v in &c.pair {
        let mut rows = Vec::new();
        n01_rows(v, None, n, &mut rows);
        assert!(!rows.is_empty(), "N-INS-01 needs a target/report/sensitivity projection: {v}");
        for (t, r, mask) in rows {
            let correct = (!(r ^ t)) & all;
            assert_eq!(warrants_word(n, t, r, mask), correct & mask);
            truth_only_counterexample |= (correct & !mask) != 0;
        }
    }
    assert!(truth_only_counterexample, "no correct indifferent bit in record pair");
    for t in 0..size {
        for r in 0..size {
            for mask in 0..size {
                assert_eq!(warrants_word(n, t, r, mask), (!(r ^ t)) & mask & all);
            }
        }
        assert_eq!(warrants_word(n, t, t, 0), 0);
        assert_eq!(warrants_word(n, t, t, all), all);
    }
}

fn u01_rows<'a>(v: &'a Value, inherited: Option<&'a Value>, rows: &mut Vec<(bool, bool)>) {
    match v {
        Value::Object(o) => {
            let t = field(o, &["target", "target_bits"]).or(inherited);
            if let Some(f) = o.get("would_issue_same_report") {
                let r = field(o, &["report", "report_bits"]).expect("U-INS-01 report");
                let t = t.expect("U-INS-01 target");
                assert!(!r.is_null() && !t.is_null());
                rows.push((r == t, bit(f).expect("would_issue_same_report bit")));
            }
            for x in o.values() { u01_rows(x, t, rows); }
        }
        Value::Array(a) => for x in a { u01_rows(x, inherited, rows); },
        _ => {}
    }
}

#[test]
fn u01_equal_reports_different_warrant() {
    let c = case(&pins(), "U-INS-01");
    let n = before(&c.text, " voices all report the target");
    let mut categories = BTreeSet::new();
    for (i, v) in c.pair.iter().enumerate() {
        let mut rows = Vec::new();
        u01_rows(v, None, &mut rows);
        assert!(!rows.is_empty(), "U-INS-01 needs explicit voice flags: {v}");
        if i == 0 {
            assert_eq!(rows.len(), n);
            assert!(rows.iter().all(|r| r.0));
        }
        for (correct, same) in rows {
            // Encode "matches the target" as true in the current world.
            let table = [if same { correct } else { !correct }, correct];
            let w = warranted(table, true);
            assert_eq!(w, correct && !same);
            categories.insert((correct, same, w));
        }
    }
    assert!(categories.contains(&(true, true, false)));
    assert!(categories.contains(&(true, false, true)));
}

#[test]
fn n03_tracking_majority_not_labels() {
    let c = case(&pins(), "N-INS-03");
    let h = before(&c.text, " honest voices among ");
    let n = after(&c.text, " honest voices among ");
    assert_eq!((h, n), (3, 5));
    let mut good_profiles = 0;
    let mut misleading_profiles = 0;
    for code in 0..(1usize << (2 * n)) {
        let vs: Vec<Voice> = (0..n).map(|i| {
            let pair = (code >> (2 * i)) & 3;
            [pair & 1 != 0, pair & 2 != 0]
        }).collect();
        let honest = vs.iter().filter(|&&v| v == TRACK).count();
        if honest >= h {
            good_profiles += 1;
            for t in [false, true] { assert_eq!(vote(&vs, t), Some(t)); }
        }
        // Unanimous and right at zero; strictly wrong at one despite a tracker.
        if honest > 0 && vs.iter().all(|v| !v[0]) && vote(&vs, true) == Some(false) {
            misleading_profiles += 1;
            assert!(honest < h);
        }
    }
    assert_eq!(good_profiles, 106); // 10*9 + 5*3 + 1
    assert!(misleading_profiles > 0);
}

#[test]
fn u15_fixed_echo_sweep() {
    let c = case(&pins(), "U-INS-15");
    let base = before(&c.text, " truth-sensitive voices plus injected voices");
    let sweep = c.text.split_once("sweeping ").unwrap().1.split_once(" injections").unwrap().0;
    let (lo, hi) = sweep.split_once(" to ").unwrap();
    let (lo, hi, first_failure) = (nat(lo), nat(hi), after(&c.text, "it fails from "));
    assert_eq!((base, lo, hi, first_failure), (5, 0, 10, 5));
    for fixed in [false, true] {
        let mut failures = Vec::new();
        for k in lo..=hi {
            let mut vs = vec![TRACK; base];
            vs.extend(std::iter::repeat([fixed; 2]).take(k));
            let s = vs.iter().filter(|&&v| sensitive(v)).count();
            assert_eq!(s, base);
            let recovers_both = [false, true].iter().all(|&t| vote(&vs, t) == Some(t));
            assert_eq!(recovers_both, s > vs.len() - s);
            if !recovers_both { failures.push(k); }
            if k == base { assert_eq!(vote(&vs, !fixed), None); }
            if k > base { assert_eq!(vote(&vs, !fixed), Some(fixed)); }
        }
        assert_eq!(failures, (first_failure..=hi).collect::<Vec<_>>());
    }
}

fn due(covers: bool, higher: bool, decl: Option<usize>, at: usize) -> bool {
    higher || (covers && decl.is_some_and(|d| d <= at))
}

#[test]
fn u11_event_clock_not_review_clock() {
    let c = case(&pins(), "U-INS-11");
    let event = after(&c.text, "indifferent voice at t=");
    let decl = after(&c.text, "obligation declared at t=");
    let review = after(&c.text, "review at t=");
    assert!(c.text.contains("no governing override"));
    assert_eq!((event, decl, review), (0, 1, 2));
    assert!(!due(true, false, Some(decl), event));
    assert!(due(true, false, Some(decl), review)); // wrong clock would charge it
    assert!(due(true, false, Some(event), event));
    assert!(due(true, true, Some(decl), event));
    assert!(!due(false, false, Some(event), event));
    assert!(!due(true, false, None, review));
}

#[test]
fn truncation_and_equal_length_corruption() {
    let p = pins()["N-INS-01"][0];
    let mut b = checked_bytes("N-INS-01", 0, p);
    assert_eq!(identity(&b[..b.len()-1], p), Err("length"));
    b[0] ^= 1;
    assert_eq!(identity(&b, p), Err("digest"));
}

#[test]
fn swapped_roles_and_removed_mechanism() {
    let row = pins()["N-INS-01"];
    let pos = checked_bytes("N-INS-01", 1, row[1]);
    let neg = checked_bytes("N-INS-01", 2, row[2]);
    let mut v = record(&pos, "positive").unwrap();
    record(&neg, "negative").unwrap();
    // Invoke the record validator directly: a hash failure cannot mask these controls.
    assert_eq!(record(&neg, "positive").unwrap_err(), "role");
    assert_eq!(record(&pos, "negative").unwrap_err(), "role");
    assert!(v.as_object_mut().unwrap().remove("mechanism").is_some());
    let mutated = serde_json::to_vec(&v).unwrap();
    assert_eq!(record(&mutated, "positive").unwrap_err(), "mechanism");
}
