#![forbid(unsafe_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const NOTE: &str =
    include_str!("../../../../../dag/derivations/cw_migration/der_10581_replay_observer_context.md");
const EDITION_SOURCE: &str = include_str!("../src/bin/replay_observer_context.rs");
const TREE: &str =
    "dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay";
const FILES: [&str; 3] = ["manuscript.md", "positive.json", "negative.json"];
type Pin = (usize, &'static str);

fn tree() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").join(TREE)
}

fn expected_dirs() -> BTreeSet<String> {
    let mut ids = BTreeSet::new();
    for series in ["N", "U"] {
        for i in 1..=15 {
            ids.insert(format!("{series}-OBS-{i:02}"));
        }
    }
    ids
}

fn parse_pin(s: &'static str) -> Pin {
    let (n, h) = s.split_once(':').expect("bytes:sha256");
    assert_eq!(h.len(), 64, "bad digest width: {s}");
    assert!(h.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)));
    let n = n.parse::<usize>().expect("decimal byte length");
    assert!(n > 0);
    (n, h)
}

fn pins() -> BTreeMap<&'static str, [Pin; 3]> {
    let (_, tail) = NOTE.split_once("<!-- m30:pins -->").expect("pin table start");
    let (table, _) = tail.split_once("<!-- /m30:pins -->").expect("pin table end");
    let mut rows = table.trim().lines();
    assert_eq!(
        rows.next(),
        Some("| Attempt | manuscript.md | positive.json | negative.json |")
    );
    assert_eq!(rows.next(), Some("|---|---|---|---|"));
    let mut map = BTreeMap::new();
    for row in rows {
        let row = row.strip_prefix('|').and_then(|r| r.strip_suffix('|')).unwrap();
        let cells: Vec<_> = row.split('|').map(str::trim).collect();
        let [dir, m, p, n]: [&str; 4] = cells.try_into().expect("four cells");
        assert!(
            map.insert(dir, [parse_pin(m), parse_pin(p), parse_pin(n)]).is_none(),
            "duplicate pin row: {dir}"
        );
    }
    assert_eq!(
        map.keys().map(|s| (*s).to_owned()).collect::<BTreeSet<_>>(),
        expected_dirs()
    );
    map
}

fn check_bytes(bytes: &[u8], (len, hash): Pin) -> Result<(), &'static str> {
    if bytes.len() != len {
        return Err("length");
    }
    if format!("{:x}", Sha256::digest(bytes)) != hash {
        return Err("digest");
    }
    Ok(())
}

fn load(dir: &str, i: usize, pin: Pin) -> Vec<u8> {
    let path = tree().join(dir).join(FILES[i]);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert_eq!(check_bytes(&bytes, pin), Ok(()), "{}", path.display());
    bytes
}

fn envelope(dir: &str, role: &str, v: &Value) -> Result<(), &'static str> {
    let obj = v.as_object().ok_or("object")?;
    if obj.get("role").and_then(Value::as_str) != Some(role) {
        return Err("role");
    }
    let exceptional = dir == "N-OBS-07" && role == "negative";
    if exceptional && obj.contains_key("mechanism") {
        return Err("unexpected mechanism");
    }
    let key = if exceptional { "mutation" } else { "mechanism" };
    if !obj.get(key).and_then(Value::as_str).is_some_and(|s| !s.trim().is_empty()) {
        return Err(key);
    }
    Ok(())
}

fn record(dir: &str, role: &str, bytes: &[u8]) -> Value {
    let v: Value = serde_json::from_slice(bytes)
        .unwrap_or_else(|e| panic!("{dir}/{role}.json: {e}"));
    assert_eq!(envelope(dir, role, &v), Ok(()), "{dir}/{role}.json");
    v
}

fn fixture(dir: &str, role: &str) -> Value {
    let i = match role {
        "positive" => 1,
        "negative" => 2,
        _ => panic!("unknown role"),
    };
    record(dir, role, &load(dir, i, pins()[dir][i]))
}

#[test]
fn inventory_and_all_ninety_destination_pins() {
    // Other families also live under TREE. Check the OBS partition only.
    let mut dirs = BTreeSet::new();
    for entry in fs::read_dir(tree()).expect("replay tree") {
        let entry = entry.unwrap();
        let name = entry.file_name().into_string().expect("UTF-8 entry name");
        if name.starts_with("N-OBS-") || name.starts_with("U-OBS-") {
            assert!(entry.file_type().unwrap().is_dir(), "{name}: not a directory");
            assert!(dirs.insert(name));
        }
    }
    assert_eq!(dirs, expected_dirs());

    let names: BTreeSet<_> = FILES.iter().map(|s| (*s).to_owned()).collect();
    let mut counts = [0usize; 3];
    for (dir, row) in pins() {
        let mut found = BTreeSet::new();
        for entry in fs::read_dir(tree().join(dir)).unwrap() {
            let entry = entry.unwrap();
            assert!(entry.file_type().unwrap().is_file(), "{dir}: non-regular entry");
            assert!(found.insert(entry.file_name().into_string().unwrap()));
        }
        assert_eq!(found, names, "{dir}: directory membership");
        for (i, pin) in row.iter().copied().enumerate() {
            let bytes = load(dir, i, pin);
            match i {
                0 => {
                    let m = std::str::from_utf8(&bytes).expect("UTF-8 manuscript");
                    assert!(m.starts_with("Claim: "), "{dir}: opening");
                    for label in ["Admitted evidence:", "Interpretation:"] {
                        assert!(m.contains(label), "{dir}: missing {label}");
                    }
                }
                1 => { record(dir, "positive", &bytes); }
                2 => { record(dir, "negative", &bytes); }
                _ => unreachable!(),
            }
            counts[i] += 1;
        }
    }
    assert_eq!(counts, [30, 30, 30]);
    assert_eq!(counts.iter().sum::<usize>(), 90);
}

#[test]
fn edition_source_is_not_the_m30_reader() {
    assert!(EDITION_SOURCE.contains("check_fixture_roles"));
    assert!(EDITION_SOURCE.contains("EDITIONS"));
    assert!(!EDITION_SOURCE.replace('\\', "/").contains("attempts/replay"));
}

// N-01: a keyed report map has its domain in its keys; a report vector
// has its domain in its row indices. Compare outputs, not mechanism text.
fn report_column(j: &Value) -> Vec<&Value> {
    let q = ["Q", "report_map", "report_map_Q", "Q_map", "q_map", "q", "report"]
        .iter()
        .find_map(|k| j.get(*k))
        .unwrap_or_else(|| panic!("N-01: missing report map; fields: {:?}", j.as_object().unwrap().keys()));
    let values: Vec<_> = match q {
        Value::Object(m) => m.values().collect(),
        Value::Array(a) => a.iter().map(|row| row.get("report").unwrap_or(row)).collect(),
        _ => panic!("N-01: report map is not a table"),
    };
    assert!(values.len() >= 2 && values.iter().all(|r| !r.is_null()));
    if let Some(carrier) = j.get("carrier").and_then(Value::as_array) {
        assert_eq!(carrier.len(), values.len(), "N-01: incomplete table");
        for (i, w) in carrier.iter().enumerate() {
            assert!(!carrier[..i].contains(w), "N-01: duplicate world");
            if let Some(m) = q.as_object() {
                let key = match w {
                    Value::String(s) => s.clone(),
                    Value::Number(n) => n.to_string(),
                    _ => panic!("N-01: unsupported world key {w}"),
                };
                assert!(m.contains_key(&key), "N-01: no row for {key}");
            }
        }
    }
    values
}

fn collision(q: &[&Value]) -> Option<(usize, usize)> {
    for j in 0..q.len() {
        if let Some(i) = q[..j].iter().position(|r| *r == q[j]) {
            return Some((i, j));
        }
    }
    None
}

#[test]
fn n01_collision_and_injective_control() {
    let positive = fixture("N-OBS-01", "positive");
    let negative = fixture("N-OBS-01", "negative");
    let q = report_column(&positive);
    let (x, y) = collision(&q).expect("positive Q must merge two worlds");
    let flat = |w: usize| (q[w], x);
    let split = |w: usize| (q[w], w);
    assert!((0..q.len()).all(|w| flat(w).0 == split(w).0));
    assert_eq!(flat(x), flat(y));
    assert_ne!(split(x), split(y));
    assert_eq!(collision(&report_column(&negative)), None);
}

// U-01: project (case, time, field). A shared pre-state is allowed;
// a missing post-state is never filled from the pre-state. Support keyed
// contexts and tagged rows, and both nested and joined coordinate names.
// No result, expectation, or evidence_set_change flag is an input.
type Fields<'a> = BTreeMap<String, Vec<&'a Value>>;

fn norm(s: &str) -> String {
    s.chars().filter(char::is_ascii_alphanumeric)
        .map(|c| c.to_ascii_lowercase()).collect()
}

fn index<'a>(v: &'a Value, prefix: &str, out: &mut Fields<'a>) {
    let Some(obj) = v.as_object() else { return };
    for (k, x) in obj {
        let k = norm(k);
        if matches!(
            k.as_str(),
            "cases" | "contexts" | "snapshots" | "presentations" | "runs"
        ) {
            if let Some(rows) = x.as_array() {
                for row in rows {
                    let tag = ["case", "declared_case", "id", "name", "label", "context"]
                        .iter().find_map(|k| row.get(*k).and_then(Value::as_str));
                    if let Some(tag) = tag {
                        index(row, &format!("{prefix}{}", norm(tag)), out);
                    }
                }
            } else {
                index(x, prefix, out);
            }
        } else {
            let path = format!("{prefix}{k}");
            out.entry(path.clone()).or_default().push(x);
            index(x, &path, out);
        }
    }
}

fn lookup<'a>(
    slots: &Fields<'a>, arms: &[&str], times: &[&str], fields: &[&str],
) -> Option<&'a Value> {
    let mut answer = None;
    for a in arms {
        for t in times {
            for f in fields {
                let (a, t, f) = (norm(a), norm(t), norm(f));
                for path in [
                    format!("{a}{t}{f}"), format!("{a}{f}{t}"),
                    format!("{t}{a}{f}"), format!("{t}{f}{a}"),
                    format!("{f}{a}{t}"), format!("{f}{t}{a}"),
                ] {
                    if let Some(matches) = slots.get(&path) {
                        for &x in matches {
                            if let Some(old) = answer {
                                assert_eq!(old, x, "U-01: conflicting fields for {path}");
                            }
                            answer = Some(x);
                        }
                    }
                }
            }
        }
    }
    answer
}

fn slot<'a>(m: &Fields<'a>, arms: &[&str], post: bool, fields: &[&str]) -> &'a Value {
    let times: &[&str] = if post {
        &["post", "after", "post_encounter", "t1"]
    } else {
        &["pre", "before", "baseline", "initial", "pre_encounter", "t0"]
    };
    lookup(m, arms, times, fields).or_else(|| {
        if post { lookup(m, arms, &[""], fields) }
        else { lookup(m, &[""], times, fields) }
    }).unwrap_or_else(|| panic!(
        "U-01: missing {arms:?} {times:?} {fields:?}; available paths: {:?}",
        m.keys().collect::<Vec<_>>()
    ))
}

fn evidence_set(v: &Value) -> Vec<Value> {
    let items = match v {
        Value::Array(a) => a.clone(),
        Value::Object(m) => {
            // Alternative encoding: an ID-keyed membership mask.
            m.iter().filter_map(|(id, bit)| {
                bit.as_bool().expect("evidence membership bit")
                    .then(|| Value::String(id.clone()))
            }).collect()
        }
        _ => panic!("U-01: expected evidence collection, got {v}"),
    };
    for (i, x) in items.iter().enumerate() {
        assert!(!x.is_null() && !items[..i].contains(x), "U-01: invalid evidence member");
    }
    items
}

fn subset(a: &[Value], b: &[Value]) -> bool {
    a.iter().all(|x| b.contains(x))
}

#[test]
fn u01_fixed_evidence_vs_addition() {
    let u = fixture("U-OBS-01", "positive");
    let mut m = Fields::new();
    index(&u, "", &mut m);
    let a = &["case_A", "A"];
    let b = &["case_B", "B"];
    let ev = &["admitted_evidence", "admitted_evidence_set", "admitted_observations",
               "admitted", "evidence", "evidence_set", "evidence_ids", "E"];
    let sal = &["salience", "salience_weights"];

    let a0 = evidence_set(slot(&m, a, false, ev));
    let a1 = evidence_set(slot(&m, a, true, ev));
    assert!(subset(&a0, &a1) && subset(&a1, &a0), "Case A changed evidence");
    assert_ne!(slot(&m, a, false, sal), slot(&m, a, true, sal),
               "Case A did not change salience");

    let b0 = evidence_set(slot(&m, b, false, ev));
    let b1 = evidence_set(slot(&m, b, true, ev));
    assert!(subset(&b0, &b1), "Case B lost old evidence");
    assert!(b1.iter().any(|x| !b0.contains(x)), "Case B added no evidence");

    // Evaluate supported world cells for `actual` from worlds, report, evidence_rule, and observations.
    let worlds: Vec<&str> = u["worlds"].as_array().unwrap()
        .iter().map(|w| w.as_str().unwrap()).collect();
    let actual = u["actual"].as_str().unwrap();
    let reports = u["report"].as_object().unwrap();
    let rule: BTreeSet<&str> = u["evidence_rule"].as_array().unwrap()
        .iter().map(|r| r.as_str().unwrap()).collect();
    let observations = u["observations"].as_object().unwrap();

    let cell = |admitted: &[Value]| -> BTreeSet<String> {
        let mut names = Vec::new();
        for item in admitted {
            let id = item.as_str().expect("U-01 observation id");
            let obs = observations.get(id).expect("U-01 observation definition");
            let kind = obs["kind"].as_str().expect("U-01 observation kind");
            assert!(rule.contains(kind), "disallowed observation kind in evidence: {id} ({kind})");
            names.push(id);
        }
        worlds.iter().filter(|&&w| {
            reports[w] == reports[actual]
                && names.iter().all(|id| observations[*id]["values"][w] == observations[*id]["values"][actual])
        }).map(|w| (*w).to_string()).collect()
    };

    let cell_a0 = cell(&a0);
    let cell_a1 = cell(&a1);
    assert_eq!(cell_a0, cell_a1);
    assert_eq!(cell_a0, BTreeSet::from(["w3".to_string(), "w4".to_string()]));

    let cell_b0 = cell(&b0);
    let cell_b1 = cell(&b1);
    assert_eq!(cell_b0, BTreeSet::from(["w3".to_string(), "w4".to_string()]));
    assert!(cell_b1.is_subset(&cell_b0) && cell_b1.len() < cell_b0.len());
    assert_eq!(cell_b1, BTreeSet::from(["w3".to_string()]));

    // Disallowed felt_significance observation (`s1`) neither passes `evidence_rule` nor splits `w3` from `w4`.
    let s1 = &observations["s1"];
    assert!(!rule.contains(s1["kind"].as_str().unwrap()));
    assert_eq!(s1["values"]["w3"], s1["values"]["w4"]);
}

#[test]
fn length_and_digest_have_independent_negative_controls() {
    let pin = pins()["N-OBS-01"][1];
    let original = load("N-OBS-01", 1, pin);
    assert_eq!(check_bytes(&original, pin), Ok(()));
    assert_eq!(check_bytes(&original[..original.len() - 1], pin), Err("length"));

    let mut corrupt = original;
    corrupt[0] ^= 1;
    assert_eq!(corrupt.len(), pin.0);
    assert_eq!(check_bytes(&corrupt, pin), Err("digest"));
}

#[test]
fn envelope_controls_do_not_depend_on_bad_hashes() {
    let p = fixture("N-OBS-01", "positive");
    let n = fixture("N-OBS-01", "negative");
    let mut swapped = p.clone();
    swapped["role"] = n["role"].clone();
    assert_eq!(envelope("N-OBS-01", "positive", &swapped), Err("role"));

    let mut missing = p;
    missing.as_object_mut().unwrap().remove("mechanism").unwrap();
    assert_eq!(envelope("N-OBS-01", "positive", &missing), Err("mechanism"));

    let mut special = fixture("N-OBS-07", "negative");
    special.as_object_mut().unwrap().remove("mutation").unwrap();
    assert_eq!(envelope("N-OBS-07", "negative", &special), Err("mutation"));
}
