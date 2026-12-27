#![forbid(unsafe_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const DOC: &str =
    include_str!("../../../../dag/derivations/cw_migration/der_10584_replay_situated_practice.md");
const BASE: &str = "dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay";
const FILES: [&str; 3] = ["manuscript.md", "positive.json", "negative.json"];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn attempt_ids() -> Vec<String> {
    ["N", "U"].iter()
        .flat_map(|s| (1..=15).map(move |i| format!("{s}-SIT-{i:02}")))
        .collect()
}

fn pin_rows() -> Vec<[&'static str; 4]> {
    let start = "<!-- SIT-PINS:BEGIN -->";
    let end = "<!-- SIT-PINS:END -->";
    assert_eq!(DOC.matches(start).count(), 1);
    assert_eq!(DOC.matches(end).count(), 1);
    let body = DOC.split_once(start).unwrap().1.split_once(end).unwrap().0;
    let mut lines = body.trim().lines();
    assert_eq!(lines.next(), Some("| attempt | manuscript.md | positive.json | negative.json |"));
    assert_eq!(lines.next(), Some("|---|---|---|---|"));
    lines.map(|line| {
        let cells: Vec<_> = line.strip_prefix('|').unwrap().strip_suffix('|').unwrap()
            .split('|').map(str::trim).collect();
        assert_eq!(cells.len(), 4, "{line}");
        [cells[0], cells[1], cells[2], cells[3]]
    }).collect()
}

fn pin_matches(bytes: &[u8], pin: &str) -> bool {
    format!("{}:{:x}", bytes.len(), Sha256::digest(bytes)) == pin
}

fn exact_leaves(names: &BTreeSet<String>) -> bool {
    names.len() == FILES.len() && FILES.iter().all(|s| names.contains(*s))
}

fn manuscript_ok(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes).is_ok_and(|s| {
        s.starts_with("Claim: ") && s.contains("Admitted evidence:") && s.contains("Interpretation:")
    })
}

fn record_ok(v: &Value, role: &str, needs_failure: bool) -> bool {
    let mechanism_ok = match v.get("mechanism") {
        Some(Value::String(s)) => !s.trim().is_empty(),
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Object(o)) => !o.is_empty(),
        _ => false,
    };
    v.get("role").and_then(Value::as_str) == Some(role)
        && mechanism_ok
        && (!needs_failure || v.get("expected_failure").is_some())
}

// Keep positive evidence for which reader this is. Absence of a path literal
// is a source regression check, not whole-program file-access analysis.
fn edition_source_ok(s: &str) -> bool {
    s.contains("\"atlas/papers/004_cognitive_warfare_and_limits_of_knowing\"")
    s.contains("\"atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS\"")
        && s.contains("dag/derivations/cw_migration/source/atlas/archive")
        && !s.replace('\\', "/").contains("attempts/replay")
        && !s.contains("N-SIT-") && !s.contains("U-SIT-")
}

type Pair<'a> = (&'a str, &'a Value, &'a Value);

fn aligned<'a>(key: &'a str, p: &'a Value, n: &'a Value, out: &mut Vec<Pair<'a>>) {
    out.push((key, p, n));
    match (p, n) {
        (Value::Object(a), Value::Object(b)) => {
            for (k, x) in a {
                if k != "expected_failure" {
                    if let Some(y) = b.get(k) {
                        aligned(k, x, y, out);
                    }
                }
            }
        }
        (Value::Array(a), Value::Array(b)) => {
            for (x, y) in a.iter().zip(b) {
                aligned(key, x, y, out);
            }
        }
        _ => {}
    }
}

fn integer(v: &Value) -> Option<i64> {
    v.as_i64().or_else(|| v.as_str()?.parse().ok())
}

fn identity4(v: &Value) -> Option<bool> {
    let rows = v.as_array().filter(|a| a.len() == 4)?;
    let mut identity = true;
    for (i, row) in rows.iter().enumerate() {
        for (j, cell) in row.as_array().filter(|a| a.len() == 4)?.iter().enumerate() {
            identity &= integer(cell)? == if i == j { 1 } else { 0 };
        }
    }
    Some(identity)
}

fn integer_vector(v: &Value) -> Option<Vec<i64>> {
    v.as_array().filter(|a| !a.is_empty())?.iter().map(integer).collect()
}

fn forcing_pair(key: &str, p: &Value, n: &Value) -> bool {
    if !key.to_ascii_lowercase().contains("forc") { return false; }
    let (Some(a), Some(b)) = (integer_vector(p), integer_vector(n)) else { return false };
    a.len() == b.len() && a.iter().any(|&x| x != 0) && b.iter().all(|&x| x == 0)
}

fn atoms(v: &Value) -> Option<Vec<&str>> {
    if let Some(s) = v.as_str() { return Some(vec![s]); }
    v.as_array().filter(|a| !a.is_empty())?.iter().map(Value::as_str).collect()
}

fn joint_pair(p: &Value, n: &Value) -> bool {
    let (Some(a), Some(b)) = (atoms(p), atoms(n)) else { return false };
    a.len() == 1 && b.contains(&a[0]) && b.iter().any(|&r| r != a[0])
        && b.iter().all(|&r| matches!(r, "enacted" | "embodied" | "extended" | "embedded"))
}

// Columns of one finite table: column arrays, object rows, or tuple rows.
// Never pool columns from different subtrees or match a verdict in prose.
fn columns(v: &Value, len: usize) -> BTreeMap<String, Vec<&Value>> {
    let mut out = BTreeMap::new();
    if let Some(o) = v.as_object() {
        for (k, c) in o {
            if let Some(xs) = c.as_array().filter(|a| a.len() == len) {
                out.insert(k.clone(), xs.iter().collect());
            }
        }
    }
    if let Some(rows) = v.as_array().filter(|a| a.len() == len && !a.is_empty()) {
        if let Some(first) = rows[0].as_object() {
            for k in first.keys() {
                if let Some(col) = rows.iter().map(|r| r.get(k.as_str())).collect::<Option<Vec<_>>>() {
                    out.insert(k.clone(), col);
                }
            }
        } else if let Some(first) = rows[0].as_array() {
            for j in 0..first.len() {
                if let Some(col) = rows.iter().map(|r| r.get(j)).collect::<Option<Vec<_>>>() {
                    out.insert(j.to_string(), col);
                }
            }
        }
    }
    out
}

fn state3(v: &Value) -> Option<i64> {
    if let Some(s) = v.as_str() {
        if s.len() == 3 && s.bytes().all(|c| c == b'0' || c == b'1') {
            return i64::from_str_radix(s, 2).ok();
        }
    }
    if let Some(bits) = v.as_array().filter(|a| a.len() == 3) {
        let mut code = 0;
        for b in bits {
            let bit = integer(b).or_else(|| b.as_bool().map(|t| if t { 1 } else { 0 }))?;
            if !(0..=1).contains(&bit) { return None; }
            code = 2 * code + bit;
        }
        return Some(code);
    }
    integer(v).filter(|x| (0..8).contains(x))
}

fn splits(s: &[i64], delta: &[i64]) -> bool {
    (0..s.len()).any(|i| (0..i).any(|j|
        s[i] == s[j] && (delta[i] < 0) != (delta[j] < 0)))
}

fn blind_pair(p: &Value, n: &Value) -> bool {
    let (a, b) = (columns(p, 8), columns(n, 8));
    for (sk, s) in &a {
        let Some(t) = b.get(sk) else { continue };
        let Some(sp) = s.iter().map(|x| state3(x)).collect::<Option<Vec<_>>>() else { continue };
        let Some(sn) = t.iter().map(|x| state3(x)).collect::<Option<Vec<_>>>() else { continue };
        for (dk, d) in &a {
            if dk == sk { continue; }
            let Some(e) = b.get(dk) else { continue };
            let Some(dp) = d.iter().map(|x| integer(x)).collect::<Option<Vec<_>>>() else { continue };
            let Some(dn) = e.iter().map(|x| integer(x)).collect::<Option<Vec<_>>>() else { continue };
            // A constant sign in the control is not sign disclosure.
            if splits(&sp, &dp) && !splits(&sn, &dn)
                && dn.iter().any(|&x| x < 0) && dn.iter().any(|&x| x >= 0) {
                return true;
            }
        }
    }
    false
}

fn ref_field(s: &str) -> bool {
    let s = s.to_ascii_lowercase();
    ["cit", "file", "receipt", "paper", "source", "ref"].iter().any(|k| s.contains(*k))
}

fn all_refs<'a>(xs: &[&'a Value]) -> Option<Vec<&'a str>> {
    let mut out = Vec::new();
    for &x in xs { out.extend(atoms(x)?); }
    Some(out)
}

fn citation_pair(nodes: &[Pair<'_>]) -> bool {
    for &(key, p, n) in nodes {
        if !ref_field(key) || !p.is_array() || !n.is_array() { continue; }
        let (Some(stock_p), Some(stock_n)) = (atoms(p), atoms(n)) else { continue };
        for &(_, rows_p, rows_n) in nodes {
            let (a, b) = (columns(rows_p, 6), columns(rows_n, 6));
            for (k, c) in &a {
                if !ref_field(k) { continue; }
                let Some(other) = b.get(k) else { continue };
                let (Some(cp), Some(cn)) = (all_refs(c), all_refs(other)) else { continue };
                if cp.iter().all(|r| stock_p.contains(r)) && cn.iter().any(|r| !stock_n.contains(r)) {
                    return true;
                }
            }
        }
    }
    false
}

fn contrast(id: &str, p: &Value, n: &Value) -> bool {
    let mut nodes = Vec::new();
    aligned("", p, n, &mut nodes);
    match id {
        "N-SIT-05" => nodes.iter().any(|&(_, a, b)| identity4(a) == Some(false) && identity4(b) == Some(true)),
        "N-SIT-15" => citation_pair(&nodes),
        "U-SIT-02" => nodes.iter().any(|&(_, a, b)| blind_pair(a, b)),
        "U-SIT-05" => nodes.iter().any(|&(k, a, b)| forcing_pair(k, a, b)),
        "U-SIT-15" => nodes.iter().any(|&(_, a, b)| joint_pair(a, b)),
        _ => panic!("no semantic projection declared for {id}"),
    }
}

#[test]
fn copied_sit_family() {
    let base = root().join(BASE);
    let ids = attempt_ids();
    let expected_dirs: BTreeSet<_> = ids.iter().cloned().collect();
    let mut seen = BTreeSet::new();
    for entry in fs::read_dir(&base).unwrap() {
        let e = entry.unwrap();
        let name = e.file_name().into_string().unwrap();
        if name.contains("-SIT-") || name == "N-SIT" || name == "U-SIT" {
            assert!(e.file_type().unwrap().is_dir(), "not a directory: {name}");
            seen.insert(name);
        }
    }
    assert_eq!(seen, expected_dirs); // other replay families are not SIT inputs

    let rows = pin_rows();
    assert_eq!(rows.len(), 30);
    let mut read_count = 0;
    let mut semantic_count = 0;
    for (i, (id, row)) in ids.iter().zip(&rows).enumerate() {
        assert_eq!(row[0], id.as_str());
        let dir = base.join(id);
        let mut names = BTreeSet::new();
        for entry in fs::read_dir(&dir).unwrap() {
            let e = entry.unwrap();
            assert!(e.file_type().unwrap().is_file(), "not a regular file: {:?}", e.path());
            names.insert(e.file_name().into_string().unwrap());
        }
        assert!(exact_leaves(&names), "{id}: {names:?}");

        let raw: [Vec<u8>; 3] = std::array::from_fn(|j| {
            let path = dir.join(FILES[j]);
            let bytes = fs::read(&path).unwrap();
            assert!(pin_matches(&bytes, row[j + 1]), "pin mismatch: {}", path.display());
            read_count += 1;
            bytes
        });
        assert!(manuscript_ok(&raw[0]), "{id}: manuscript");
        let p: Value = serde_json::from_slice(&raw[1]).expect("invalid positive JSON");
        let n: Value = serde_json::from_slice(&raw[2]).expect("invalid negative JSON");
        assert!(record_ok(&p, "positive", false), "{id}: positive envelope");
        let needs_failure = id.starts_with("N-") || i % 15 >= 10;
        assert!(record_ok(&n, "negative", needs_failure), "{id}: negative envelope");

        if matches!(id.as_str(), "N-SIT-05" | "N-SIT-15" | "U-SIT-02" | "U-SIT-05" | "U-SIT-15") {
            assert!(contrast(id, &p, &n), "{id}: missing data contrast");
            assert!(!contrast(id, &p, &p), "{id}: positive self-pair");
            assert!(!contrast(id, &n, &n), "{id}: negative self-pair");
            semantic_count += 1;
        }
    }
    assert_eq!((read_count, semantic_count), (90, 5));
}

#[test]
fn edition_reader_is_separate() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("bin/replay_observer_context.rs");
    let source = fs::read_to_string(path).unwrap();
    assert!(edition_source_ok(&source));
    assert!(!edition_source_ok(&(source + "\nconst INPUT: &str = \"attempts/replay\";\n")));
}

#[test]
fn independent_negative_controls() {
    use serde_json::json;

    let pin = "3:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert!(pin_matches(b"abc", pin));
    assert!(!pin_matches(b"abd", pin)); // same length
    assert!(!pin_matches(b"abc", &pin.replacen("3:", "4:", 1))); // same digest

    let mut names: BTreeSet<_> = FILES.iter().map(|s| s.to_string()).collect();
    assert!(exact_leaves(&names));
    names.insert("attempt.py".into());
    assert!(!exact_leaves(&names));
    names.remove("attempt.py");
    names.remove("negative.json");
    assert!(!exact_leaves(&names));

    assert!(!manuscript_ok(b"Claim: c\nInterpretation: i"));
    let mut rec = json!({"role":"negative","mechanism":"test","expected_failure":"control"});
    assert!(record_ok(&rec, "negative", true));
    assert!(!record_ok(&rec, "positive", false));
    rec.as_object_mut().unwrap().remove("expected_failure");
    assert!(!record_ok(&rec, "negative", true));
    rec["mechanism"] = json!("  ");
    assert!(!record_ok(&rec, "negative", false));

    assert!(splits(&[3, 3], &[-1, 1]));
    assert!(!splits(&[3, 4], &[-1, 1]));
    assert!(!splits(&[3, 3], &[-1, -1]));

    assert!(joint_pair(&json!(["enacted"]), &json!(["enacted","extended"])));
    assert!(!joint_pair(&json!(["enacted"]), &json!(["enacted","enacted"])));
    assert!(forcing_pair("forcing", &json!([0,-1]), &json!([0,0])));
    assert!(!forcing_pair("forcing", &json!([0,-1]), &json!([0,1])));

    let catalog = json!({"files":["r"], "rows":[{"cite":"r"},{"cite":"r"},{"cite":"r"},
                                               {"cite":"r"},{"cite":"r"},{"cite":"r"}]});
    let mut missing = catalog.clone();
    missing["rows"][3]["cite"] = json!("absent");
    assert!(contrast("N-SIT-15", &catalog, &missing));
    assert!(!contrast("N-SIT-15", &missing, &catalog));
}
