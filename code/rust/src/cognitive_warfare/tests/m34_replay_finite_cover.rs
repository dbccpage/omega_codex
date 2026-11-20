#![forbid(unsafe_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const DOC: &str =
    include_str!("../../../../../dag/derivations/cw_migration/der_10585_replay_finite_cover.md");
const ROOT: &str =
    "../../../../dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay";
const FILES: [&str; 3] = ["manuscript.md", "positive.json", "negative.json"];

#[derive(Clone, Copy)]
struct Pin {
    bytes: usize,
    sha: &'static str,
}

fn pin(s: &'static str) -> Pin {
    let (len, sha) = s.split_once(':').expect("bytes:sha256");
    assert_eq!(sha.len(), 64, "bad digest width in {s}");
    assert!(sha.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)));
    let bytes = len.parse().expect("byte count");
    assert!(bytes > 0);
    Pin { bytes, sha }
}

fn pins() -> BTreeMap<&'static str, [Pin; 3]> {
    let start = "<!-- m34-pins-begin -->";
    let stop = "<!-- m34-pins-end -->";
    assert_eq!(DOC.matches(start).count(), 1);
    assert_eq!(DOC.matches(stop).count(), 1);
    let body = DOC.split_once(start).unwrap().1.split_once(stop).unwrap().0;
    let mut lines = body.trim().lines();
    assert_eq!(lines.next(), Some("| Attempt | manuscript.md | positive.json | negative.json |"));
    assert_eq!(lines.next(), Some("|---|---|---|---|"));
    let mut map = BTreeMap::new();
    for line in lines {
        let cols: Vec<_> = line.trim().strip_prefix('|').unwrap()
            .strip_suffix('|').unwrap().split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 4);
        let row = [pin(cols[1]), pin(cols[2]), pin(cols[3])];
        assert!(map.insert(cols[0], row).is_none(), "duplicate row {}", cols[0]);
    }
    map
}

fn expected_dirs() -> BTreeSet<String> {
    ["N", "U"].iter()
        .flat_map(|side| (1..=15).map(move |i| format!("{side}-MAT-{i:02}")))
        .collect()
}

fn matches_pin(b: &[u8], p: Pin) -> bool {
    b.len() == p.bytes && format!("{:x}", Sha256::digest(b)) == p.sha
}

fn manuscript(b: &[u8]) -> bool {
    std::str::from_utf8(b).is_ok_and(|s|
        s.starts_with("Claim: ") && s.contains("Interpretation:") && s.contains("Authority"))
}

fn record(b: &[u8], role: &str) -> Result<Value, String> {
    let v: Value = serde_json::from_slice(b).map_err(|e| e.to_string())?;
    if v.get("role").and_then(Value::as_str) != Some(role) {
        return Err(format!("expected role {role}"));
    }
    if !v.get("mechanism").and_then(Value::as_str).is_some_and(|s| !s.trim().is_empty()) {
        return Err("missing or blank mechanism".into());
    }
    Ok(v)
}

// Match values at the SAME location in the two records. Envelope depth is
// immaterial. Neither a different role nor a description of the mechanism
// can serve as the witness.
fn aligned(
    path: &str, p: &Value, n: &Value,
    test: &dyn Fn(&str, &Value, &Value) -> bool,
) -> bool {
    if test(path, p, n) {
        return true;
    }
    match (p, n) {
        (Value::Object(a), Value::Object(b)) => a.iter().any(|(k, x)| {
            !matches!(k.as_str(), "role" | "mechanism" | "id") &&
                b.get(k).is_some_and(|y|
                    aligned(&format!("{path}/{}", k.to_ascii_lowercase()), x, y, test))
        }),
        (Value::Array(a), Value::Array(b)) => a.iter().zip(b).enumerate()
            .any(|(i, (x, y))| aligned(&format!("{path}/{i}"), x, y, test)),
        _ => false,
    }
}

fn gate_break(p: &Value, n: &Value) -> bool {
    aligned("", p, n, &|path, a, b| {
        if path.contains("author") &&
            a.as_str() == Some("record_only") && b.as_str() == Some("act") {
            return true;
        }
        if path.contains("evidence") || path.contains("admitted") {
            if let (Some(before), Some(after)) = (a.as_array(), b.as_array()) {
                return after.len() > before.len()
                    && before.iter().all(|x| after.contains(x))
                    && after.iter().any(|x| !before.contains(x));
            }
        }
        false
    })
}

fn exact_int(v: &Value) -> Option<i64> {
    v.as_i64().or_else(|| {
        let s = v.as_str()?.trim();
        s.strip_suffix("/1").unwrap_or(s).parse::<i64>().ok()
    })
}

// Decode a signed correlator coefficient from a scalar or 4-outcome [c00, c01, c10, c11] vector.
fn correlator_weight(v: &Value) -> Option<i64> {
    if let Some(c) = exact_int(v) {
        return Some(c);
    }
    let xs = v.as_array()?;
    if xs.len() != 4 {
        return None;
    }
    let row = [exact_int(&xs[0])?, exact_int(&xs[1])?, exact_int(&xs[2])?, exact_int(&xs[3])?];
    if row == [1, -1, -1, 1] {
        Some(1)
    } else if row == [-1, 1, 1, -1] {
        Some(-1)
    } else {
        None
    }
}

// Accept either the ordered correlator vector or four named contexts.
// For an object, extract the two setting digits; never use object order.
fn weights(v: &Value) -> Option<[i64; 4]> {
    if let Some(xs) = v.as_array() {
        if xs.len() != 4 { return None; }
        return Some([correlator_weight(&xs[0])?, correlator_weight(&xs[1])?,
                     correlator_weight(&xs[2])?, correlator_weight(&xs[3])?]);
    }
    let obj = v.as_object()?;
    if obj.len() != 4 { return None; }
    let mut slots = [None; 4];
    for (k, z) in obj {
        let digits: String = k.chars().filter(char::is_ascii_digit).collect();
        let i = match digits.as_str() {
            "00" => 0, "01" => 1, "10" => 2, "11" => 3, _ => return None,
        };
        if slots[i].replace(correlator_weight(z)?).is_some() { return None; }
    }
    Some([slots[0]?, slots[1]?, slots[2]?, slots[3]?])
}

const CHSH: [i64; 4] = [1, 1, 1, -1];

fn dot(w: [i64; 4], e: [i64; 4]) -> i128 {
    (0..4).map(|i| i128::from(w[i]) * i128::from(e[i])).sum()
}

fn local_max(w: [i64; 4]) -> i128 {
    let mut m = i128::MIN;
    for mask in 0..16_u8 {
        let bit = |i: u8| if mask & (1_u8 << i) == 0 { 1_i64 } else { -1 };
        let (a, c, b, d) = (bit(0), bit(1), bit(2), bit(3));
        m = m.max(dot(w, [a*b, a*d, c*b, c*d]));
    }
    m
}

fn separates_pr(w: [i64; 4], bound: i64) -> bool {
    let b = i128::from(bound);
    local_max(w) <= b && dot(w, [1, 1, 1, -1]) > b
}

// A projection test, not a general LP decoder. Require an actual numerical
// change to the canonical bound or to its weights that breaks separation.
fn certificate_break(p: &Value, n: &Value) -> bool {
    aligned("", p, n, &|path, a, b| {
        let key = path.rsplit('/').next().unwrap_or("");
        if key.contains("bound") || key == "rhs" || key == "beta" {
            if let (Some(2), Some(z)) = (exact_int(a), exact_int(b)) {
                return !separates_pr(CHSH, z);
            }
        }
        if path.contains("weight") || path.contains("coeff") ||
            path.contains("dual") || path.contains("certif") {
            if let (Some(w), Some(v)) = (weights(a), weights(b)) {
                return w == CHSH && !separates_pr(v, 2);
            }
        }
        false
    })
}

fn edition_source_ok(s: &str) -> bool {
    !s.trim().is_empty() && !s.replace('\\', "/").contains("attempts/replay")
}

#[test]
fn copied_mat_records() {
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = crate_dir.join(ROOT);
    let table = pins();
    let expected = expected_dirs();
    assert_eq!(table.keys().map(|s| s.to_string()).collect::<BTreeSet<_>>(), expected);

    // Other replay families share this parent. Only MAT entries belong here.
    let mut on_disk = BTreeSet::new();
    for e in fs::read_dir(&root).unwrap() {
        let e = e.unwrap();
        let name = e.file_name().into_string().unwrap();
        if name.contains("-MAT-") {
            assert!(e.file_type().unwrap().is_dir(), "{name} is not a regular directory");
            on_disk.insert(name);
        }
    }
    assert_eq!(on_disk, expected);

    let file_set: BTreeSet<String> = FILES.iter().map(|s| s.to_string()).collect();
    let mut count = 0;
    for (id, row) in table {
        let dir = root.join(id);
        let contents: BTreeSet<String> = fs::read_dir(&dir).unwrap().map(|e| {
            let e = e.unwrap();
            assert!(e.file_type().unwrap().is_file(), "not a regular file: {:?}", e.path());
            e.file_name().into_string().unwrap()
        }).collect();
        assert_eq!(contents, file_set, "{id}");

        let read = |i: usize| {
            let path = dir.join(FILES[i]);
            let b = fs::read(&path).unwrap();
            assert!(matches_pin(&b, row[i]), "byte pin mismatch: {}", path.display());
            b
        };
        assert!(manuscript(&read(0)), "{id}/manuscript.md");
        let p = record(&read(1), "positive").unwrap_or_else(|e| panic!("{id}/positive.json: {e}"));
        let n = record(&read(2), "negative").unwrap_or_else(|e| panic!("{id}/negative.json: {e}"));
        count += 3;

        match id {
            "N-MAT-01" | "U-MAT-06" => assert!(gate_break(&p, &n),
                "{id}: expected a directed evidence-list extension or authority change"),
            "U-MAT-04" => assert!(certificate_break(&p, &n),
                "{id}: expected a numerical counter-witness in the bound or weights"),
            _ => {}
        }
    }
    assert_eq!(count, 90);

    let bin = fs::read_to_string(crate_dir.join("src/bin/replay_observer_context.rs")).unwrap();
    assert!(edition_source_ok(&bin), "edition binary source mentions the copied replay path");
}

#[test]
fn controls_for_bytes_and_structure() {
    let abc = pin("3:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert!(matches_pin(b"abc", abc));
    assert!(!matches_pin(b"abd", abc)); // same length
    assert!(!matches_pin(b"abc\n", abc));
    assert!(manuscript(b"Claim: c\nInterpretation: i\nAuthority: record"));
    assert!(!manuscript(b"c\nInterpretation: i\nAuthority: record"));
    assert!(!manuscript(b"Claim: c\nAuthority: record"));
    assert!(!manuscript(b"Claim: c\nInterpretation: i"));
    assert!(record(br#"{"role":"negative","mechanism":"m"}"#, "positive").is_err());
    assert!(record(br#"{"role":"positive","mechanism":"  "}"#, "positive").is_err());
    assert!(record(b"{", "negative").is_err());
    assert!(!edition_source_ok("read(\"attempts/replay/N-MAT-01/positive.json\")"));
}

#[test]
fn controls_for_semantics_independent_of_hashes() {
    use serde_json::json;
    let p = json!({"role":"positive","raised":{"admitted_evidence":["x"],"authority":"record_only"}});
    let mut n = p.clone();
    n["role"] = json!("negative");
    assert!(!gate_break(&p, &n));
    n["raised"]["authority"] = json!("act");
    assert!(gate_break(&p, &n));
    n["raised"]["authority"] = json!("record_only");
    n["raised"]["admitted_evidence"] = json!(["x", "y"]);
    assert!(gate_break(&p, &n));
    assert!(!gate_break(&n, &p));

    assert_eq!(local_max(CHSH), 2);
    assert_eq!(dot(CHSH, [1, 1, 1, -1]), 4);
    assert_eq!(local_max([1, 1, 1, 1]), 4);
    let c = json!({"dual":{"weights":[1,1,1,-1],"bound":"2"}});
    let mut bad = c.clone();
    assert!(!certificate_break(&c, &bad));
    bad["dual"]["bound"] = json!("1");
    assert!(certificate_break(&c, &bad));
    bad["dual"]["bound"] = json!("2");
    bad["dual"]["weights"] = json!([1,1,1,1]);
    assert!(certificate_break(&c, &bad));
}
