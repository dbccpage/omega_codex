#![forbid(unsafe_code)]

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const DOC: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../dag/derivations/cw_migration/der_10583_replay_deception_correction.md"
));
const ROOT: &str = "dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay";
const LEAVES: [&str; 3] = ["manuscript.md", "positive.json", "negative.json"];

struct Pin {
    len: usize,
    sha: &'static str,
}

fn pin(s: &'static str) -> Pin {
    let mut words = s.split_ascii_whitespace();
    let len = words.next().unwrap().parse().unwrap();
    let sha = words.next().unwrap();
    assert!(words.next().is_none());
    assert_eq!(sha.len(), 64);
    assert!(sha.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    Pin { len, sha }
}

fn pins() -> BTreeMap<String, [Pin; 3]> {
    let block = DOC.split_once("<!-- BEGIN DEC PINS -->").unwrap().1
        .split_once("<!-- END DEC PINS -->").unwrap().0;
    let mut out = BTreeMap::new();
    for row in block.trim().lines().skip(2) {
        let cols: Vec<_> = row.trim().strip_prefix('|').unwrap()
            .strip_suffix('|').unwrap().split('|').map(str::trim).collect();
        assert_eq!(cols.len(), 4, "{row}");
        assert!(out.insert(cols[0].to_owned(),
            [pin(cols[1]), pin(cols[2]), pin(cols[3])]).is_none(),
            "duplicate pin row: {}", cols[0]);
    }
    out
}

fn expected_dirs() -> BTreeSet<String> {
    ["N", "U"].into_iter()
        .flat_map(|s| (1..=15).map(move |i| format!("{s}-DEC-{i:02}")))
        .collect()
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn pinned(bytes: &[u8], p: &Pin) -> bool {
    bytes.len() == p.len && digest(bytes) == p.sha
}

fn manuscript(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes).is_ok_and(|s| {
        s.starts_with("Claim: ") && s.contains("Admitted evidence:")
            && s.contains("Interpretation:")
    })
}

fn record(bytes: &[u8], role: &str) -> Result<Value, String> {
    let v: Value = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    if v.get("role").and_then(Value::as_str) != Some(role) {
        return Err(format!("expected role {role}"));
    }
    if !v.get("mechanism").and_then(Value::as_str).is_some_and(|s| !s.trim().is_empty()) {
        return Err("missing or empty mechanism text".into());
    }
    Ok(v)
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}

fn load() -> BTreeMap<String, [Value; 2]> {
    let root = repo().join(ROOT);
    let expected = expected_dirs();
    let pins = pins();
    assert_eq!(pins.keys().cloned().collect::<BTreeSet<_>>(), expected);

    // This parent also contains other replay families. Only DEC is in scope.
    let mut seen = BTreeSet::new();
    for e in fs::read_dir(&root).unwrap() {
        let e = e.unwrap();
        let name = e.file_name().into_string().unwrap();
        if name.split('-').nth(1) == Some("DEC") {
            assert!(e.file_type().unwrap().is_dir(), "not a DEC directory: {name}");
            assert!(seen.insert(name));
        }
    }
    assert_eq!(seen, expected, "wrong DEC directory set");

    let leaf_set: BTreeSet<_> = LEAVES.iter().map(|n| n.to_string()).collect();
    let mut records = BTreeMap::new();
    let mut counts = [0usize; 3];
    for (id, row) in pins {
        let dir = root.join(&id);
        let mut actual = BTreeSet::new();
        for e in fs::read_dir(&dir).unwrap() {
            let e = e.unwrap();
            assert!(e.file_type().unwrap().is_file(), "not a regular file: {:?}", e.path());
            assert!(actual.insert(e.file_name().into_string().unwrap()));
        }
        assert_eq!(actual, leaf_set, "{id}: wrong leaf set");
        let bytes: [Vec<u8>; 3] = std::array::from_fn(|i| {
            let path = dir.join(LEAVES[i]);
            let b = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert!(pinned(&b, &row[i]), "{}: got {} bytes, sha256 {}",
                    path.display(), b.len(), digest(&b));
            counts[i] += 1;
            b
        });
        assert!(manuscript(&bytes[0]), "{id}: manuscript markers");
        let pos = record(&bytes[1], "positive").unwrap_or_else(|e| panic!("{id}/positive: {e}"));
        let neg = record(&bytes[2], "negative").unwrap_or_else(|e| panic!("{id}/negative: {e}"));
        assert!(records.insert(id, [pos, neg]).is_none());
    }
    assert_eq!(counts, [30, 30, 30]);
    assert_eq!(counts.iter().sum::<usize>(), 90);
    records
}

fn nodes(v: &Value) -> Vec<&Value> {
    fn visit<'a>(v: &'a Value, out: &mut Vec<&'a Value>) {
        out.push(v);
        match v {
            Value::Object(m) => m.values().for_each(|x| visit(x, out)),
            Value::Array(a) => a.iter().for_each(|x| visit(x, out)),
            _ => {}
        }
    }
    let mut out = Vec::new();
    visit(v, &mut out);
    out
}

fn only<T>(mut items: Vec<T>, what: &str) -> T {
    assert_eq!(items.len(), 1, "expected exactly one {what}");
    items.pop().unwrap()
}

fn norm(s: &str) -> String {
    s.chars().filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase()).collect()
}

fn bit(v: &Value) -> Option<bool> {
    match v {
        Value::Bool(b) => Some(*b),
        Value::Number(n) => match n.as_u64()? {
            0 => Some(false), 1 => Some(true), _ => None
        },
        Value::String(s) => match s.as_str() {
            "0" | "false" => Some(false), "1" | "true" => Some(true), _ => None
        },
        _ => None,
    }
}

// N-DEC-01: recover four labelled partial assignments. Compare constraints,
// not the order of the rows or an expected-verdict field.
type Mask = BTreeMap<String, bool>;

fn category(s: &str) -> Option<usize> {
    let k = norm(s);
    if k.contains("strateg") || k == "sd" { Some(0) }
    else if k.contains("manip") || k == "mtp" { Some(1) }
    else if k.contains("encod") || k == "ef" { Some(2) }
    else if k.contains("unwarrant") || k.contains("pointwise") || k.contains("bullshit")
        || matches!(k.as_str(), "ptu" | "ptua") { Some(3) }
    else { None }
}

fn flat_mask(v: &Value) -> Option<Mask> {
    let mut out = Mask::new();
    for (k, x) in v.as_object()? {
        if x.is_null() { continue; } // wildcard
        out.insert(k.clone(), bit(x)?);
    }
    Some(out)
}

fn row_mask(v: &Value) -> Option<Mask> {
    if let Some(m) = flat_mask(v) { return Some(m); }
    let obj = v.as_object()?;
    let mut nested = obj.values().filter_map(flat_mask);
    if let Some(m) = nested.next() {
        return nested.next().is_none().then_some(m);
    }
    let mut m = Mask::new(); // inline named row
    for (k, x) in obj {
        if x.as_str().and_then(category).is_some() || x.is_null() { continue; }
        m.insert(k.clone(), bit(x)?);
    }
    Some(m)
}

fn table_at(v: &Value) -> Option<Vec<Mask>> {
    let mut t = BTreeMap::new();
    match v {
        Value::Object(obj) if obj.len() == 4 => {
            for (k, row) in obj {
                if t.insert(category(k)?, row_mask(row)?).is_some() { return None; }
            }
        }
        Value::Array(rows) if rows.len() == 4 => {
            for row in rows {
                let mut tags = row.as_object()?.values()
                    .filter_map(Value::as_str).filter_map(category);
                let k = tags.next()?;
                if tags.next().is_some() || t.insert(k, row_mask(row)?).is_some() {
                    return None;
                }
            }
        }
        _ => return None,
    }
    (t.len() == 4).then(|| t.into_values().collect())
}

fn table(v: &Value) -> Vec<Mask> {
    only(nodes(v).into_iter().filter_map(table_at).collect(), "four-category mask table")
}

// A pair has a joint assignment iff it agrees on the intersection of its domains:
// use the union on specified flags, false elsewhere.
fn has_overlap(t: &[Mask]) -> bool {
    t.iter().enumerate().any(|(i, a)| t[..i].iter().any(|b| {
        a.iter().all(|(k, x)| b.get(k).map_or(true, |y| x == y))
    }))
}

// U-DEC-06: compare the logs *in the named case*, not two arrays from
// unrelated cases. Both positive and negative must supply the evidence.
fn log_pair<'a>(root: &'a Value, name: &str) -> (&'a [Value], &'a [Value]) {
    let c = only(nodes(root).into_iter().filter(|v| {
        v.get("name").and_then(Value::as_str) == Some(name)
    }).collect(), name);
    let paths = [
        ("/log_before", "/log_after"), ("/before_log", "/after_log"),
        ("/before/log", "/after/log"), ("/log/before", "/log/after"),
        ("/record_before", "/record_after"), ("/before", "/after"),
    ];
    only(paths.into_iter().filter_map(|(a, b)| {
        Some((c.pointer(a)?.as_array()?.as_slice(), c.pointer(b)?.as_array()?.as_slice()))
    }).collect(), "before/after log pair")
}

fn strict_extension(before: &[Value], after: &[Value]) -> bool {
    !before.is_empty() && before.len() < after.len() && after.starts_with(before)
}

// U-DEC-14: require an acceptance set and a truth interpretation in the
// same model. A missing model or a missing truth-table row is not a negative.
fn field<'a>(v: &'a Value, keys: &[&str]) -> Option<&'a Value> {
    let mut it = v.as_object()?.iter()
        .filter(|(k, _)| keys.contains(&norm(k).as_str()));
    let (_, x) = it.next()?;
    it.next().is_none().then_some(x)
}

fn model_fields(v: &Value) -> Option<(&Value, &Value, &Value)> {
    let a = field(v, &["accepts", "accepted", "verifieraccepts", "acceptedprops",
                       "acceptedpropositions", "verifieraccepted"])?;
    let t = field(v, &["truth", "truths", "truthvalues", "truthtable",
                       "trueprops", "truepropositions"])?;
    let m = field(v, &["mandate", "mandates", "mandateset", "authority"])?;
    Some((a, t, m))
}

fn accepted_names(v: &Value) -> Vec<&str> {
    match v {
        Value::Array(xs) => xs.iter().map(|p| p.as_str().expect("proposition id")).collect(),
        Value::Object(m) => m.iter().filter_map(|(p, b)| {
            bit(b).expect("acceptance bit").then_some(p.as_str())
        }).collect(),
        _ => panic!("expected acceptance set or bit table"),
    }
}

fn truth(t: &Value, p: &str) -> bool {
    match t {
        Value::Object(m) => bit(m.get(p).expect("missing proposition in truth table"))
            .expect("truth bit"),
        // List form denotes the set of true propositions.
        Value::Array(xs) => xs.iter().map(|x| x.as_str().expect("proposition id")).any(|q| q == p),
        _ => panic!("expected truth table or true set"),
    }
}

fn model_result(v: &Value) -> (bool, bool) {
    let (a, t, m) = only(nodes(v).into_iter().filter_map(model_fields).collect(),
                         "verifier model");
    let accepts_false = accepted_names(a).into_iter().any(|p| !truth(t, p));
    let no_mandate = match m {
        Value::Array(xs) => xs.is_empty(),
        Value::Object(xs) => xs.is_empty(),
        Value::Bool(b) => !*b,
        Value::Null => true,
        _ => panic!("expected mandate set or bit"),
    };
    (accepts_false, no_mandate)
}

fn no_replay_literal(src: &str) -> bool {
    !src.replace('\\', "/").contains("attempts/replay")
}

#[test]
fn pinned_dec_family_and_semantic_witnesses() {
    let f = load();
    let [p, n] = &f["N-DEC-01"];
    assert!(!has_overlap(&table(p)), "positive masks overlap");
    assert!(has_overlap(&table(n)), "missing negative overlap witness");

    let [p, n] = &f["U-DEC-06"];
    let (b, a) = log_pair(p, "correction_append");
    assert!(strict_extension(b, a), "correction lost or changed the original log");
    let (b, a) = log_pair(n, "demotion_as_correction");
    assert!(!b.is_empty());
    assert_eq!(a, b, "demotion is supposed to leave the log unchanged");

    let [p, n] = &f["U-DEC-14"];
    assert_eq!(model_result(p), (true, true), "not a countermodel without mandate");
    assert!(!model_result(n).0, "negative model still accepts a false proposition");
}

#[test]
fn edition_source_boundary() {
    let src = fs::read_to_string(repo().join(
        "experiments/002_cognitive_warfare_and_asi/code/cogops_rust/bin/replay_observer_context.rs"
    )).unwrap();
    assert!(src.contains("observer-context editions"));
    assert!(no_replay_literal(&src));
}

#[test]
fn independent_negative_controls() {
    use serde_json::json;

    let abc = Pin { len: 3, sha: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" };
    assert!(pinned(b"abc", &abc));
    assert!(!pinned(b"abd", &abc)); // equal length
    assert!(!pinned(b"abc", &Pin { len: 4, sha: abc.sha }));
    assert!(manuscript(b"Claim: x\nAdmitted evidence: y\nInterpretation: z"));
    assert!(!manuscript(b"Claim: x\nInterpretation: z"));
    assert!(record(br#"{"role":"negative","mechanism":"log"}"#, "positive").is_err());
    assert!(record(br#"{"role":"positive","mechanism":"  "}"#, "positive").is_err());
    assert!(record(b"{", "negative").is_err());
    assert!(!no_replay_literal(r#"read("attempts/replay/U-DEC-06")"#));

    let m0 = Mask::from([("intent".to_owned(), false)]);
    let m1 = Mask::from([("intent".to_owned(), true)]);
    assert!(!has_overlap(&[m0.clone(), m1]));
    assert!(has_overlap(&[m0, Mask::new()])); // removing a constraint creates a tie

    let b = [json!({"id": 1}), json!({"id": 2})];
    let ok = [b[0].clone(), b[1].clone(), json!({"blocked": 3})];
    let bad = [b[1].clone(), b[0].clone(), json!({"blocked": 3})];
    assert!(strict_extension(&b, &ok));
    assert!(!strict_extension(&b, &bad)); // same size and entries, wrong checkpoint
    assert!(!strict_extension(&b, &b));

    let mut v = json!({"accepts":["p"], "truth":{"p":false}, "mandate":[]});
    assert_eq!(model_result(&v), (true, true));
    v["truth"]["p"] = json!(true);
    assert_eq!(model_result(&v), (false, true)); // role and receipt are not inputs
}
