#![forbid(unsafe_code)]

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fmt::Debug, fs, path::Path, str};

type Pin = (&'static str, usize, &'static str);
type Hist = BTreeMap<String, usize>;
type Check = Result<(), String>;

const RUN: &str =
    "../../../../dag/derivations/cw_migration/source/runs/observer_context_2026-11-15";
const REV: &str = "51ef9154c86276f4bd740e93f21fe0a6f672d5bf";

const PINS: [Pin; 5] = [
    (
        "inventory/coverage_ledger.jsonl", 605199,
        "3d4a00e2356d50c5a9811bdc7f44043940edbc7272563b7ee5802ddcecf95dea",
    ),
    (
        "inventory/gaps.json", 3,
        "37517e5f3dc66819f61f5a7bb8ace1921282415f10551d2defa5c3eb0985b570",
    ),
    (
        "inventory/summary.json", 1318,
        "f6583a1bbbee1055cd0c0cd79845c95abd9836355b9ea9742c8c8f716fcf904a",
    ),
    (
        "obligations/open_obligations.jsonl", 818571,
        "1f71b05eb14bc7a8d09d463abfe43b84b1ecb822d491321d430835bfbd3b74ba",
    ),
    (
        "obligations/summary.json", 1302,
        "2f238b8baacc3b0cc4e3a6b0d943b85ebd0bfb071456b6bdaecb5223467cd1e7",
    ),
];

fn equal<T: PartialEq + Debug>(what: &str, got: T, expected: T) -> Check {
    if got == expected {
        Ok(())
    } else {
        Err(format!("{what}: got {got:?}, expected {expected:?}"))
    }
}

fn check_pin((name, size, hash): Pin, bytes: &[u8]) -> Check {
    equal(&format!("{name} byte length"), bytes.len(), size)?;
    let got = format!("{:x}", Sha256::digest(bytes));
    equal(&format!("{name} SHA-256"), got.as_str(), hash)
}

fn load(pin: Pin) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(RUN).join(pin.0);
    let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    check_pin(pin, &bytes).unwrap_or_else(|e| panic!("{e}"));
    bytes // Decode the same buffer that was hashed.
}

fn document(name: &str, bytes: &[u8]) -> Value {
    serde_json::from_slice(bytes).unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn field(obj: &Value, key: &str, expected: Value) -> Check {
    let got = obj.get(key).ok_or_else(|| format!("{key}: missing"))?;
    equal(key, got, &expected)
}

fn text<'a>(obj: &'a Value, key: &str) -> Result<&'a str, String> {
    obj.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{key}: expected a string"))
}

fn bump(hist: &mut Hist, key: &str) {
    *hist.entry(key.to_owned()).or_default() += 1;
}

fn scan(
    name: &str,
    bytes: &[u8],
    mut visit: impl FnMut(&Value) -> Check,
) -> Result<usize, String> {
    let input = str::from_utf8(bytes).map_err(|e| format!("{name}: {e}"))?;
    let mut n = 0;
    for line in input.lines() {
        n += 1;
        // A final line terminator is allowed; a blank record is not skipped.
        let row: Value =
            serde_json::from_str(line).map_err(|e| format!("{name}:{n}: {e}"))?;
        if !row.is_object() {
            return Err(format!("{name}:{n}: expected a JSON object"));
        }
        visit(&row).map_err(|e| format!("{name}:{n}: {e}"))?;
    }
    Ok(n)
}

fn inventory(ledger: &[u8], gaps: &Value, summary: &Value) -> Check {
    let mut buckets = Hist::new();
    let mut digests = Hist::new();
    let mut members = 0usize;

    let rows = scan(PINS[0].0, ledger, |row| {
        let d = text(row, "sha256")?;
        if d.len() != 64
            || !d.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err("sha256: expected 64 lowercase hex digits".into());
        }
        bump(&mut digests, d); // Both file and member rows contribute digests.
        match row.get("member") {
            Some(Value::Null) => bump(&mut buckets, text(row, "bucket")?),
            Some(Value::String(_)) => members += 1,
            _ => return Err("member: expected explicit null or a member name".into()),
        }
        Ok(())
    })?;

    let files = buckets.values().copied().sum::<usize>();
    let repeated = digests.values().filter(|&&n| n > 1).count();
    equal("file plus member rows", files + members, rows)?;
    equal(
        "coverage (rows, files, members, distinct digests)",
        (rows, files, members, digests.len()),
        (1622, 1175, 447, 999),
    )?;

    field(summary, "file_count", json!(files))?;
    field(summary, "zip_member_count", json!(members))?;
    field(summary, "unique_digests", json!(digests.len()))?;
    field(summary, "duplicate_groups", json!(repeated))?;
    field(summary, "buckets", json!(buckets))?;
    field(summary, "buckets", json!({
        "paper_tree": 841, "bell_research_history": 121, "loose": 5, "research": 208
    }))?;
    field(summary, "archive", json!("atlas/archive"))?;
    field(summary, "pinned_revision", json!(REV))?;

    let entries = gaps.as_array().ok_or("inventory/gaps.json: expected an array")?;
    equal("inventory/gaps.json entry count", entries.len(), 0)?;
    field(summary, "gaps", json!(entries.len()))
}

fn obligations(ledger: &[u8], summary: &Value) -> Check {
    let mut papers = Hist::new();
    let mut statuses = Hist::new();
    let rows = scan(PINS[3].0, ledger, |row| {
        bump(&mut papers, text(row, "paper")?); // Keep the leading zero.
        bump(&mut statuses, text(row, "status")?);
        Ok(())
    })?;

    equal("matched rows", rows, 2463)?;
    equal("paper subtotal", papers.values().copied().sum::<usize>(), rows)?;
    field(summary, "matched", json!(rows))?;
    field(summary, "by_paper", json!(papers))?;
    field(summary, "by_paper", json!({"004": 745, "006": 247, "007": 665, "008": 806}))?;
    field(summary, "by_status", json!(statuses))?;

    // These two fields are reported metadata, not a recount of the source DAG.
    field(summary, "dag_nodes", json!(41002))?;
    field(summary, "papers_009_012_in_dag", json!(false))
}

#[test]
fn five_pinned_copies_reconcile() {
    let [cov, gaps, inv, open, owed] = PINS.map(load);
    inventory(&cov, &document(PINS[1].0, &gaps), &document(PINS[2].0, &inv)).unwrap();
    obligations(&open, &document(PINS[4].0, &owed)).unwrap();
}

#[test]
fn byte_pin_rejects_same_size_edit_and_truncation() {
    let pin = PINS[1];
    let original = load(pin);
    let mut edited = original.clone();
    edited[0] ^= 1;
    let err = check_pin(pin, &edited).unwrap_err();
    assert!(err.contains("SHA-256"), "{err}");

    let err = check_pin(pin, &original[..original.len() - 1]).unwrap_err();
    assert!(err.contains("byte length"), "{err}");
}

fn move_first_row(bytes: &[u8], key: &str, to: &str) -> Vec<u8> {
    let (line, rest) = str::from_utf8(bytes).unwrap().split_once('\n').unwrap();
    let mut row: Value = serde_json::from_str(line).unwrap();
    assert_ne!(text(&row, key).unwrap(), to);
    row[key] = json!(to);
    format!("{row}\n{rest}").into_bytes()
}

#[test]
fn recount_rejects_changed_subtotals_with_unchanged_row_counts() {
    let [cov, gaps, inv, open, owed] = PINS.map(load);
    let gaps = document(PINS[1].0, &gaps);
    let inv = document(PINS[2].0, &inv);
    let owed = document(PINS[4].0, &owed);
    inventory(&cov, &gaps, &inv).unwrap();
    obligations(&open, &owed).unwrap();

    // Test the recount itself: do not let a hash failure mask a counting error.
    let changed = move_first_row(&cov, "bucket", "loose");
    let err = inventory(&changed, &gaps, &inv).unwrap_err();
    assert!(err.starts_with("buckets:"), "{err}");

    let changed = move_first_row(&open, "paper", "006");
    let err = obligations(&changed, &owed).unwrap_err();
    assert!(err.starts_with("by_paper:"), "{err}");
}
