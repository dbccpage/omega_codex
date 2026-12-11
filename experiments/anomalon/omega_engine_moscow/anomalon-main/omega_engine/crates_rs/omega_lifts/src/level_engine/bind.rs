//! The Level Engine binding layer: `bindings/L<NNN>.json`. AuthorityEffect: None.
//!
//! Port of the decisions in the Level Engine's `bind.py`. The binding is the
//! only place a level number appears. The ladder row is bound by the SHA-256
//! of its bytes (the line whose first field is the level, without its line
//! ending) in the authenticated packaged table. Python supplies the level
//! tables, the table bytes, the registries and each challenge's fixture rows;
//! this module orders the records, checks the pins, computes the digests,
//! writes the binding documents and compares them with the committed files.

use std::collections::BTreeMap;
use std::path::Path;

use serde_json::{json, Map, Value};

use super::pyjson::{self, Refusal};
use super::pyval::{py_eq, py_str};

const ROW_DEFINITION: &str =
    "bytes of the line whose first field is the level, without its line ending";

fn refuse(code: &str, detail: impl Into<String>) -> Refusal {
    Refusal::new(code, detail)
}

/// One record the engine binds: its tag, level, metadata and whether it is a
/// research-tree replay.
#[derive(Debug, Clone, PartialEq)]
pub struct Record {
    pub tag: String,
    pub level: i64,
    pub tree: bool,
    pub meta: Value,
}

pub fn record_tag(level: i64, tree: bool) -> String {
    format!("{}{level:03}", if tree { 'T' } else { 'L' })
}

fn level_table(doc: &Value, name: &str) -> Result<Vec<(i64, Value)>, Refusal> {
    let fields = doc
        .as_object()
        .ok_or_else(|| refuse("BINDING_TABLE", format!("{name} is a dict")))?;
    fields
        .iter()
        .map(|(k, v)| {
            k.parse::<i64>()
                .map(|level| (level, v.clone()))
                .map_err(|_| refuse("BINDING_TABLE", format!("{name} key {k} is not a level")))
        })
        .collect()
}

/// Every record in level order, the first (`L`) before the replay (`T`).
pub fn records(levels: &Value, tree_replays: &Value) -> Result<Vec<Record>, Refusal> {
    let levels = level_table(levels, "LEVELS")?;
    let trees = level_table(tree_replays, "TREE_REPLAYS")?;
    let mut clash: Vec<i64> = trees
        .iter()
        .filter(|(lv, _)| {
            levels
                .iter()
                .any(|(l, m)| l == lv && m.get("kernel") == Some(&json!("replay")))
        })
        .map(|(lv, _)| *lv)
        .collect();
    clash.sort();
    if !clash.is_empty() {
        let shown: Vec<String> = clash.iter().map(|l| l.to_string()).collect();
        return Err(refuse(
            "REPLAY_KEY_CLASH",
            format!(
                "levels [{}] already replay under the replayed-evidence key",
                shown.join(", ")
            ),
        ));
    }
    let mut out: Vec<Record> = levels
        .into_iter()
        .map(|(level, meta)| Record {
            tag: record_tag(level, false),
            level,
            tree: false,
            meta,
        })
        .chain(trees.into_iter().map(|(level, meta)| Record {
            tag: record_tag(level, true),
            level,
            tree: true,
            meta,
        }))
        .collect();
    out.sort_by(|a, b| (a.level, &a.tag).cmp(&(b.level, &b.tag)));
    Ok(out)
}

/// The authenticated table's historical identity: `(commit, path)`.
pub fn table_identity(
    pins: &Value,
    active: &Value,
    table: &[u8],
) -> Result<(String, String), Refusal> {
    let reference = pins
        .pointer("/read_only_references/the_symbol_game")
        .ok_or_else(|| refuse("STAGE_TABLE_PIN_MISMATCH", "no read-only table reference"))?;
    let digest_ok = py_eq(
        Some(&json!(pyjson::sha256_tag(table))),
        active.get("sha256"),
    );
    let commit_ok = py_eq(reference.get("commit"), active.get("pin_commit"));
    if !digest_ok || !commit_ok {
        return Err(refuse("STAGE_TABLE_PIN_MISMATCH", ""));
    }
    let commit = reference.get("commit").map(py_str).unwrap_or_default();
    let path = reference.get("table_path").map(py_str).unwrap_or_default();
    Ok((commit, path))
}

/// `sha256:` of the line whose first field is the level, without its line ending.
pub fn row_digest(table: &[u8], level: i64) -> Result<String, Refusal> {
    let want = level.to_string();
    for line in table.split(|b| *b == b'\n') {
        let first = line.split(|b| *b == b'|').next().unwrap_or(&[]);
        if first == want.as_bytes() {
            let mut end = line.len();
            while end > 0 && line[end - 1] == b'\r' {
                end -= 1;
            }
            return Ok(pyjson::sha256_tag(&line[..end]));
        }
    }
    Err(refuse(
        "ROW_NOT_FOUND",
        format!("no ladder row for level {level}"),
    ))
}

/// Target roles by fixture id, from the `(fixture id, role)` rows.
pub fn fixture_roles(rows: &Value) -> Result<Map<String, Value>, Refusal> {
    let rows = rows
        .as_array()
        .ok_or_else(|| refuse("FIXTURE_ROWS", "fixture rows are a list"))?;
    let mut out = Map::new();
    let mut near = 0;
    for row in rows {
        let pair = row
            .as_array()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| refuse("FIXTURE_ROWS", "a row is a pair"))?;
        let (fid, role) = (py_str(&pair[0]), py_str(&pair[1]));
        let tag = match role.as_str() {
            "positive" => "pos".to_owned(),
            "own_negative" => "own-neg".to_owned(),
            "near_miss" => {
                near += 1;
                format!("near-miss-{near}")
            }
            "mutation" => "mut-1".to_owned(),
            "extra" => format!("extra-{fid}"),
            other => return Err(refuse("UNKNOWN_FIXTURE_ROLE", other.to_owned())),
        };
        out.insert(fid, json!(tag));
    }
    Ok(out)
}

/// The registered checker id for a level, if any (the least id).
pub fn checker_for(checkers: &Value, level: i64) -> Option<String> {
    let fields = checkers.as_object()?;
    let mut found: Vec<&String> = fields
        .iter()
        .filter(|(_, v)| py_eq(v.get("level"), Some(&json!(level))))
        .map(|(k, _)| k)
        .collect();
    found.sort();
    found.first().map(|s| (*s).clone())
}

/// The binding's `target`: the checker of record, checked against the entry's digest.
pub fn target(checkers: &Value, level: i64, entry_sha256: Option<&str>) -> Result<Value, Refusal> {
    let Some(id) = checker_for(checkers, level) else {
        return Ok(json!({"checker": null, "status": "NEEDS_TARGET_CHECKER"}));
    };
    let value = &checkers[&id];
    let actual = entry_sha256.map(|s| format!("sha256:{s}"));
    if !py_eq(actual.map(Value::String).as_ref(), value.get("sha256")) {
        return Err(refuse("CHECKER_REGISTRY_DIGEST_MISMATCH", ""));
    }
    let mut checker = Map::new();
    for key in ["commit", "id", "path", "sha256"] {
        checker.insert(
            key.to_owned(),
            value
                .get(key)
                .cloned()
                .ok_or_else(|| refuse("CHECKER_REGISTRY", key))?,
        );
    }
    Ok(json!({"checker": checker, "status": "CHECKER_OF_RECORD", "registry_version": 2}))
}

pub struct BindInputs<'a> {
    pub commit: &'a str,
    pub path: &'a str,
    pub table: &'a [u8],
    pub fixture_rows: &'a Value,
    pub checkers: &'a Value,
    pub checker_sha256: &'a Value,
}

/// One binding document.
pub fn binding(record: &Record, inputs: &BindInputs<'_>) -> Result<Value, Refusal> {
    let meta = &record.meta;
    let cid = meta.get("challenge_id").map(py_str).unwrap_or_default();
    let rows = inputs
        .fixture_rows
        .get(&cid)
        .ok_or_else(|| refuse("FIXTURE_ROWS", format!("no rows for {cid}")))?;
    let entry = inputs
        .checker_sha256
        .get(record.level.to_string())
        .and_then(Value::as_str);
    let mut doc = Map::new();
    if record.tree {
        doc.insert("custody".into(), json!("research_tree"));
        doc.insert(
            "trees".into(),
            meta.get("trees").cloned().unwrap_or(Value::Null),
        );
    }
    for key in ["answer_type", "challenge_id", "kernel"] {
        doc.insert(key.into(), meta.get(key).cloned().unwrap_or(Value::Null));
    }
    doc.insert("authority_effect".into(), json!("None"));
    doc.insert("fixture_roles".into(), Value::Object(fixture_roles(rows)?));
    doc.insert("level".into(), json!(record.level));
    doc.insert(
        "row".into(),
        json!({
        "commit": inputs.commit, "row_definition": ROW_DEFINITION,
        "row_sha256": row_digest(inputs.table, record.level)?, "table_path": inputs.path,
        "table_sha256": pyjson::sha256_tag(inputs.table)}),
    );
    doc.insert("schema".into(), json!("level-engine.binding.v2"));
    doc.insert(
        "target".into(),
        target(inputs.checkers, record.level, entry)?,
    );
    Ok(Value::Object(doc))
}

/// Build every binding; with `committed_root`, compare each with its committed file.
pub fn build(
    records: &[Record],
    inputs: &BindInputs<'_>,
    committed_root: Option<&Path>,
) -> Result<(BTreeMap<String, String>, Vec<String>), Refusal> {
    let mut bindings = BTreeMap::new();
    let mut drift = Vec::new();
    for record in records {
        let bytes = pyjson::dumps(&binding(record, inputs)?)?;
        if let Some(root) = committed_root {
            let dest = root.join(format!("{}.json", record.tag));
            if std::fs::read(&dest).ok().as_deref() != Some(bytes.as_slice()) {
                drift.push(record.tag.clone());
            }
        }
        bindings.insert(
            record.tag.clone(),
            String::from_utf8(bytes).map_err(|e| refuse("BINDING_BYTES", e.to_string()))?,
        );
    }
    Ok((bindings, drift))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_are_bound_by_their_bytes() {
        let table = b"level|row\n3|three\r\n10|ten\n";
        assert_eq!(
            row_digest(table, 3).unwrap(),
            pyjson::sha256_tag(b"3|three")
        );
        assert_eq!(row_digest(table, 4).unwrap_err().code, "ROW_NOT_FOUND");
    }

    #[test]
    fn records_order_and_clash() {
        let levels = json!({"2": {"kernel": "replay"}, "1": {"kernel": "x"}});
        let trees = json!({"1": {"kernel": "replay"}});
        let tags: Vec<String> = records(&levels, &trees)
            .unwrap()
            .into_iter()
            .map(|r| r.tag)
            .collect();
        assert_eq!(tags, vec!["L001", "T001", "L002"]);
        assert_eq!(
            records(&levels, &json!({"2": {}})).unwrap_err().code,
            "REPLAY_KEY_CLASH"
        );
    }

    #[test]
    fn roles_and_targets() {
        let rows = json!([
            ["pos", "positive"],
            ["a", "near_miss"],
            ["b", "near_miss"],
            ["x", "extra"],
            ["m", "mutation"]
        ]);
        let roles = fixture_roles(&rows).unwrap();
        assert_eq!(roles["b"], json!("near-miss-2"));
        assert_eq!(roles["x"], json!("extra-x"));
        assert_eq!(
            fixture_roles(&json!([["q", "other"]])).unwrap_err().code,
            "UNKNOWN_FIXTURE_ROLE"
        );
        let checkers = json!({"stage_003": {"level": 3, "sha256": "sha256:ab", "commit": "c", "id": "stage_003", "path": "p"}});
        assert_eq!(
            target(&checkers, 4, None).unwrap()["status"],
            json!("NEEDS_TARGET_CHECKER")
        );
        assert_eq!(
            target(&checkers, 3, Some("ab")).unwrap()["status"],
            json!("CHECKER_OF_RECORD")
        );
        assert_eq!(
            target(&checkers, 3, Some("cd")).unwrap_err().code,
            "CHECKER_REGISTRY_DIGEST_MISMATCH"
        );
    }

    #[test]
    fn the_table_pin_is_checked() {
        let pins = json!({"read_only_references": {"the_symbol_game": {"commit": "c", "table_path": "t"}}});
        let table = b"1|a\n";
        let active = json!({"sha256": pyjson::sha256_tag(table), "pin_commit": "c"});
        assert_eq!(
            table_identity(&pins, &active, table).unwrap(),
            ("c".to_owned(), "t".to_owned())
        );
        assert_eq!(
            table_identity(&pins, &active, b"2|b\n").unwrap_err().code,
            "STAGE_TABLE_PIN_MISMATCH"
        );
    }
}
