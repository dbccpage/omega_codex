use super::{sha256, strict_json, Result};
use serde::Serialize;
use serde_json::{json, Value};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashSet},
    fs,
    path::Path,
};

const CATALOGUES: [&str; 3] = [
    "documentation/basis_cognitive_exploits.jsonl",
    "documentation/basis_cognitive_warfare.jsonl",
    "documentation/basis_cognitive_science.jsonl",
];

const TOPICS: &[(&str, &[&str])] = &[
    (
        "Dunning-Kruger Weaponization",
        &["dunning-kruger weaponization"],
    ),
    (
        "Emotional Granularity Reduction",
        &["emotional granularity reduction"],
    ),
    (
        "Procedural Legitimacy Theater",
        &["procedural legitimacy theater"],
    ),
    (
        "Detection Theater",
        &["detection theater", "detection theatre"],
    ),
    (
        "Bias Awareness Weaponization",
        &["bias awareness weaponization", "cognitive bias awareness"],
    ),
    ("Defensive Exhaustion", &["defensive exhaustion"]),
    ("Paranoia Induction", &["paranoia induction"]),
    ("Metacognitive Overload", &["metacognitive overload"]),
    ("Expertise Paradox", &["expertise paradox"]),
    (
        "Reality Testing",
        &["reality testing exploits", "reality testing disruption"],
    ),
    ("Embodiment Bypass", &["embodiment bypass"]),
    ("Helper/Savior", &["helper/savior", "helper/saviour"]),
    (
        "Curiosity/Knowledge",
        &["curiosity/knowledge", "curiosity override"],
    ),
    ("Analysis Paralysis", &["analysis paralysis"]),
    ("Hybrid Human-AI", &["hybrid human-ai", "hybrid human–ai"]),
    (
        "Collective Intelligences",
        &["collective intelligences", "collective intelligence"],
    ),
    ("Algorithmic Processes", &["algorithmic processes"]),
    ("Recursive Meta-Processes", &["recursive meta-processes"]),
    ("Phi Reduction", &["phi reduction", "φ reduction"]),
    ("Prior Hijacking", &["prior hijacking"]),
    ("Order Effects", &["order effects", "order effect"]),
    ("Frame Warfare", &["frame warfare"]),
    ("Cognitive Kill Chain", &["cognitive kill chain"]),
    ("OODA", &["ooda"]),
    (
        "Cognitive Immune Suppression",
        &["cognitive immune suppression"],
    ),
    ("Full Spectrum Dominance", &["full spectrum dominance"]),
];

#[derive(Debug)]
struct Row {
    line: usize,
    value: Value,
}

impl Row {
    fn decode(line: usize, text: &str) -> Result<Self> {
        let value = strict_json::parse(text)?;
        let edges = value["edges"].as_array();
        if !value["uid"].as_str().is_some_and(|uid| !blank(uid))
            || !value["properties"].is_object()
            || edges.is_none()
        {
            return Err("expected uid, properties object, edges list".into());
        }
        if edges
            .into_iter()
            .flatten()
            .any(|edge| !edge["target_uid"].is_string())
        {
            return Err("expected edge target_uid".into());
        }
        Ok(Self { line, value })
    }

    fn uid(&self) -> &str {
        self.value["uid"].as_str().expect("validated UID")
    }

    fn targets(&self) -> impl Iterator<Item = &str> {
        self.value["edges"]
            .as_array()
            .expect("validated edges")
            .iter()
            .map(|edge| edge["target_uid"].as_str().expect("validated edge target"))
    }

    fn titles(&self) -> String {
        let properties = &self.value["properties"];
        let titles = [
            text_value(self.value.get("label")),
            text_value(properties.get("name")),
            text_value(properties.get("framework_name")),
            text_value(properties.get("type_name")),
        ];
        titles
            .iter()
            .map(|title| title.as_ref())
            .collect::<Vec<_>>()
            .join(" ")
    }
}

fn text_value(value: Option<&Value>) -> Cow<'_, str> {
    match value {
        None => Cow::Borrowed(""),
        Some(Value::String(text)) => Cow::Borrowed(text),
        Some(Value::Null) => Cow::Borrowed("None"),
        Some(Value::Bool(true)) => Cow::Borrowed("True"),
        Some(Value::Bool(false)) => Cow::Borrowed("False"),
        Some(value) => Cow::Owned(value.to_string()),
    }
}

pub(super) fn blank(text: &str) -> bool {
    text.chars()
        .all(|c| c.is_whitespace() || matches!(c, '\x1c'..='\x1f'))
}

fn decode_rows(path: &Path, bytes: &[u8]) -> Result<Vec<Row>> {
    let text = std::str::from_utf8(bytes)?;
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let normalized = text.replace("\r\n", "\n");
    let name = path
        .file_name()
        .unwrap_or(path.as_os_str())
        .to_string_lossy();
    // Preserve the archived reader's splitlines numbering, including blank lines.
    let rows = normalized
        .split([
            '\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u{85}', '\u{2028}', '\u{2029}',
        ])
        .enumerate()
        .filter(|(_, text)| !blank(text))
        .map(|(offset, text)| {
            let line = offset + 1;
            Row::decode(line, text).map_err(|error| format!("{name}:{line}: {error}").into())
        })
        .collect::<Result<Vec<_>>>()?;
    if rows.is_empty() {
        return Err(format!("empty catalogue: {}", path.display()).into());
    }
    Ok(rows)
}

struct Catalogue {
    name: &'static str,
    digest: String,
    rows: Vec<Row>,
}

impl Catalogue {
    fn read(root: &Path, name: &'static str) -> Result<Self> {
        let path = root.join(name);
        let bytes = fs::read(&path)?;
        let rows = decode_rows(&path, &bytes)?;
        Ok(Self {
            name,
            digest: sha256(&bytes),
            rows,
        })
    }
}

fn summarize(rows: &[Row]) -> Result<Value> {
    let mut variants = BTreeMap::<_, HashSet<_>>::new();
    for row in rows {
        variants
            .entry(row.uid())
            .or_default()
            .insert(serde_json::to_string(&row.value)?);
    }
    let conflicts: Vec<_> = variants
        .iter()
        .filter_map(|(&uid, bodies)| (bodies.len() > 1).then_some(uid))
        .collect();
    Ok(json!({
        "records": rows.len(),
        "distinct_uids": variants.len(),
        "duplicate_uid_occurrences": rows.len() - variants.len(),
        "extra_distinct_bodies_with_same_uid": variants.values().map(|bodies| bodies.len() - 1).sum::<usize>(),
        "conflicting_uids": conflicts.len(),
        "conflict_examples": &conflicts[..conflicts.len().min(5)],
    }))
}

// Full case folding where it can affect the declared alias alphabet. The remaining
// Unicode fold differences contain no characters that belong to these aliases.
fn fold(text: &str) -> String {
    let mut folded = String::with_capacity(text.len());
    for c in text.chars() {
        let special = match c {
            'ß' | 'ẞ' => "ss",
            'ŉ' => "ʼn",
            'ſ' => "s",
            'ǰ' => "j\u{030c}",
            'ϕ' => "φ",
            'ẖ' => "h\u{0331}",
            'ẗ' => "t\u{0308}",
            'ẘ' => "w\u{030a}",
            'ẙ' => "y\u{030a}",
            'ẚ' => "aʾ",
            'ﬀ' => "ff",
            'ﬁ' => "fi",
            'ﬂ' => "fl",
            'ﬃ' => "ffi",
            'ﬄ' => "ffl",
            'ﬅ' | 'ﬆ' => "st",
            _ => {
                folded.extend(c.to_lowercase());
                continue;
            }
        };
        folded.push_str(special);
    }
    folded
}

#[derive(Serialize)]
struct Sample<'a> {
    path: &'static str,
    line: usize,
    uid: &'a str,
}

#[derive(Default)]
struct Matches<'a> {
    occurrences: usize,
    distinct: HashSet<(&'static str, &'a str)>,
    samples: Vec<Sample<'a>>,
}

impl<'a> Matches<'a> {
    fn record(&mut self, path: &'static str, row: &'a Row) {
        let uid = row.uid();
        self.occurrences += 1;
        self.distinct.insert((path, uid));
        if self.samples.len() < 3 {
            self.samples.push(Sample {
                path,
                line: row.line,
                uid,
            });
        }
    }
}

struct Topic<'a> {
    aliases: &'static [&'static str],
    named: Matches<'a>,
    text: Matches<'a>,
}

impl Topic<'_> {
    fn report(&self) -> Value {
        let interpretation = match (self.named.occurrences, self.text.occurrences) {
            (1.., _) => "named_record_present",
            (_, 1..) => "text_mention_only",
            _ => "not_found_by_declared_aliases",
        };
        json!({
            "aliases": self.aliases,
            "named": self.named.samples,
            "named_occurrences": self.named.occurrences,
            "named_distinct_file_uids": self.named.distinct.len(),
            "text": self.text.samples,
            "text_occurrences": self.text.occurrences,
            "text_distinct_file_uids": self.text.distinct.len(),
            "interpretation": interpretation,
        })
    }
}

pub(super) fn audit(root: &Path) -> Result<Value> {
    let tables: Vec<_> = CATALOGUES
        .iter()
        .map(|name| Catalogue::read(root, name))
        .collect::<Result<_>>()?;
    let all_uids: HashSet<_> = tables
        .iter()
        .flat_map(|table| table.rows.iter().map(Row::uid))
        .collect();
    let mut topics: BTreeMap<_, _> = TOPICS
        .iter()
        .map(|&(name, aliases)| {
            (
                name,
                Topic {
                    aliases,
                    named: Matches::default(),
                    text: Matches::default(),
                },
            )
        })
        .collect();
    let mut files = BTreeMap::new();
    for table in &tables {
        let mut report = summarize(&table.rows)?;
        let missing: BTreeSet<_> = table
            .rows
            .iter()
            .flat_map(Row::targets)
            .filter(|target| !all_uids.contains(*target))
            .collect();
        report["sha256"] = json!(table.digest);
        report["edge_targets_outside_three_file_uid_scope"] = json!(missing.len());
        report["external_or_unresolved_target_examples"] =
            json!(missing.iter().take(5).collect::<Vec<_>>());
        files.insert(table.name, report);
        for row in &table.rows {
            let titles = fold(&row.titles());
            let body = fold(&serde_json::to_string(&row.value)?);
            for topic in topics.values_mut() {
                if topic.aliases.iter().any(|alias| titles.contains(alias)) {
                    topic.named.record(table.name, row);
                } else if topic.aliases.iter().any(|alias| body.contains(alias)) {
                    topic.text.record(table.name, row);
                }
            }
        }
    }
    let coverage: BTreeMap<_, _> = topics
        .iter()
        .map(|(&name, topic)| (name, topic.report()))
        .collect();
    Ok(json!({
        "format": "cogwar-scoped-audit/1",
        "scope": "Three imported catalogues only; aliases are lexical candidates, not semantic completeness or scientific validation. Samples limited to three per match class.",
        "files": files,
        "coverage": coverage,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicates_keep_conflicts_instead_of_last_writer_wins() {
        let rows = decode_rows(
            Path::new("catalogue.jsonl"),
            br#"
{"uid":"x","properties":{"value":18446744073709551616},"edges":[]}
{"properties":{"value":18446744073709551616},"edges":[],"uid":"x"}
{"uid":"x","properties":{"value":18446744073709551617},"edges":[]}
"#,
        )
        .unwrap();
        assert_eq!(
            summarize(&rows).unwrap(),
            json!({
                "records": 3,
                "distinct_uids": 1,
                "duplicate_uid_occurrences": 2,
                "extra_distinct_bodies_with_same_uid": 1,
                "conflicting_uids": 1,
                "conflict_examples": ["x"],
            })
        );
    }

    #[test]
    fn bad_rows_cannot_shrink_the_denominator() {
        for text in [
            "",
            "{",
            "{}",
            "[]",
            r#"{"uid":"a","uid":"b"}"#,
            r#"{"uid":"a","properties":{},"edges":[null]}"#,
            r#"{"uid":"a","properties":{"p":NaN},"edges":[]}"#,
            r#"{"uid":"a","properties":{"p":1,"\u0070":2},"edges":[]}"#,
        ] {
            assert!(
                decode_rows(Path::new("catalogue.jsonl"), text.as_bytes()).is_err(),
                "{text}"
            );
        }
    }

    #[test]
    fn unicode_aliases_and_jsonl_line_numbers_are_preserved() {
        assert_eq!(
            fold("ANALYSIS PARALYſIS; ϕ REDUCTION"),
            "analysis paralysis; φ reduction"
        );
        let rows = decode_rows(
            Path::new("catalogue.jsonl"),
            b"\xef\xbb\xbf\r\n\r\n{\"uid\":\"a\",\"properties\":{},\"edges\":[]}\r\n",
        )
        .unwrap();
        assert_eq!(rows[0].line, 3);
    }
}
