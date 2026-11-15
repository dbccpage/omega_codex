//! Replay the historical source-review package's integrity and record-shape checks.

use checks_g03::pyjson::J;
use codex_check_common::sha256_hex;
use std::path::Path;
use std::process::ExitCode;

const RECORDS: &str = "dag/derivations/integration/source_relevance_audit_2026_11_09";
const HISTORICAL_TOOLS: &str = "operations/cicd/archive/source_relevance_audit_2026_11_09";
const REVIEWS: [&str; 6] = [
    "simplex_normal_forms/review.json",
    "anomalon_code/anomalon_lean4.json",
    "anomalon_code/anomalon_rust.json",
    "cognitive_documentation/review.json",
    "libraries/coda_markdown.json",
    "libraries/ana_library.json",
];

fn files(doc: &J) -> Result<&[J], String> {
    match doc.get("files") {
        Some(J::Arr(items)) => Ok(items),
        _ => Err("Expected a files array".into()),
    }
}

fn read_under(root: &Path, rel: &str) -> Result<Vec<u8>, String> {
    let path = root.join(rel).canonicalize().map_err(|err| format!("{rel}: {err}"))?;
    if !path.starts_with(root) {
        return Err(format!("Path escapes package: {rel}"));
    }
    std::fs::read(path).map_err(|err| format!("{rel}: {err}"))
}

fn parse(bytes: &[u8]) -> Result<J, String> {
    J::parse(std::str::from_utf8(bytes).map_err(|err| err.to_string())?)
}

fn has_content(value: &J) -> bool {
    match value {
        J::Null => false,
        J::Bool(value) => *value,
        J::Num(value) => value.parse::<f64>().is_ok_and(|number| number != 0.0),
        J::Str(value) => !value.is_empty(),
        J::Arr(items) => !items.is_empty(),
        J::Obj(fields) => !fields.is_empty(),
    }
}

fn verify(root: &Path) -> Result<(usize, usize), String> {
    let records = root.join(RECORDS).canonicalize().map_err(|err| err.to_string())?;
    let tools = root.join(HISTORICAL_TOOLS).canonicalize().map_err(|err| err.to_string())?;
    let manifest = parse(&read_under(&records, "handoff_manifest.json")?)?;
    let entries = files(&manifest)?;
    for entry in entries {
        let path = entry.g("path").as_str().ok_or("Missing manifest path")?;
        let base = if path.ends_with(".py") { &tools } else { &records };
        let bytes = read_under(base, path)?;
        if entry.g("bytes").as_i64() != i64::try_from(bytes.len()).ok()
            || entry.g("sha256").as_str() != Some(sha256_hex(&bytes).as_str())
        {
            return Err(format!("Hash or size mismatch: {path}"));
        }
        if path.ends_with(".json") {
            parse(&bytes).map_err(|err| format!("{path}: {err}"))?;
        }
    }
    let mut count = 0;
    for path in REVIEWS {
        let review = parse(&read_under(&records, path)?)?;
        for item in files(&review)? {
            count += 1;
            let valid = match item.g("relevant").as_i64() {
                Some(1) => ["summary", "why_relevant"]
                    .iter()
                    .all(|name| has_content(item.g(name))),
                Some(0) => !item.has("summary") && !item.has("why_relevant"),
                _ => false,
            };
            if !valid {
                return Err(format!("Invalid relevance record in {path}"));
            }
        }
    }
    Ok((entries.len(), count))
}

fn main() -> ExitCode {
    match verify(&codex_check_common::repo_root()) {
        Ok((manifest_files, source_records)) => {
            println!("PASS {manifest_files} manifest files and {source_records} relevance records");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("FAIL {err}");
            ExitCode::FAILURE
        }
    }
}
