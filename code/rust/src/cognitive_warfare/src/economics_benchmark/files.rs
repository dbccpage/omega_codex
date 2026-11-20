use super::{encoded, run, sha256, validate_records, ReplayReport, Result};
use serde::Deserialize;
use serde_json::{json, Number, Value};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{BufWriter, Write},
    path::{Path, PathBuf},
};

const PROTOCOL: &str = "dag/derivations/cw_migration/source/documentation/experiments/protocols/economics_protocol.md";
const SNAPSHOT: &str = "dag/derivations/cw_migration/source/publication_records/evidence/economics-v3-source-20261101";
const OUTPUTS: [&str; 3] = ["artifacts.jsonl", "rows.jsonl", "summary.json"];

#[derive(Deserialize)]
struct Manifest {
    source_sha256: BTreeMap<String, String>,
    output_sha256: BTreeMap<String, String>,
}

fn add_sources(
    root: &Path,
    folder: &str,
    extensions: &[&str],
    files: &mut Vec<PathBuf>,
) -> Result<()> {
    let start = root.join(folder);
    if !start.is_dir() {
        return Ok(());
    }
    let mut directories = vec![start];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            if matches!(
                entry.file_name().to_str(),
                Some(".lake" | "target" | "__pycache__")
            ) {
                continue;
            }
            let path = entry.path();
            if entry.file_type()?.is_dir() {
                directories.push(path);
            } else if path
                .extension()
                .and_then(|ext| ext.to_str())
                .is_some_and(|ext| extensions.contains(&ext))
            {
                files.push(path);
            }
        }
    }
    Ok(())
}

fn inventory(root: &Path, folders: &[(&str, &[&str])], fixed: &[&str]) -> Result<Vec<String>> {
    let mut files = Vec::new();
    for (folder, extensions) in folders {
        add_sources(root, folder, extensions, &mut files)?;
    }
    files.extend(fixed.iter().map(|file| root.join(file)));
    let mut names = files
        .iter()
        .map(|path| {
            Ok(path
                .strip_prefix(root)?
                .to_str()
                .ok_or("non-Unicode source path")?
                .replace('\\', "/"))
        })
        .collect::<Result<Vec<_>>>()?;
    names.sort_unstable();
    Ok(names)
}

fn native_inventory(root: &Path) -> Result<Vec<String>> {
    inventory(
        root,
        &[
            ("code/rust/src/cognitive_warfare/src", &["rs", "json"]),
            ("code/rust/src/cognitive_warfare/tests", &["rs", "json"]),
            ("lean4", &["lean"]),
        ],
        &["code/rust/src/cognitive_warfare/Cargo.toml", "code/rust/Cargo.toml", "code/rust/Cargo.lock", PROTOCOL],
    )
}

fn legacy_inventory(root: &Path, lean: &str, protocol: &str) -> Result<Vec<String>> {
    inventory(
        root,
        &[
            ("witnessed_decisions", &["py", "lean"]),
            ("tests", &["py", "lean"]),
            (lean, &["py", "lean"]),
        ],
        &[protocol],
    )
}

fn hash_files(
    root: &Path,
    names: impl IntoIterator<Item = String>,
) -> Result<BTreeMap<String, String>> {
    names
        .into_iter()
        .map(|name| {
            let hash = sha256(&fs::read(root.join(&name))?);
            Ok((name, hash))
        })
        .collect()
}

fn verify_sources(root: &Path, hashes: &BTreeMap<String, String>) -> Result<()> {
    // Older receipts may be replayed against their preserved source snapshot.
    // Match the complete inventory before reading any path from the manifest.
    let recorded = hashes.keys();
    let snapshot = root.join(SNAPSHOT);
    let candidates = [
        (root, native_inventory(root)?),
        (root, legacy_inventory(root, "lean4", PROTOCOL)?),
        (
            &snapshot,
            legacy_inventory(&snapshot, "lean", "docs/economics_protocol.md")?,
        ),
    ];
    let mut drift = None;
    for (source_root, expected) in candidates {
        if !expected.iter().eq(recorded.clone()) {
            continue;
        }
        let mut differing = None;
        for name in expected {
            if sha256(&fs::read(source_root.join(&name))?) != hashes[&name] {
                differing = Some(name);
                break;
            }
        }
        if let Some(name) = differing {
            drift = Some(name);
        } else {
            return Ok(());
        }
    }
    Err(drift
        .map_or_else(
            || "source inventory".to_owned(),
            |name| format!("source drift: {name}"),
        )
        .into())
}

fn json_lines(bytes: &[u8]) -> impl Iterator<Item = &[u8]> {
    let mut remaining = bytes;
    std::iter::from_fn(move || {
        if remaining.is_empty() {
            return None;
        }
        let length = remaining
            .iter()
            .position(|&byte| matches!(byte, b'\r' | b'\n'))
            .map_or(remaining.len(), |at| {
                if remaining.get(at..at + 2) == Some(b"\r\n") {
                    at + 2
                } else {
                    at + 1
                }
            });
        let (line, rest) = remaining.split_at(length);
        remaining = rest;
        Some(line)
    })
}

fn json_line(file: &mut impl Write, item: &Value) -> Result<()> {
    file.write_all(&encoded(item)?)?;
    file.write_all(b"\n")?;
    Ok(())
}

/// Export a complete immutable run. A failed run leaves no completion manifest.
pub fn write_run(
    root: &Path,
    directory: &Path,
    repetitions: usize,
    seed: &Number,
    states: &[i64],
    command: &[String],
) -> Result<Value> {
    if let Some(parent) = directory.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(directory)?;
    let mut artifacts = BufWriter::new(File::create_new(directory.join(OUTPUTS[0]))?);
    let mut report = run(root, repetitions, seed, states, |line| {
        artifacts.write_all(line)
    })?;
    artifacts.flush()?;
    drop(artifacts);
    let Some(Value::Array(rows)) = report
        .as_object_mut()
        .and_then(|report| report.remove("rows"))
    else {
        return Err("benchmark returned no rows".into());
    };
    let mut row_file = BufWriter::new(File::create_new(directory.join(OUTPUTS[1]))?);
    for row in rows {
        json_line(&mut row_file, &row)?;
    }
    row_file.flush()?;
    drop(row_file);
    json_line(&mut File::create_new(directory.join(OUTPUTS[2]))?, &report)?;
    let manifest = json!({
        "command": command,
        "source_sha256": hash_files(root, native_inventory(root)?)?,
        "output_sha256": hash_files(directory, OUTPUTS.map(str::to_owned))?,
    });
    let temporary = directory.join("manifest.json.tmp");
    json_line(&mut File::create_new(&temporary)?, &manifest)?;
    fs::rename(temporary, directory.join("manifest.json"))?;
    Ok(report["summary"].clone())
}

/// Verify source/output custody and then replay the recorded design and every row.
pub fn replay(root: &Path, directory: &Path) -> Result<ReplayReport> {
    let manifest: Manifest = serde_json::from_slice(&fs::read(directory.join("manifest.json"))?)?;
    verify_sources(root, &manifest.source_sha256)?;
    if !manifest
        .output_sha256
        .keys()
        .map(String::as_str)
        .eq(OUTPUTS)
    {
        return Err("output inventory".into());
    }
    let read = |name| -> Result<Vec<u8>> {
        let bytes = fs::read(directory.join(name))?;
        if sha256(&bytes) != manifest.output_sha256[name] {
            return Err(format!("output tampering: {name}").into());
        }
        Ok(bytes)
    };
    let artifacts = read(OUTPUTS[0])?;
    let rows = read(OUTPUTS[1])?;
    let summary = read(OUTPUTS[2])?;
    let rows = json_lines(&rows)
        .map(serde_json::from_slice)
        .collect::<serde_json::Result<Vec<_>>>()?;
    let artifacts: Vec<_> = json_lines(&artifacts).collect();
    validate_records(root, &serde_json::from_slice(&summary)?, &rows, &artifacts)
}
