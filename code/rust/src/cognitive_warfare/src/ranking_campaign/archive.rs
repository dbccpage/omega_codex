use super::{encoded, sha256, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::Write,
    path::Path,
};

const PROTOCOL: &str = "dag/derivations/cw_migration/source/documentation/experiments/protocols/ranking_protocol.md";
const SNAPSHOT: &str =
    "dag/derivations/cw_migration/source/publication_records/evidence/ranking-publication-source-20261101";
const OUTPUTS: [&str; 6] = [
    "adjudication.jsonl",
    "diagnostics.jsonl",
    "model.json",
    "rows.jsonl",
    "summary.json",
    "tasks.json",
];
const LEGACY_SOURCES: &[&str] = &[
    "tests/test_ranking.py",
    "witnessed_decisions/core.py",
    "witnessed_decisions/ranking_experiment.py",
    "witnessed_decisions/ranking_tasks.py",
    "witnessed_decisions/ranking_worker.py",
];
const NATIVE_SOURCES: &[&str] = &[
    "code/rust/Cargo.toml",
    "code/rust/Cargo.lock",
    "code/rust/src/cognitive_warfare/Cargo.toml",
    "code/rust/src/cognitive_warfare/src/ranking_campaign/strict_json.rs",
    "code/rust/src/cognitive_warfare/src/bin/ranking_experiment.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions/canonical_json.rs",
    "code/rust/src/cognitive_warfare/src/lib.rs",
    "code/rust/src/cognitive_warfare/src/process_clock.rs",
    "code/rust/src/cognitive_warfare/src/ranking_campaign.rs",
    "code/rust/src/cognitive_warfare/src/ranking_campaign/accounts.rs",
    "code/rust/src/cognitive_warfare/src/ranking_campaign/archive.rs",
    "code/rust/src/cognitive_warfare/src/ranking_campaign/replay.rs",
    "code/rust/src/cognitive_warfare/src/ranking_campaign/worker.rs",
    "code/rust/src/cognitive_warfare/src/ranking_tasks.rs",
    "code/rust/src/cognitive_warfare/src/ranking_trial.rs",
    "code/rust/src/cognitive_warfare/src/ranking_worker.rs",
    "code/rust/src/cognitive_warfare/src/recorded_random.rs",
    "code/rust/src/cognitive_warfare/tests/ranking_public_features.rs",
    PROTOCOL,
];

#[derive(Deserialize)]
struct Manifest {
    source_sha256: BTreeMap<String, String>,
    output_sha256: BTreeMap<String, String>,
}

pub(super) fn new_directory(directory: &Path) -> Result<()> {
    if let Some(parent) = directory.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(directory)?;
    Ok(())
}

pub(super) fn json_line(out: &mut impl Write, value: &Value) -> Result<()> {
    out.write_all(encoded(value)?.as_bytes())?;
    out.write_all(b"\n")?;
    Ok(())
}

pub(super) fn write_value(directory: &Path, name: &str, value: &Value) -> Result<()> {
    json_line(&mut File::create_new(directory.join(name))?, value)
}

fn hashes<'a>(
    root: &Path,
    sources: impl IntoIterator<Item = &'a str>,
) -> Result<BTreeMap<&'a str, String>> {
    sources
        .into_iter()
        .map(|name| Ok((name, sha256(&fs::read(root.join(name))?))))
        .collect()
}

pub(super) fn write_manifest(root: &Path, directory: &Path, command: &[String]) -> Result<()> {
    let manifest = json!({
        "command": command,
        "source_sha256": hashes(root, NATIVE_SOURCES.iter().copied())?,
        "output_sha256": hashes(directory, OUTPUTS)?,
    });
    write_value(directory, "manifest.json.tmp", &manifest)?;
    fs::rename(
        directory.join("manifest.json.tmp"),
        directory.join("manifest.json"),
    )?;
    Ok(())
}

fn verify_sources(root: &Path, hashes: &BTreeMap<String, String>) -> Result<()> {
    let snapshot = root.join(SNAPSHOT);
    let mut drift = None;
    for (base, mut expected) in [
        (root, NATIVE_SOURCES.to_vec()),
        (
            root,
            LEGACY_SOURCES.iter().copied().chain([PROTOCOL]).collect(),
        ),
        (
            &snapshot,
            LEGACY_SOURCES
                .iter()
                .copied()
                .chain(["docs/ranking_protocol.md"])
                .collect(),
        ),
    ] {
        expected.sort_unstable();
        if !hashes
            .keys()
            .map(String::as_str)
            .eq(expected.iter().copied())
        {
            continue;
        }
        let mut differing = None;
        for name in expected {
            if sha256(&fs::read(base.join(name))?) != hashes[name] {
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
            |name| format!("source/output drift: {name}"),
        )
        .into())
}

pub(super) fn verified_outputs(
    root: &Path,
    directory: &Path,
) -> Result<BTreeMap<&'static str, Vec<u8>>> {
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
    OUTPUTS
        .into_iter()
        .map(|name| {
            let bytes = fs::read(directory.join(name))?;
            if sha256(&bytes) != manifest.output_sha256[name] {
                return Err(format!("source/output drift: {name}").into());
            }
            Ok((name, bytes))
        })
        .collect()
}

pub(super) fn parse_lines(bytes: &[u8]) -> Result<Vec<Value>> {
    let mut remaining = bytes;
    let mut rows = Vec::new();
    while !remaining.is_empty() {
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
        rows.push(serde_json::from_slice(line)?);
        remaining = rest;
    }
    Ok(rows)
}
