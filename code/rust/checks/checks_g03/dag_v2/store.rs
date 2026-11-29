//! Store reader seam (`FsStoreReader` & `MemoryStoreReader`) and sharded DAG v2 loader.

use crate::dag_v2::hash::{fs_stem, shard_prefix};
use crate::dag_v2::model::{
    ArtifactLocator, DagNodeV2, EdgeTermsDoc, EdgeTransitionV2, GateError, ManifestV2, SubjectSystemDef,
    VerifyOptions, VocabularyEntry,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Clone)]
pub struct RustCheckRun {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub skipped: usize,
}

pub trait StoreReader {
    fn repo_root(&self) -> &Path;
    fn dag_v2_root(&self) -> &Path;
    fn read_repo_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError>;
    fn repo_file_exists(&self, rel: &str) -> bool;
    fn list_repo_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError>;
    fn read_v2_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError>;
    fn v2_file_exists(&self, rel: &str) -> bool;
    fn list_v2_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError>;
    fn git_object_exists(&self, object_sha: &str) -> Option<bool>;
    fn run_rust_check(&self, rel_check: &str) -> Result<RustCheckRun, GateError>;
}

pub fn validate_safe_rel_path(rel: &str) -> Result<(), GateError> {
    if rel.is_empty()
        || rel.starts_with('/')
        || rel.contains('\\')
        || rel.contains(':')
        || rel.contains('\0')
    {
        return Err(GateError::UnsafePath(rel.to_string()));
    }
    for part in rel.split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return Err(GateError::UnsafePath(rel.to_string()));
        }
    }
    Ok(())
}

pub struct FsStoreReader {
    repo_root: PathBuf,
    dag_v2_root: PathBuf,
}

impl FsStoreReader {
    pub fn new(repo_root: PathBuf, dag_v2_root: PathBuf) -> Self {
        Self { repo_root, dag_v2_root }
    }
}

impl StoreReader for FsStoreReader {
    fn repo_root(&self) -> &Path {
        &self.repo_root
    }

    fn dag_v2_root(&self) -> &Path {
        &self.dag_v2_root
    }

    fn read_repo_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError> {
        validate_safe_rel_path(rel)?;
        let full = self.repo_root.join(rel);
        std::fs::read(&full).map_err(|e| GateError::Io {
            path_hint: rel.to_string(),
            detail: e.to_string(),
        })
    }

    fn repo_file_exists(&self, rel: &str) -> bool {
        if validate_safe_rel_path(rel).is_err() {
            return false;
        }
        self.repo_root.join(rel).is_file()
    }

    fn list_repo_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError> {
        validate_safe_rel_path(subdir)?;
        let base = self.repo_root.join(subdir);
        if !base.is_dir() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        collect_json_files(&self.repo_root, &base, &mut out)?;
        out.sort();
        Ok(out)
    }

    fn read_v2_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError> {
        validate_safe_rel_path(rel)?;
        let full = self.dag_v2_root.join(rel);
        std::fs::read(&full).map_err(|e| GateError::Io {
            path_hint: rel.to_string(),
            detail: e.to_string(),
        })
    }

    fn v2_file_exists(&self, rel: &str) -> bool {
        if validate_safe_rel_path(rel).is_err() {
            return false;
        }
        self.dag_v2_root.join(rel).is_file()
    }

    fn list_v2_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError> {
        validate_safe_rel_path(subdir)?;
        let base = self.dag_v2_root.join(subdir);
        if !base.exists() {
            return Ok(Vec::new());
        }
        let mut out = Vec::new();
        collect_json_files(&self.dag_v2_root, &base, &mut out)?;
        out.sort();
        Ok(out)
    }

    fn git_object_exists(&self, object_sha: &str) -> Option<bool> {
        if !self.repo_root.join(".git").exists() {
            return None;
        }
        let out = Command::new("git")
            .args(["cat-file", "-e", object_sha])
            .current_dir(&self.repo_root)
            .output()
            .ok()?;
        Some(out.status.success())
    }

    fn run_rust_check(&self, rel_check: &str) -> Result<RustCheckRun, GateError> {
        validate_safe_rel_path(rel_check)?;
        let runner = crate::validate::try_resolve_runner(&self.repo_root, rel_check)
            .map_err(|msg| GateError::Io { path_hint: rel_check.to_string(), detail: msg })?;
        let Some(runner) = runner else {
            return Err(GateError::UnsafePath(format!(
                "No Cargo runner found for {rel_check}"
            )));
        };
        let mut cmd = Command::new("cargo");
        match &runner {
            crate::validate::Runner::Bin { package, name } => {
                cmd.args(["run", "--offline", "-q", "-p", package, "--bin", name]);
            }
            crate::validate::Runner::Test { package, name } => {
                if package == "tfqm_engine_integration_tests" {
                    cmd.args([
                        "test",
                        "--offline",
                        "--manifest-path",
                        "tests/tfqm_engine/Cargo.toml",
                        "-p",
                        package,
                        "--test",
                        name,
                        "--",
                        "--nocapture",
                    ]);
                } else {
                    cmd.args([
                        "test",
                        "--offline",
                        "-p",
                        package,
                        "--test",
                        name,
                        "--",
                        "--nocapture",
                    ]);
                }
            }
        }
        let out = cmd
            .current_dir(self.repo_root.join("code/rust"))
            .env("OMEGA_CODEX_ROOT", &self.repo_root)
            .output()
            .map_err(|e| GateError::Io {
                path_hint: rel_check.to_string(),
                detail: e.to_string(),
            })?;
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let skipped = match runner {
            crate::validate::Runner::Test { .. } => {
                crate::validate::parse_skipped(&format!("{stdout}\n{stderr}"))
            }
            crate::validate::Runner::Bin { .. } => 0,
        };
        Ok(RustCheckRun {
            exit_code: out.status.code().unwrap_or(-1),
            stdout,
            stderr,
            skipped,
        })
    }
}

fn collect_json_files(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), GateError> {
    let entries = std::fs::read_dir(dir).map_err(|e| GateError::Io {
        path_hint: dir.to_string_lossy().into_owned(),
        detail: e.to_string(),
    })?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| GateError::Io {
            path_hint: dir.to_string_lossy().into_owned(),
            detail: e.to_string(),
        })?;
        let path = entry.path();
        if path.is_dir() {
            collect_json_files(root, &path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("json") {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| GateError::UnsafePath(e.to_string()))?
                .to_string_lossy()
                .replace('\\', "/");
            out.push(rel);
        }
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub struct MemoryStoreReader {
    repo_root: PathBuf,
    dag_v2_root: PathBuf,
    pub repo_files: BTreeMap<String, Vec<u8>>,
    pub v2_files: BTreeMap<String, Vec<u8>>,
    pub git_objects: Option<BTreeSet<String>>,
}

impl MemoryStoreReader {
    pub fn new() -> Self {
        Self {
            repo_root: PathBuf::from("."),
            dag_v2_root: PathBuf::from("dag/v2"),
            repo_files: BTreeMap::new(),
            v2_files: BTreeMap::new(),
            git_objects: None,
        }
    }

    pub fn insert_repo_text(&mut self, rel: impl Into<String>, text: impl AsRef<str>) {
        self.repo_files.insert(rel.into(), text.as_ref().as_bytes().to_vec());
    }

    pub fn insert_v2_text(&mut self, rel: impl Into<String>, text: impl AsRef<str>) {
        self.v2_files.insert(rel.into(), text.as_ref().as_bytes().to_vec());
    }
}

impl Default for MemoryStoreReader {
    fn default() -> Self {
        Self::new()
    }
}

impl StoreReader for MemoryStoreReader {
    fn repo_root(&self) -> &Path {
        &self.repo_root
    }

    fn dag_v2_root(&self) -> &Path {
        &self.dag_v2_root
    }

    fn read_repo_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError> {
        validate_safe_rel_path(rel)?;
        self.repo_files
            .get(rel)
            .cloned()
            .ok_or_else(|| GateError::Io {
                path_hint: rel.to_string(),
                detail: "not found in memory repo".to_string(),
            })
    }

    fn repo_file_exists(&self, rel: &str) -> bool {
        validate_safe_rel_path(rel).is_ok() && self.repo_files.contains_key(rel)
    }

    fn list_repo_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError> {
        validate_safe_rel_path(subdir)?;
        let prefix = format!("{subdir}/");
        let files = self
            .repo_files
            .keys()
            .filter(|k| k.starts_with(&prefix) && k.ends_with(".json"))
            .cloned()
            .collect();
        Ok(files)
    }

    fn read_v2_bytes(&self, rel: &str) -> Result<Vec<u8>, GateError> {
        validate_safe_rel_path(rel)?;
        self.v2_files
            .get(rel)
            .cloned()
            .ok_or_else(|| GateError::Io {
                path_hint: rel.to_string(),
                detail: "not found in memory v2 store".to_string(),
            })
    }

    fn v2_file_exists(&self, rel: &str) -> bool {
        validate_safe_rel_path(rel).is_ok() && self.v2_files.contains_key(rel)
    }

    fn list_v2_json_files(&self, subdir: &str) -> Result<Vec<String>, GateError> {
        validate_safe_rel_path(subdir)?;
        let prefix = format!("{subdir}/");
        let files = self
            .v2_files
            .keys()
            .filter(|k| k.starts_with(&prefix) && k.ends_with(".json"))
            .cloned()
            .collect();
        Ok(files)
    }

    fn git_object_exists(&self, object_sha: &str) -> Option<bool> {
        self.git_objects.as_ref().map(|s| s.contains(object_sha))
    }

    fn run_rust_check(&self, rel_check: &str) -> Result<RustCheckRun, GateError> {
        Err(GateError::Io {
            path_hint: rel_check.to_string(),
            detail: "running cargo checks is disabled in MemoryStoreReader".to_string(),
        })
    }
}

pub struct LoadedStore {
    pub manifest: ManifestV2,
    pub nodes: BTreeMap<String, (String, DagNodeV2)>,
    pub edges: BTreeMap<String, (String, EdgeTransitionV2)>,
    pub terms_docs: BTreeMap<String, EdgeTermsDoc>,
    pub terms_catalog: BTreeMap<String, String>,
    pub subject_systems: BTreeMap<String, SubjectSystemDef>,
    pub vocabulary: BTreeMap<String, VocabularyEntry>,
    pub relocations: BTreeMap<String, String>,
    pub load_errors: Vec<String>,
}

pub fn expected_node_rel(id: &str) -> String {
    format!("nodes/{}/{}.json", shard_prefix(id), fs_stem(id))
}

pub fn expected_edge_rel(edge_id: &str) -> String {
    format!("edges/{}/{}.json", shard_prefix(edge_id), fs_stem(edge_id))
}

pub fn expected_doc_rel(doc_id: &str) -> String {
    format!("terms_docs/{}/{}.json", shard_prefix(doc_id), fs_stem(doc_id))
}

fn parse_json_bytes<T: serde::de::DeserializeOwned>(bytes: &[u8], origin: &str) -> Result<T, GateError> {
    serde_json::from_slice(bytes).map_err(|e| GateError::JsonParse {
        origin: origin.to_string(),
        detail: e.to_string(),
    })
}

pub fn load_store(reader: &dyn StoreReader, opts: &VerifyOptions) -> Result<LoadedStore, GateError> {
    let manifest_bytes = reader.read_v2_bytes("manifest.json")?;
    let manifest: ManifestV2 = parse_json_bytes(&manifest_bytes, "manifest.json")?;

    let terms_ref = manifest
        .terms_catalog_ref
        .as_deref()
        .unwrap_or("indexes/terms_catalog.json");
    let terms_bytes = reader.read_v2_bytes(terms_ref)?;
    let terms_catalog: BTreeMap<String, String> = parse_json_bytes(&terms_bytes, terms_ref)?;

    let mut load_errors = Vec::new();
    let mut nodes: BTreeMap<String, (String, DagNodeV2)> = BTreeMap::new();
    for rel in reader.list_v2_json_files("nodes")? {
        let bytes = reader.read_v2_bytes(&rel)?;
        let node: DagNodeV2 = parse_json_bytes(&bytes, &rel)?;
        let expected = expected_node_rel(&node.id);
        if rel != expected {
            load_errors.push(format!(
                "Node {} shard path mismatch: found {rel}, expected {expected}",
                node.id
            ));
        }
        if nodes.insert(node.id.clone(), (rel.clone(), node)).is_some() {
            load_errors.push(format!("Duplicate node id encountered at {rel}"));
        }
    }

    let mut edges: BTreeMap<String, (String, EdgeTransitionV2)> = BTreeMap::new();
    for rel in reader.list_v2_json_files("edges")? {
        let bytes = reader.read_v2_bytes(&rel)?;
        let edge: EdgeTransitionV2 = parse_json_bytes(&bytes, &rel)?;
        let expected = expected_edge_rel(&edge.edge_id);
        if rel != expected {
            load_errors.push(format!(
                "Edge {} shard path mismatch: found {rel}, expected {expected}",
                edge.edge_id
            ));
        }
        if edges.insert(edge.edge_id.clone(), (rel.clone(), edge)).is_some() {
            load_errors.push(format!("Duplicate edge_id encountered at {rel}"));
        }
    }

    let mut terms_docs: BTreeMap<String, EdgeTermsDoc> = BTreeMap::new();
    for rel in reader.list_v2_json_files("terms_docs")? {
        let bytes = reader.read_v2_bytes(&rel)?;
        let doc: EdgeTermsDoc = parse_json_bytes(&bytes, &rel)?;
        let expected = expected_doc_rel(&doc.doc_id);
        if rel != expected {
            load_errors.push(format!(
                "EdgeTermsDoc {} shard path mismatch: found {rel}, expected {expected}",
                doc.doc_id
            ));
        }
        if terms_docs.insert(doc.doc_id.clone(), doc).is_some() {
            load_errors.push(format!("Duplicate doc_id encountered at {rel}"));
        }
    }

    // Load taxonomy subject_systems & vocabulary (+ extensions)
    let sys_rel = taxonomy_rel(opts, &manifest.subject_systems_ref, "subject_systems.json");
    let mut subject_systems = BTreeMap::new();
    if reader.repo_file_exists(&sys_rel) {
        let bytes = reader.read_repo_bytes(&sys_rel)?;
        let list: Vec<SubjectSystemDef> = parse_json_bytes(&bytes, &sys_rel)?;
        for item in list {
            if subject_systems.insert(item.system.clone(), item).is_some() {
                load_errors.push(format!("Duplicate subject system in {sys_rel}"));
            }
        }
    } else {
        load_errors.push(format!("Missing subject_systems registry at {sys_rel}"));
    }

    let vocab_rel = taxonomy_rel_sibling(&sys_rel, "vocabulary.json");
    let mut vocabulary = BTreeMap::new();
    if reader.repo_file_exists(&vocab_rel) {
        let bytes = reader.read_repo_bytes(&vocab_rel)?;
        let list: Vec<VocabularyEntry> = parse_json_bytes(&bytes, &vocab_rel)?;
        for entry in list {
            if vocabulary.insert(entry.key.clone(), entry).is_some() {
                load_errors.push(format!("Duplicate vocabulary key in {vocab_rel}"));
            }
        }
    } else {
        load_errors.push(format!("Missing vocabulary registry at {vocab_rel}"));
    }

    let ext_dir_rel = manifest
        .vocabulary_extensions_dir
        .clone()
        .unwrap_or_else(|| taxonomy_rel_sibling(&sys_rel, "vocabulary_extensions"));
    if validate_safe_rel_path(&ext_dir_rel).is_ok() {
        for rel in reader.list_repo_json_files(&ext_dir_rel)? {
            let bytes = reader.read_repo_bytes(&rel)?;
            let list: Vec<VocabularyEntry> = parse_json_bytes(&bytes, &rel)?;
            for entry in list {
                let key = entry.key.clone();
                if vocabulary.insert(key.clone(), entry).is_some() {
                    load_errors.push(format!("Duplicate vocabulary key {key} in {rel}"));
                }
            }
        }
    }

    let mut relocations = load_receipt_relocations(reader)?;
    retain_current_rust_paths(reader, &nodes, &mut relocations);

    Ok(LoadedStore {
        manifest,
        nodes,
        edges,
        terms_docs,
        terms_catalog,
        subject_systems,
        vocabulary,
        relocations,
        load_errors,
    })
}

// Current files introduced after the inventories were frozen have no move row.
// Keep their spelling while the unchanged locator verifier checks their bound bytes.
fn retain_current_rust_paths(
    reader: &dyn StoreReader,
    nodes: &BTreeMap<String, (String, DagNodeV2)>,
    relocations: &mut BTreeMap<String, String>,
) {
    let mut paths = BTreeSet::new();
    let mut current_paths = BTreeSet::new();
    let mut receipts = BTreeSet::new();
    for (_, node) in nodes.values() {
        for artifact in &node.artifacts {
            if let ArtifactLocator::RustCheck { file, receipt_path, .. } = artifact {
                paths.extend(file.iter().cloned());
                receipts.extend(receipt_path.iter().cloned());
            }
        }
    }
    for receipt in receipts {
        // Malformed and unreadable receipts remain failures in the locator verifier.
        if let Ok(bytes) = reader.read_repo_bytes(&receipt) {
            if let Ok(value) = serde_json::from_slice::<serde_json::Value>(&bytes) {
                for key in ["bound_sha256", "file_sha256"] {
                    if let Some(bound) = value.get(key).and_then(serde_json::Value::as_object) {
                        paths.extend(bound.keys().cloned());
                        // Versioned current receipts name current inputs, including absent ones.
                        // A stale old-spelling shadow must never substitute for a lost current input.
                        if receipt.starts_with("dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v2/") {
                            current_paths.extend(bound.keys().cloned());
                        }
                    }
                }
            }
        }
    }
    for path in paths {
        if path.starts_with("code/rust/checks/")
            && validate_safe_rel_path(&path).is_ok()
            && !relocations.contains_key(&path)
            && (current_paths.contains(&path) || reader.repo_file_exists(&path))
        {
            relocations.insert(path.clone(), path);
        }
    }
}

fn load_receipt_relocations(reader: &dyn StoreReader) -> Result<BTreeMap<String, String>, GateError> {
    let legacy = "dag/derivations/lean_receipt_relocations.json";
    let mut moves: BTreeMap<String, String> = if reader.repo_file_exists(legacy) {
        parse_json_bytes(&reader.read_repo_bytes(legacy)?, legacy)?
    } else {
        BTreeMap::new()
    };
    for (path, source_key, target_key) in [
        ("code/rust/physics_inventory/relocation_map.jsonl", "from", "to"),
        ("code/rust/physics_inventory/flattening_map.jsonl", "source", "target"),
    ] {
        if !reader.repo_file_exists(path) {
            continue;
        }
        let bytes = reader.read_repo_bytes(path)?;
        for line in bytes.split(|byte| *byte == b'\n').filter(|line| !line.is_empty()) {
            let row: serde_json::Value = parse_json_bytes(line, path)?;
            let source = row.get(source_key).and_then(serde_json::Value::as_str);
            let target = row.get(target_key).and_then(serde_json::Value::as_str);
            let (Some(source), Some(target)) = (source, target) else {
                return Err(GateError::JsonParse {
                    origin: path.to_string(),
                    detail: "Relocation row needs source and target paths".to_string(),
                });
            };
            validate_safe_rel_path(source)?;
            validate_safe_rel_path(target)?;
            if source != target {
                moves.insert(source.to_string(), target.to_string());
            }
        }
    }
    let mut resolved = BTreeMap::new();
    for source in moves.keys() {
        let mut current = source.as_str();
        let mut visited = BTreeSet::new();
        while let Some(target) = moves.get(current) {
            if target == current {
                break;
            }
            if !visited.insert(current) {
                return Err(GateError::JsonParse {
                    origin: "receipt relocations".to_string(),
                    detail: format!("Relocation cycle at {current}"),
                });
            }
            current = target;
        }
        validate_safe_rel_path(current)?;
        resolved.insert(source.clone(), current.to_string());
        // Final paths must stay final when a receipt already uses the current spelling.
        resolved.insert(current.to_string(), current.to_string());
    }
    Ok(resolved)
}

fn taxonomy_rel(opts: &VerifyOptions, manifest_ref: &str, default_name: &str) -> String {
    if let Some(dir) = &opts.taxonomy_dir {
        let rel = dir
            .strip_prefix(&opts.repo_root)
            .unwrap_or(dir)
            .join(default_name)
            .to_string_lossy()
            .replace('\\', "/");
        return rel;
    }
    manifest_ref.to_string()
}

fn taxonomy_rel_sibling(sys_rel: &str, sibling: &str) -> String {
    match sys_rel.rsplit_once('/') {
        Some((parent, _)) => format!("{parent}/{sibling}"),
        None => sibling.to_string(),
    }
}
