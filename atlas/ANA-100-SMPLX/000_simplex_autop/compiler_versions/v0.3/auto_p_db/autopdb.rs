//! --- yaml
//! title: autopdb
//! file_name: autopdb.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/autopdb.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! description: >
//!   Thin PyO3 facade over CategoryGraph (Layer B).
//!   AutoPDB owns: JSONL boot, YAML/JSONL export, Python bindings.
//!   CategoryGraph owns: 4-index query model, structural pruning, gap detection.
//! content_hash: 90234e8a60b99a052424b2d7fcb47f08788ec963afda7e3536181683a628654c
//! version: 2
//! ---
//!
//! # AutoPDB — PyO3 Facade for the Categorical Object Store
//!
//! ## Architecture (v3 — Durability Fork)
//!
//! ```text
//! Layer A: PostgreSQL / SQLite          Layer B: CategoryGraph (Rust)
//! ─────────────────────────             ───────────────────────────────
//! autopdb.objects table  ──hydrate──>  CategoryGraph {
//! autopdb.morphisms table              objects, morphisms,
//! autopdb.compositions MV  <──flush──  adj_out, adj_in,
//!                                      domain_index, name_index,
//!                                      compositions, dim_bounds
//!                                     }
//! ```
//!
//! This file is the PyO3 facade. It delegates all categorical logic to
//! `store::CategoryGraph`. The facade adds: JSONL parsing, YAML export,
//! JSONL export, and Python method bindings.

use blake3::Hash;
use std::collections::HashMap;
use std::fs::{create_dir_all, File};
use std::io::Write;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

pub type LawHash = Hash;
pub type ProofHash = Hash;
pub type MerkleHash = Hash;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrystallizedLaw {
    pub law_hash: LawHash,
    pub proof_hashes: Vec<ProofHash>,
    pub morphism_ids: Vec<String>,
    pub domain_signature: String,
    pub codomain_signature: String,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct MerkleNode {
    pub hash: MerkleHash,
    pub left: Option<Box<MerkleNode>>,
    pub right: Option<Box<MerkleNode>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnchorRecord {
    pub merkle_root: MerkleHash,
    pub timestamp: u64,
    pub external_tx_id: String,
}

pub trait TimestampAuthority {
    fn anchor(&self, payload: &[u8]) -> Result<String, Box<dyn std::error::Error>>;
    fn verify(&self, tx_id: String, payload: &[u8]) -> Result<(), Box<dyn std::error::Error>>;
}

// use crate::woland::eager_validator::PCIR;

use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

use super::category_graph::CategoryGraph;
#[cfg(feature = "sql")]
use super::driver::AutoPDBPool;
#[cfg(feature = "sql")]
use super::row_types::{MorphismRow, ObjectRow};
use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};
use crate::omega_engine::registry::{CompositionEdge, GapReport, RegistryEntry};

// ---------------------------------------------------------------------------
// AutoPDB — PyO3 Facade over CategoryGraph
// ---------------------------------------------------------------------------

/// PyO3 facade for the categorical object store.
///
/// All categorical logic (indexes, composition, pruning, gaps) lives in
/// `CategoryGraph`. This struct adds: JSONL boot, YAML/JSONL export,
/// and Python bindings.
#[pyclass]
#[derive(Debug, Clone)]
pub struct AutoPDB {
    /// The categorical graph (Layer B). Owns all data and indexes.
    pub graph: CategoryGraph,
    pub diamond_tier: HashMap<LawHash, CrystallizedLaw>,
    pub structural_index: HashMap<String, LawHash>,
    pub merkle_root: Option<MerkleHash>,
    pub historical_roots: Vec<MerkleHash>,
    pub anchor_history: Vec<AnchorRecord>,
    pub snapshot_path: PathBuf,
}

// ---------------------------------------------------------------------------
// Internal helper: JSONL morphism entry (enriched format)
// ---------------------------------------------------------------------------

#[derive(Debug, Deserialize)]
struct JsonlMorphism {
    fn_name: String,
    dom: String,
    cod: String,
    #[serde(default = "default_kind")]
    dom_kind: String,
    #[serde(default = "default_kind")]
    cod_kind: String,
}

#[derive(Debug, Deserialize)]
struct JsonlObject {
    name: String,
    #[serde(default = "default_object_kind")]
    kind: String,
}

fn default_kind() -> String {
    "primitive".to_string()
}

fn default_object_kind() -> String {
    "Object".to_string()
}

// ---------------------------------------------------------------------------
// Core implementation (delegates to CategoryGraph)
// ---------------------------------------------------------------------------

impl AutoPDB {
    /// Boot from enriched JSONL. Parses the file and populates the
    /// internal CategoryGraph.
    pub fn boot(jsonl_path: &str) -> anyhow::Result<Self> {
        let mut pdb = AutoPDB {
            graph: CategoryGraph::new(),
            diamond_tier: HashMap::new(),
            structural_index: HashMap::new(),
            merkle_root: None,
            historical_roots: Vec::new(),
            anchor_history: Vec::new(),
            snapshot_path: PathBuf::from(".anomalon/autopdb_snapshots"),
        };

        let content = std::fs::read_to_string(jsonl_path)?;
        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }

            let flat: serde_json::Value = match serde_json::from_str(line) {
                Ok(v) => v,
                Err(_) => continue,
            };

            let id = flat["id"].as_str().unwrap_or("unknown").to_string();
            let name = flat["name"].as_str().unwrap_or("unknown").to_string();
            let domain = flat["domain"].as_str().unwrap_or("unknown").to_string();
            let file_path = flat["source_file"]
                .as_str()
                .unwrap_or("unknown.py")
                .to_string();
            let sbe = flat["sbe_score"].as_f64().unwrap_or(1.0);
            let code_len = flat["code_lines"].as_u64().unwrap_or(0) as usize;
            let tags: Vec<String> = flat["tags"]
                .as_array()
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();

            // Check for enriched format: embedded morphisms array
            if let Some(morphisms_arr) = flat.get("morphisms").and_then(|v| v.as_array()) {
                if !morphisms_arr.is_empty() {
                    for m_val in morphisms_arr {
                        let m: JsonlMorphism = match serde_json::from_value(m_val.clone()) {
                            Ok(m) => m,
                            Err(_) => continue,
                        };

                        pdb.graph.ensure_object(&m.dom, &m.dom_kind);
                        pdb.graph.ensure_object(&m.cod, &m.cod_kind);

                        let morph_id = format!("{}::{}", id, m.fn_name);
                        let meta = MorphismMeta::new(
                            &morph_id,
                            &m.fn_name,
                            &m.dom,
                            &m.cod,
                            MorphismKind::Compute,
                            vec![],
                        );
                        let entry = RegistryEntry::new(meta, sbe, &domain, &file_path, code_len)
                            .with_tags(tags.clone());
                        pdb.graph.register(entry);
                    }

                    if let Some(objects_arr) = flat.get("objects").and_then(|v| v.as_array()) {
                        for o_val in objects_arr {
                            let o: JsonlObject = match serde_json::from_value(o_val.clone()) {
                                Ok(o) => o,
                                Err(_) => continue,
                            };
                            pdb.graph.ensure_object(&o.name, &o.kind);
                        }
                    }

                    continue;
                }
            }

            // Fallback: old format -> Problem -> Solution
            pdb.graph.ensure_object("Problem", "object");
            pdb.graph.ensure_object("Solution", "object");

            let meta = MorphismMeta::new(
                &id,
                &name,
                "Problem",
                "Solution",
                MorphismKind::Compute,
                vec![],
            );
            let entry =
                RegistryEntry::new(meta, sbe, &domain, &file_path, code_len).with_tags(tags);
            pdb.graph.register(entry);
        }

        Ok(pdb)
    }

    /// Access the underlying CategoryGraph (for Rust callers).
    pub fn graph(&self) -> &CategoryGraph {
        &self.graph
    }

    /// Mutable access to the underlying CategoryGraph.
    pub fn graph_mut(&mut self) -> &mut CategoryGraph {
        &mut self.graph
    }

    // -----------------------------------------------------------------------
    // Delegated queries
    // -----------------------------------------------------------------------

    pub fn by_source(&self, source: &str) -> &[usize] {
        self.graph.by_source(source)
    }

    pub fn by_target(&self, target: &str) -> &[usize] {
        self.graph.by_target(target)
    }

    pub fn by_domain(&self, domain: &str) -> &[usize] {
        self.graph.by_domain(domain)
    }

    pub fn by_name(&self, name: &str) -> Option<&RegistryEntry> {
        self.graph.by_name(name)
    }

    pub fn get(&self, idx: usize) -> Option<&RegistryEntry> {
        self.graph.get(idx)
    }

    pub fn type_universe(&self) -> Vec<&str> {
        self.graph.type_universe()
    }

    pub fn object_count(&self) -> usize {
        self.graph.object_count()
    }

    pub fn morphism_count(&self) -> usize {
        self.graph.morphism_count()
    }

    pub fn register(&mut self, entry: RegistryEntry) {
        self.graph.register(entry);
    }

    pub fn composable_with(&self, idx: usize) -> Vec<usize> {
        self.graph.composable_with(idx)
    }

    pub fn composable_pairs(&mut self) -> &[CompositionEdge] {
        self.graph.composable_pairs()
    }

    pub fn find_path(&self, source: &str, target: &str, max_depth: usize) -> Vec<Vec<usize>> {
        self.graph.find_path(source, target, max_depth)
    }

    pub fn find_gaps(&self) -> Vec<GapReport> {
        self.graph.find_gaps()
    }

    pub fn vaporize(self) {
        drop(self);
    }

    // -----------------------------------------------------------------------
    // Export (facade-owned: requires file I/O)
    // -----------------------------------------------------------------------

    /// Export the type universe, arrows, and compositions to YAML files.
    pub fn export_yaml(&mut self, dir: &str) -> anyhow::Result<()> {
        std::fs::create_dir_all(dir)?;

        let types: Vec<TypeYaml> = self
            .graph
            .objects()
            .values()
            .map(|obj| TypeYaml {
                name: obj.name.clone(),
                kind: format!("{:?}", obj.kind),
                components: obj.components.clone(),
            })
            .collect();
        std::fs::write(format!("{}/types.yml", dir), serde_yaml::to_string(&types)?)?;

        let arrows: Vec<ArrowYaml> = self
            .graph
            .morphisms()
            .iter()
            .map(|e| ArrowYaml {
                id: e.meta.id.clone(),
                name: e.meta.name.clone(),
                dom: e.meta.source.clone(),
                cod: e.meta.target.clone(),
                kind: format!("{:?}", e.meta.kind),
                domain: e.domain.clone(),
                sbe_score: e.sbe_score,
            })
            .collect();
        std::fs::write(
            format!("{}/arrows.yml", dir),
            serde_yaml::to_string(&arrows)?,
        )?;

        let comps = self.graph.composable_pairs().to_vec();
        let comp_yaml: Vec<CompYaml> = comps
            .iter()
            .map(|e| CompYaml {
                f_name: self
                    .graph
                    .get(e.f_idx)
                    .map(|m| m.meta.name.clone())
                    .unwrap_or_default(),
                g_name: self
                    .graph
                    .get(e.g_idx)
                    .map(|m| m.meta.name.clone())
                    .unwrap_or_default(),
                source: e.source.clone(),
                target: e.target.clone(),
                quality: e.estimated_quality,
            })
            .collect();
        std::fs::write(
            format!("{}/compositions.yml", dir),
            serde_yaml::to_string(&comp_yaml)?,
        )?;

        Ok(())
    }

    /// Flush the enriched store back to JSONL.
    pub fn export_jsonl(&self, path: &str) -> anyhow::Result<()> {
        use std::io::Write;
        let file = std::fs::File::create(path)?;
        let mut writer = std::io::BufWriter::new(file);

        let mut by_lambda: HashMap<String, Vec<&RegistryEntry>> = HashMap::new();
        for entry in self.graph.morphisms() {
            let lambda_id = entry
                .meta
                .id
                .split("::")
                .next()
                .unwrap_or(&entry.meta.id)
                .to_string();
            by_lambda.entry(lambda_id).or_default().push(entry);
        }

        for (lambda_id, entries) in &by_lambda {
            let first = entries[0];
            let morphisms: Vec<serde_json::Value> = entries
                .iter()
                .map(|e| {
                    serde_json::json!({
                        "fn_name": e.meta.name,
                        "dom": e.meta.source,
                        "cod": e.meta.target,
                    })
                })
                .collect();

            let line = serde_json::json!({
                "id": lambda_id,
                "name": first.meta.name,
                "domain": first.domain,
                "source_file": first.file_path,
                "sbe_score": first.sbe_score,
                "code_lines": first.code_len,
                "tags": first.tags,
                "morphisms": morphisms,
            });

            writeln!(writer, "{}", serde_json::to_string(&line)?)?;
        }

        Ok(())
    }

    // -----------------------------------------------------------------------
    // SQL boot (Layer A — feature-gated)
    // -----------------------------------------------------------------------

    /// Boot from PostgreSQL. Initializes DDL, loads rows, hydrates CategoryGraph.
    #[cfg(feature = "sql")]
    pub async fn boot_pg(pool: &sqlx::postgres::PgPool) -> anyhow::Result<Self> {
        let db = AutoPDBPool::Postgres(pool.clone());
        db.init().await?;
        let objects = db.load_objects().await?;
        let morphisms = db.load_morphisms().await?;
        Ok(AutoPDB {
            graph: CategoryGraph::hydrate(objects, morphisms),
            diamond_tier: HashMap::new(),
            structural_index: HashMap::new(),
            merkle_root: None,
            historical_roots: Vec::new(),
            anchor_history: Vec::new(),
            snapshot_path: PathBuf::from(".anomalon/autopdb_snapshots"),
        })
    }

    /// Boot from SQLite. Initializes DDL, loads rows, hydrates CategoryGraph.
    #[cfg(feature = "sql")]
    pub async fn boot_sqlite(pool: &sqlx::sqlite::SqlitePool) -> anyhow::Result<Self> {
        let db = AutoPDBPool::Sqlite(pool.clone());
        db.init().await?;
        let objects = db.load_objects().await?;
        let morphisms = db.load_morphisms().await?;
        Ok(AutoPDB {
            graph: CategoryGraph::hydrate(objects, morphisms),
            diamond_tier: HashMap::new(),
            structural_index: HashMap::new(),
            merkle_root: None,
            historical_roots: Vec::new(),
            anchor_history: Vec::new(),
            snapshot_path: PathBuf::from(".anomalon/autopdb_snapshots"),
        })
    }

    /// Register a morphism with durable write-through to the database.
    ///
    /// Performs synchronous in-memory registration on CategoryGraph, then
    /// async SQL upserts for the source/target objects and the morphism row.
    #[cfg(feature = "sql")]
    pub async fn register_durable(
        &mut self,
        entry: RegistryEntry,
        pool: &AutoPDBPool,
    ) -> anyhow::Result<()> {
        // Write-through: upsert objects for source and target
        let source_obj = ObjectRow {
            name: entry.meta.source.clone(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: None,
        };
        let target_obj = ObjectRow {
            name: entry.meta.target.clone(),
            kind: "Primitive".into(),
            components: vec![],
            dim_bound: None,
        };
        pool.insert_object(&source_obj).await?;
        pool.insert_object(&target_obj).await?;

        // Write-through: upsert morphism
        let morph_row = MorphismRow {
            id: entry.meta.id.clone(),
            name: entry.meta.name.clone(),
            source_type: entry.meta.source.clone(),
            target_type: entry.meta.target.clone(),
            kind: format!("{:?}", entry.meta.kind),
            domain: entry.domain.clone(),
            file_path: entry.file_path.clone(),
            code_len: entry.code_len as i32,
            sbe_score: entry.sbe_score,
            tags: entry.tags.clone(),
        };
        pool.insert_morphism(&morph_row).await?;

        // Synchronous in-memory registration
        self.graph.register(entry);

        Ok(())
    }

    // -----------------------------------------------------------------------
    // Report
    // -----------------------------------------------------------------------

    pub fn report(&mut self) -> String {
        let mut lines = Vec::new();
        lines.push(format!("# AutoPDB Report (v{})", self.graph.version()));
        lines.push(format!(
            "## {} morphisms, {} objects\n",
            self.morphism_count(),
            self.object_count()
        ));

        lines.push(format!(
            "### Type Universe ({} objects)",
            self.object_count()
        ));
        let mut type_names: Vec<&str> = self.type_universe();
        type_names.sort();
        for t in type_names.iter().take(30) {
            let out_count = self.by_source(t).len();
            let in_count = self.by_target(t).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                t, out_count, in_count
            ));
        }
        if self.object_count() > 30 {
            lines.push(format!("  ... and {} more", self.object_count() - 30));
        }
        lines.push(String::new());

        lines.push("### Domain Distribution".to_string());
        let mut domain_counts: Vec<(String, usize)> = Vec::new();
        for type_name in self.type_universe() {
            for &idx in self.by_source(type_name) {
                if let Some(entry) = self.get(idx) {
                    let domain = entry.domain.clone();
                    if let Some(dc) = domain_counts.iter_mut().find(|(d, _)| d == &domain) {
                        dc.1 += 1;
                    } else {
                        domain_counts.push((domain, 1));
                    }
                }
            }
        }
        domain_counts.sort_by_key(|a| std::cmp::Reverse(a.1));
        domain_counts.dedup_by(|a, b| a.0 == b.0);
        for (domain, count) in domain_counts.iter().take(15) {
            lines.push(format!("  - `{}`: {} morphisms", domain, count));
        }
        lines.push(String::new());

        let comps = self.composable_pairs().to_vec();
        lines.push(format!("### {} composable pairs", comps.len()));

        for edge in comps.iter().take(5) {
            let f_name = self
                .get(edge.f_idx)
                .map(|m| m.meta.name.as_str())
                .unwrap_or("?");
            let g_name = self
                .get(edge.g_idx)
                .map(|m| m.meta.name.as_str())
                .unwrap_or("?");
            lines.push(format!(
                "  - `{} . {}`: {} -> {} (Q={:.2})",
                g_name, f_name, edge.source, edge.target, edge.estimated_quality
            ));
        }
        lines.push(String::new());

        let gaps = self.find_gaps();
        lines.push(format!("### {} gaps detected", gaps.len()));
        for gap in gaps.iter().take(5) {
            lines.push(format!(
                "  - `{} -> {}`: priority={:.1}",
                gap.source, gap.target, gap.priority
            ));
        }

        lines.join("\n")
    }
}

// ---------------------------------------------------------------------------
// YAML export types
// ---------------------------------------------------------------------------

#[derive(Serialize)]
struct TypeYaml {
    name: String,
    kind: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    components: Vec<String>,
}

#[derive(Serialize)]
struct ArrowYaml {
    id: String,
    name: String,
    dom: String,
    cod: String,
    kind: String,
    domain: String,
    sbe_score: f64,
}

#[derive(Serialize)]
struct CompYaml {
    f_name: String,
    g_name: String,
    source: String,
    target: String,
    quality: f64,
}

// ---------------------------------------------------------------------------
// PyO3 bridge — expose AutoPDB to Python
// ---------------------------------------------------------------------------

#[pymethods]
impl AutoPDB {
    #[staticmethod]
    fn py_boot(jsonl_path: &str) -> PyResult<Self> {
        AutoPDB::boot(jsonl_path).map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("AutoPDB boot failed: {}", e))
        })
    }

    /// Boot from PostgreSQL connection string. Blocks the current thread
    /// using a tokio runtime (safe from Python's GIL-released context).
    #[staticmethod]
    #[cfg(feature = "sql")]
    fn py_boot_pg(conn_str: &str) -> PyResult<Self> {
        let rt = tokio::runtime::Runtime::new().map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("Tokio runtime failed: {}", e))
        })?;
        rt.block_on(async {
            let pool = sqlx::postgres::PgPool::connect(conn_str)
                .await
                .map_err(|e| {
                    pyo3::exceptions::PyRuntimeError::new_err(format!("PG connect failed: {}", e))
                })?;
            AutoPDB::boot_pg(&pool).await.map_err(|e| {
                pyo3::exceptions::PyRuntimeError::new_err(format!("AutoPDB PG boot failed: {}", e))
            })
        })
    }

    /// Boot from SQLite file path (or ":memory:"). Blocks the current thread.
    #[staticmethod]
    #[cfg(feature = "sql")]
    fn py_boot_sqlite(conn_str: &str) -> PyResult<Self> {
        let rt = tokio::runtime::Runtime::new().map_err(|e| {
            pyo3::exceptions::PyRuntimeError::new_err(format!("Tokio runtime failed: {}", e))
        })?;
        rt.block_on(async {
            let pool = sqlx::sqlite::SqlitePool::connect(conn_str)
                .await
                .map_err(|e| {
                    pyo3::exceptions::PyRuntimeError::new_err(format!(
                        "SQLite connect failed: {}",
                        e
                    ))
                })?;
            AutoPDB::boot_sqlite(&pool).await.map_err(|e| {
                pyo3::exceptions::PyRuntimeError::new_err(format!(
                    "AutoPDB SQLite boot failed: {}",
                    e
                ))
            })
        })
    }

    fn py_report(&mut self) -> String {
        self.report()
    }

    fn py_type_universe(&self) -> Vec<String> {
        self.type_universe().into_iter().map(String::from).collect()
    }

    fn py_composable_pairs(&mut self) -> Vec<(String, String, f64)> {
        self.composable_pairs()
            .iter()
            .map(|e| (e.source.clone(), e.target.clone(), e.estimated_quality))
            .collect()
    }

    fn py_find_gaps(&self) -> Vec<(String, String, f64)> {
        self.find_gaps()
            .into_iter()
            .map(|g| (g.source, g.target, g.priority))
            .collect()
    }

    fn py_export_yaml(&mut self, dir: &str) -> PyResult<()> {
        self.export_yaml(dir)
            .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Export failed: {}", e)))
    }

    fn py_export_jsonl(&self, path: &str) -> PyResult<()> {
        self.export_jsonl(path)
            .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Export failed: {}", e)))
    }

    fn py_object_count(&self) -> usize {
        self.object_count()
    }

    fn py_morphism_count(&self) -> usize {
        self.morphism_count()
    }

    fn py_find_path(&self, source: &str, target: &str, max_depth: usize) -> Vec<Vec<usize>> {
        self.find_path(source, target, max_depth)
    }

    fn py_vaporize(&mut self) {
        self.graph.vaporize();
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn make_entry(id: &str, name: &str, source: &str, target: &str, domain: &str) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]),
            0.9,
            domain,
            &format!("{}.py", name),
            100,
        )
    }

    fn empty_pdb() -> AutoPDB {
        AutoPDB {
            graph: CategoryGraph::new(),
            diamond_tier: HashMap::new(),
            structural_index: HashMap::new(),
            merkle_root: None,
            historical_roots: Vec::new(),
            anchor_history: Vec::new(),
            snapshot_path: PathBuf::from(".anomalon/autopdb_snapshots"),
        }
    }

    #[test]
    fn test_autopdb_register_and_query() {
        let mut pdb = empty_pdb();

        pdb.graph.ensure_object("Task", "object");
        pdb.graph.ensure_object("Code", "object");
        pdb.graph.ensure_object("CritiquedCode", "object");

        pdb.register(make_entry("m1", "monkey", "Task", "Code", "agent"));
        pdb.register(make_entry("m2", "jester", "Code", "CritiquedCode", "agent"));

        assert_eq!(pdb.morphism_count(), 2);
        assert_eq!(pdb.object_count(), 3);
        assert_eq!(pdb.by_source("Task").len(), 1);
        assert_eq!(pdb.by_target("Code").len(), 1);
        assert_eq!(pdb.by_source("Code").len(), 1);
    }

    #[test]
    fn test_autopdb_composition() {
        let mut pdb = empty_pdb();

        pdb.graph.ensure_object("A", "object");
        pdb.graph.ensure_object("B", "object");
        pdb.graph.ensure_object("C", "object");

        pdb.register(make_entry("f", "f", "A", "B", "test"));
        pdb.register(make_entry("g", "g", "B", "C", "test"));

        let comps = pdb.composable_pairs();
        assert_eq!(comps.len(), 1);
        assert_eq!(comps[0].source, "A");
        assert_eq!(comps[0].target, "C");
    }

    #[test]
    fn test_autopdb_find_path() {
        let mut pdb = empty_pdb();

        pdb.graph.ensure_object("A", "object");
        pdb.graph.ensure_object("B", "object");
        pdb.graph.ensure_object("C", "object");
        pdb.graph.ensure_object("D", "object");

        pdb.register(make_entry("f", "f", "A", "B", "test"));
        pdb.register(make_entry("g", "g", "B", "C", "test"));
        pdb.register(make_entry("h", "h", "C", "D", "test"));

        let paths = pdb.find_path("A", "D", 5);
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].len(), 3);
    }

    #[test]
    fn test_autopdb_gap_detection() {
        let mut pdb = empty_pdb();

        pdb.graph.ensure_object("Task", "object");
        pdb.graph.ensure_object("Code", "object");
        pdb.graph.ensure_object("HardenedCode", "object");

        pdb.register(make_entry("m", "monkey", "Task", "Code", "agent"));

        let gaps = pdb.find_gaps();
        let gap_names: Vec<(&str, &str)> = gaps
            .iter()
            .map(|g| (g.source.as_str(), g.target.as_str()))
            .collect();
        assert!(gap_names.contains(&("Code", "HardenedCode")));
    }

    #[test]
    fn test_autopdb_vaporize() {
        let mut pdb = empty_pdb();

        pdb.graph.ensure_object("A", "object");
        pdb.register(make_entry("f", "f", "A", "B", "test"));
        assert_eq!(pdb.morphism_count(), 1);

        pdb.vaporize();
        // After vaporize, pdb is consumed. Test passes.
    }

    #[test]
    fn test_autopdb_by_name() {
        let mut pdb = empty_pdb();

        pdb.register(make_entry("m1", "monkey", "Task", "Code", "agent"));
        pdb.register(make_entry("m2", "jester", "Code", "CritiquedCode", "agent"));

        let monkey = pdb.by_name("monkey");
        assert!(monkey.is_some());
        assert_eq!(monkey.unwrap().meta.source, "Task");

        let missing = pdb.by_name("nonexistent");
        assert!(missing.is_none());
    }

    #[test]
    fn test_autopdb_delegates_to_category_graph() {
        let mut pdb = empty_pdb();
        pdb.graph.ensure_object("X", "object");
        pdb.graph.ensure_object("Y", "object");
        pdb.graph.set_dim_bound("X", 2);
        pdb.graph.set_dim_bound("Y", 2);

        pdb.register(make_entry("f", "f", "X", "Y", "test"));
        assert_eq!(pdb.graph().version(), 1);
        assert_eq!(pdb.graph().morphism_count(), 1);
    }
}

fn canonical_law_bytes(law: &CrystallizedLaw) -> Vec<u8> {
    let mut bytes = Vec::new();

    bytes.extend(law.law_hash.as_bytes());

    let mut proofs = law.proof_hashes.clone();
    proofs.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    for p in proofs {
        bytes.extend(p.as_bytes());
    }

    let mut morphisms = law.morphism_ids.clone();
    morphisms.sort();
    for m in morphisms {
        bytes.extend(m.as_bytes());
    }

    bytes
}

fn build_merkle_tree(mut leaves: Vec<MerkleHash>) -> MerkleHash {
    if leaves.is_empty() {
        return blake3::hash(b"EMPTY_AUTOPDB");
    }

    while leaves.len() > 1 {
        let mut next_level = Vec::new();

        for pair in leaves.chunks(2) {
            let combined = if pair.len() == 2 {
                [pair[0].as_bytes().as_slice(), pair[1].as_bytes().as_slice()].concat()
            } else {
                [pair[0].as_bytes().as_slice(), pair[0].as_bytes().as_slice()].concat()
            };

            next_level.push(blake3::hash(&combined));
        }

        leaves = next_level;
    }

    leaves[0]
}

impl AutoPDB {
    fn compute_law_hash(&self, pcir: &PCIR) -> LawHash {
        let mut hasher = blake3::Hasher::new();

        for inst in &pcir.instruction_tape {
            hasher.update(inst.as_bytes());
        }

        hasher.update(pcir.file_name.as_bytes());

        hasher.finalize()
    }

    fn extract_domain(&self, pcir: &PCIR) -> String {
        format!("DAG:{}:{}", pcir.instruction_tape.len(), pcir.module)
    }

    fn extract_codomain(&self, pcir: &PCIR) -> String {
        format!("FiniteGroupOrder:{:?}", pcir.fundamental_group_order)
    }

    pub fn crystallize_lambda(&mut self, pcir: &PCIR) -> Result<LawHash, String> {
        // 1. Compute global structural fingerprint
        let law_hash = self.compute_law_hash(pcir);

        // 2. If already crystallized, collapse to existing crystal
        if let Some(existing) = self.structural_index.get(&law_hash.to_hex().to_string()) {
            return Ok(*existing);
        }

        // 3. Extract morphism and proof lineage
        let proof_hashes: Vec<ProofHash> = vec![];

        let morphism_ids: Vec<String> = pcir.instruction_tape.to_vec();

        let law = CrystallizedLaw {
            law_hash,
            proof_hashes,
            morphism_ids,
            domain_signature: self.extract_domain(pcir),
            codomain_signature: self.extract_codomain(pcir),
        };

        // 4. Inject into Diamond Tier
        self.diamond_tier.insert(law_hash, law.clone());

        // 5. Update structural index
        self.structural_index
            .insert(law_hash.to_hex().to_string(), law_hash);

        Ok(law_hash)
    }

    pub fn retrieve(&self, law_hash: &LawHash) -> Option<&CrystallizedLaw> {
        self.diamond_tier.get(law_hash)
    }

    pub fn persist_with_merkle(&mut self) -> Result<MerkleHash, String> {
        let mut laws: Vec<&CrystallizedLaw> = self.diamond_tier.values().collect();

        laws.sort_by(|a, b| a.law_hash.as_bytes().cmp(b.law_hash.as_bytes()));

        let mut leaves = Vec::new();

        for law in &laws {
            let bytes = canonical_law_bytes(law);
            leaves.push(blake3::hash(&bytes));
        }

        let root = build_merkle_tree(leaves);

        create_dir_all(&self.snapshot_path).map_err(|e| e.to_string())?;

        let snapshot_file = self.snapshot_path.join("autopdb_snapshot.bin");

        let mut file = File::create(snapshot_file).map_err(|e| e.to_string())?;

        let serialized = bincode::serialize(&self.diamond_tier).map_err(|e| e.to_string())?;

        file.write_all(&serialized).map_err(|e| e.to_string())?;

        self.merkle_root = Some(root);

        Ok(root)
    }

    pub fn persist_and_anchor(
        &mut self,
        timestamp_service: &dyn TimestampAuthority,
    ) -> Result<AnchorRecord, String> {
        let root = self.persist_with_merkle()?;

        let payload = format!("ANOMALON_AUTOPDB_ROOT::{}", root.to_hex());

        let tx_id = timestamp_service
            .anchor(payload.as_bytes())
            .map_err(|e| e.to_string())?;

        let timestamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs();

        let record = AnchorRecord {
            merkle_root: root,
            timestamp,
            external_tx_id: tx_id,
        };

        self.historical_roots.push(root);
        self.anchor_history.push(record.clone());

        Ok(record)
    }

    pub fn verify_anchor(
        &self,
        authority: &dyn TimestampAuthority,
        record: &AnchorRecord,
    ) -> Result<(), String> {
        let payload = format!("ANOMALON_AUTOPDB_ROOT::{}", record.merkle_root.to_hex());

        authority
            .verify(record.external_tx_id.clone(), payload.as_bytes())
            .map_err(|e| e.to_string())
    }
}

pub struct PCIR {
    pub instruction_tape: Vec<String>,
    pub fundamental_group_order: Option<usize>,
    pub target_level: usize,
    pub module: String,
    pub file_name: String,
}
impl PCIR {
    pub fn digest(&self) -> [u8; 32] {
        [0; 32]
    }
}
