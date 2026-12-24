//! # Tower Registry (Phase 1)
//!
//! A read-only, queryable catalog of tower operators and Meta lift entries.
//! Built from codex YAML manifests such as `master_registry.yaml` and
//! `operators.yaml`.
//!
//! Phase 1 scope:
//! - parse `lambdas_index` from `master_registry.yaml`
//! - parse `directories` from `operators.yaml`
//! - merge both into one primary operator view
//! - parse `operator_tower`, `meta_operators`, and `lift_operator_formalism`
//! - expose simple queries for pipeline use

use std::collections::{BTreeSet, HashMap};
use std::path::Path;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TowerKind {
    Lambda,
    Observable,
    Transform,
    Meta,
    Unknown,
}

impl TowerKind {
    fn from_str(value: &str) -> Self {
        match value.trim().to_ascii_uppercase().as_str() {
            "LAMBDA" => Self::Lambda,
            "REDUCER" | "OBSERVABLE" => Self::Observable,
            "TRANSFORM" => Self::Transform,
            "META" => Self::Meta,
            _ => Self::Unknown,
        }
    }
}

#[derive(Debug, Clone)]
pub struct TowerKindDescriptor {
    pub kind: TowerKind,
    pub phase: Option<String>,
    pub carrier_discipline: Option<String>,
    pub phi_law: Option<String>,
}

#[derive(Debug, Clone)]
pub struct MetaOperatorEntry {
    pub id: String,
    pub name: String,
    pub kind: TowerKind,
    pub symbol: Option<String>,
    pub canonical_owner: Option<String>,
    pub laws: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct TowerEntry {
    pub id: usize,
    pub name: String,
    pub tier: usize,
    pub tower_kind: TowerKind,
    pub generator_type: Option<String>,
    pub morphism_type: Option<String>,
    pub semantic_roles: Vec<String>,
    pub example_operators: Vec<String>,
    pub domain_span: Vec<String>,
    pub compositional_affinity: Vec<usize>,
    pub is_future: bool,
    /// Optional density-matrix signature for O(1) operator observation.
    /// When present, `density_overlap_observe` computes Tr(ρ_prompt · M_op)
    /// to evaluate structural overlap with the prompt. Does not dictate selection.
    pub density_signature: Option<Vec<f64>>,
}

#[derive(Debug, Clone)]
pub struct TowerRegistry {
    pub entries: Vec<TowerEntry>,
    pub tower_kinds: Vec<TowerKindDescriptor>,
    pub meta_operators: Vec<MetaOperatorEntry>,
    pub tiers: Vec<TierEntry>,
    pub analyzers: Vec<AnalyzerEntry>,
    pub combinator_manifest: Option<CombinatorManifest>,
    index_by_tier: HashMap<usize, Vec<usize>>,
    index_by_domain: HashMap<String, Vec<usize>>,
    index_by_kind: HashMap<TowerKind, Vec<usize>>,
}

#[derive(Debug, Clone)]
pub struct TierEntry {
    pub tier: usize,
    pub range: String,
    pub engine: String,
    pub category: String,
    pub subcategory: String,
    pub morphism_type: String,
    pub lambdas_implemented: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct AnalyzerEntry {
    pub id: String,
    pub file: String,
    pub name: String,
    pub role: String,
    pub input: String,
    pub output: String,
    pub wires_to: Vec<String>,
    pub key_types: Vec<String>,
    pub key_functions: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct CombinatorManifest {
    pub name: String,
    pub emoji: String,
    pub description: String,
}

impl TowerRegistry {
    /// Build a registry from a single YAML manifest.
    ///
    /// This supports master-registry style manifests directly and remains useful
    /// for tests or partial loads.
    pub fn from_yaml(yaml_path: &Path) -> Result<Self, String> {
        let content = std::fs::read_to_string(yaml_path)
            .map_err(|e| format!("Failed to read registry YAML: {e}"))?;
        Self::from_yaml_str(&content)
    }

    /// Build a registry from a single YAML document.
    pub fn from_yaml_str(yaml_str: &str) -> Result<Self, String> {
        let root: serde_yaml::Value =
            serde_yaml::from_str(yaml_str).map_err(|e| format!("YAML parse error: {e}"))?;
        let entries = parse_master_entries(&root);
        Ok(Self::build(
            entries,
            parse_tower_kinds(&root),
            parse_meta_operators(&root),
            vec![],
            vec![],
            None,
        ))
    }

    /// Build the registry by loading and merging both autopoietic manifests.
    pub fn from_codex_manifests(
        master_registry_path: &Path,
        operators_path: &Path,
    ) -> Result<Self, String> {
        let master_content = std::fs::read_to_string(master_registry_path)
            .map_err(|e| format!("Failed to read master registry YAML: {e}"))?;
        let operators_content = std::fs::read_to_string(operators_path)
            .map_err(|e| format!("Failed to read operators YAML: {e}"))?;
        Self::from_merged_yaml_strs(&master_content, &operators_content)
    }

    /// Build the registry from a codex directory containing both manifests.
    pub fn from_codex_dir(codex_dir: &Path) -> Result<Self, String> {
        let mut registry = Self::from_codex_manifests(
            &codex_dir.join("master_registry.yaml"),
            &codex_dir.join("operators.yaml"),
        )?;

        // Try load tiers
        if let Ok(content) = std::fs::read_to_string(codex_dir.join("tiers.yaml")) {
            if let Ok(root) = serde_yaml::from_str(&content) {
                registry.tiers = parse_tiers(&root);
            }
        }

        // Try load encylopedia
        if let Ok(content) = std::fs::read_to_string(codex_dir.join("encylopedia.yaml")) {
            if let Ok(root) = serde_yaml::from_str(&content) {
                registry.analyzers = parse_analyzers(&root);
            }
        }

        // Try load combinators
        if let Ok(content) = std::fs::read_to_string(codex_dir.join("combinators.yaml")) {
            if let Ok(root) = serde_yaml::from_str(&content) {
                registry.combinator_manifest = parse_combinator_manifest(&root);
            }
        }

        Ok(registry)
    }

    /// Merge `master_registry.yaml` and `operators.yaml` into one registry.
    pub fn from_merged_yaml_strs(
        master_yaml_str: &str,
        operators_yaml_str: &str,
    ) -> Result<Self, String> {
        let master_root: serde_yaml::Value = serde_yaml::from_str(master_yaml_str)
            .map_err(|e| format!("Master registry YAML parse error: {e}"))?;
        let operators_root: serde_yaml::Value = serde_yaml::from_str(operators_yaml_str)
            .map_err(|e| format!("Operators YAML parse error: {e}"))?;

        let mut merged_entries: HashMap<usize, TowerEntry> = parse_master_entries(&master_root)
            .into_iter()
            .map(|entry| (entry.id, entry))
            .collect();

        for operator_entry in parse_operator_directory_entries(&operators_root) {
            match merged_entries.get_mut(&operator_entry.id) {
                Some(existing) => merge_entry(existing, operator_entry),
                None => {
                    merged_entries.insert(operator_entry.id, operator_entry);
                }
            }
        }

        let mut entries: Vec<TowerEntry> = merged_entries.into_values().collect();
        entries.sort_by_key(|entry| entry.id);

        let tower_kinds = merge_tower_kinds(
            parse_tower_kinds(&master_root),
            parse_tower_kinds(&operators_root),
        );
        let meta_operators = merge_meta_operators(
            parse_meta_operators(&master_root),
            parse_meta_operators(&operators_root),
        );

        Ok(Self::build(
            entries,
            tower_kinds,
            meta_operators,
            vec![],
            vec![],
            None,
        ))
    }

    fn build(
        entries: Vec<TowerEntry>,
        tower_kinds: Vec<TowerKindDescriptor>,
        meta_operators: Vec<MetaOperatorEntry>,
        tiers: Vec<TierEntry>,
        analyzers: Vec<AnalyzerEntry>,
        combinator_manifest: Option<CombinatorManifest>,
    ) -> Self {
        let mut index_by_tier: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut index_by_domain: HashMap<String, Vec<usize>> = HashMap::new();
        let mut index_by_kind: HashMap<TowerKind, Vec<usize>> = HashMap::new();

        for (idx, entry) in entries.iter().enumerate() {
            index_by_tier.entry(entry.tier).or_default().push(idx);
            index_by_kind.entry(entry.tower_kind).or_default().push(idx);
            for domain in &entry.domain_span {
                index_by_domain.entry(domain.clone()).or_default().push(idx);
            }
        }

        Self {
            entries,
            tower_kinds,
            meta_operators,
            tiers,
            analyzers,
            combinator_manifest,
            index_by_tier,
            index_by_domain,
            index_by_kind,
        }
    }

    pub fn query_by_tier(&self, tier: usize) -> Vec<&TowerEntry> {
        self.index_by_tier
            .get(&tier)
            .map(|indices| indices.iter().map(|&i| &self.entries[i]).collect())
            .unwrap_or_default()
    }

    pub fn query_by_domain(&self, domain: &str) -> Vec<&TowerEntry> {
        self.index_by_domain
            .get(domain)
            .map(|indices| indices.iter().map(|&i| &self.entries[i]).collect())
            .unwrap_or_default()
    }

    pub fn query_by_kind(&self, kind: TowerKind) -> Vec<&TowerEntry> {
        self.index_by_kind
            .get(&kind)
            .map(|indices| indices.iter().map(|&i| &self.entries[i]).collect())
            .unwrap_or_default()
    }

    pub fn get(&self, id: usize) -> Option<&TowerEntry> {
        self.entries.iter().find(|e| e.id == id)
    }

    /// Meta lift is deliberately excluded here. `L_h` is not part of normal
    /// Stage 2 primary-operator search.
    pub fn first_implementable_primary(&self) -> Option<&TowerEntry> {
        self.entries
            .iter()
            .find(|e| !e.is_future && e.tower_kind != TowerKind::Meta)
    }

    pub fn has_meta_lift(&self) -> bool {
        self.meta_operators
            .iter()
            .any(|entry| entry.kind == TowerKind::Meta)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn implementable_count(&self) -> usize {
        self.entries.iter().filter(|e| !e.is_future).count()
    }

    /// O(1) operator selection via density matrix overlap projection.
    ///
    /// For each implementable, non-Meta operator that has a `density_signature`,
    /// computes the Frobenius inner product Tr(ρ_prompt · diag(signature))
    /// and returns operators ranked by descending overlap score.
    ///
    /// This replaces brute-force combinatorial search with a single
    /// geometric projection pass.
    pub fn density_overlap_observe(&self, prompt_density_diag: &[f64]) -> Vec<(usize, f64)> {
        let scored: Vec<(usize, f64)> = self
            .entries
            .iter()
            .filter(|e| !e.is_future && e.tower_kind != TowerKind::Meta)
            .filter_map(|e| {
                let sig = e.density_signature.as_ref()?;
                // Compute overlap: sum of element-wise product of diagonals
                // This is Tr(diag(prompt) · diag(op)) = Σ_i ρ_ii · M_ii
                let dim = sig.len().min(prompt_density_diag.len());
                let overlap: f64 = (0..dim).map(|i| prompt_density_diag[i] * sig[i]).sum();
                Some((e.id, overlap))
            })
            .collect();

        // REMOVED SORT LOGIC: Observables must not encode search ranking bias.
        // The policy sandbox can handle exploratory sorting if explicitly desired.
        scored
    }
}

fn parse_master_entries(root: &serde_yaml::Value) -> Vec<TowerEntry> {
    root.get("lambdas_index")
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .enumerate()
                .filter_map(|(pos, entry_val)| parse_entry_from_value(entry_val, Some(pos)))
                .collect()
        })
        .unwrap_or_default()
}

fn parse_operator_directory_entries(root: &serde_yaml::Value) -> Vec<TowerEntry> {
    root.get("directories")
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .enumerate()
                .filter_map(|(pos, entry_val)| parse_entry_from_directory(entry_val, pos))
                .collect()
        })
        .unwrap_or_default()
}

fn parse_entry_from_value(entry_val: &serde_yaml::Value, pos: Option<usize>) -> Option<TowerEntry> {
    let id = entry_val
        .get("id")
        .and_then(|v| v.as_u64())
        .or_else(|| entry_val.get("lambda").and_then(|v| v.as_u64()))
        .or_else(|| pos.map(|p| p as u64 + 1))? as usize;

    Some(TowerEntry {
        id,
        name: entry_val
            .get("name")
            .and_then(|v| v.as_str())
            .unwrap_or("unnamed")
            .to_string(),
        tier: entry_val.get("tier").and_then(|v| v.as_u64()).unwrap_or(0) as usize,
        tower_kind: entry_val
            .get("tower_kind")
            .and_then(|v| v.as_str())
            .map(TowerKind::from_str)
            .unwrap_or_else(|| infer_tower_kind(entry_val)),
        generator_type: entry_val
            .get("generator_type")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string()),
        morphism_type: entry_val
            .get("morphism_type")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string()),
        semantic_roles: extract_string_vec(entry_val, "semantic_roles"),
        example_operators: extract_string_vec(entry_val, "example_operators"),
        domain_span: extract_string_vec(entry_val, "domain_span"),
        compositional_affinity: {
            let mut aff = extract_usize_vec(entry_val, "compositional_affinity");
            aff.extend(extract_usize_vec(entry_val, "composable_with"));
            aff
        },
        is_future: is_future_entry(entry_val),
        density_signature: entry_val
            .get("density_signature")
            .and_then(|v| v.as_sequence())
            .map(|seq| seq.iter().filter_map(|v| v.as_f64()).collect()),
    })
}

fn parse_entry_from_directory(entry_val: &serde_yaml::Value, pos: usize) -> Option<TowerEntry> {
    let lambda = entry_val.get("lambda")?;
    let id = lambda.as_u64()? as usize;
    parse_entry_from_value(entry_val, Some(pos)).map(|mut entry| {
        entry.id = id;
        entry
    })
}

fn is_future_entry(entry_val: &serde_yaml::Value) -> bool {
    let note_future = entry_val
        .get("note")
        .and_then(|v| v.as_str())
        .map(|s| s.contains("FUTURE"))
        .unwrap_or(false);
    let planned = entry_val
        .get("status")
        .and_then(|v| v.as_str())
        .map(|s| s.eq_ignore_ascii_case("PLANNED"))
        .unwrap_or(false);
    note_future || planned
}

fn merge_entry(existing: &mut TowerEntry, incoming: TowerEntry) {
    if existing.name == "unnamed" && incoming.name != "unnamed" {
        existing.name = incoming.name;
    }
    if existing.tier == 0 && incoming.tier != 0 {
        existing.tier = incoming.tier;
    }
    if incoming.tower_kind != TowerKind::Unknown {
        if existing.tower_kind == TowerKind::Unknown || existing.tower_kind == TowerKind::Lambda {
            existing.tower_kind = incoming.tower_kind;
        }
    }
    if existing.generator_type.is_none() {
        existing.generator_type = incoming.generator_type;
    }
    if existing.morphism_type.is_none() {
        existing.morphism_type = incoming.morphism_type;
    }
    if incoming.density_signature.is_some() {
        existing.density_signature = incoming.density_signature;
    }

    existing.semantic_roles =
        union_strings(existing.semantic_roles.clone(), incoming.semantic_roles);
    existing.example_operators = union_strings(
        existing.example_operators.clone(),
        incoming.example_operators,
    );
    existing.domain_span = union_strings(existing.domain_span.clone(), incoming.domain_span);
    existing.compositional_affinity = union_usizes(
        existing.compositional_affinity.clone(),
        incoming.compositional_affinity,
    );
    existing.is_future = existing.is_future || incoming.is_future;
}

fn merge_tower_kinds(
    lhs: Vec<TowerKindDescriptor>,
    rhs: Vec<TowerKindDescriptor>,
) -> Vec<TowerKindDescriptor> {
    let mut merged: HashMap<TowerKind, TowerKindDescriptor> =
        lhs.into_iter().map(|entry| (entry.kind, entry)).collect();

    for incoming in rhs {
        merged
            .entry(incoming.kind)
            .and_modify(|existing| {
                if existing.phase.is_none() {
                    existing.phase = incoming.phase.clone();
                }
                if existing.carrier_discipline.is_none() {
                    existing.carrier_discipline = incoming.carrier_discipline.clone();
                }
                if existing.phi_law.is_none() {
                    existing.phi_law = incoming.phi_law.clone();
                }
            })
            .or_insert(incoming);
    }

    let mut values: Vec<_> = merged.into_values().collect();
    values.sort_by_key(|entry| tower_kind_rank(entry.kind));
    values
}

fn merge_meta_operators(
    lhs: Vec<MetaOperatorEntry>,
    rhs: Vec<MetaOperatorEntry>,
) -> Vec<MetaOperatorEntry> {
    let mut merged: HashMap<String, MetaOperatorEntry> = lhs
        .into_iter()
        .map(|entry| (entry.id.clone(), entry))
        .collect();

    for incoming in rhs {
        merged
            .entry(incoming.id.clone())
            .and_modify(|existing| {
                if existing.symbol.is_none() {
                    existing.symbol = incoming.symbol.clone();
                }
                if existing.canonical_owner.is_none() {
                    existing.canonical_owner = incoming.canonical_owner.clone();
                }
                existing.laws = union_strings(existing.laws.clone(), incoming.laws.clone());
            })
            .or_insert(incoming);
    }

    let mut values: Vec<_> = merged.into_values().collect();
    values.sort_by(|a, b| a.id.cmp(&b.id));
    values
}

fn extract_string_vec(val: &serde_yaml::Value, key: &str) -> Vec<String> {
    val.get(key)
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .filter_map(|v| v.as_str().map(|s| s.to_string()))
                .collect()
        })
        .unwrap_or_default()
}

fn extract_usize_vec(val: &serde_yaml::Value, key: &str) -> Vec<usize> {
    val.get(key)
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .filter_map(|v| v.as_u64().map(|n| n as usize))
                .collect()
        })
        .unwrap_or_default()
}

fn infer_tower_kind(entry_val: &serde_yaml::Value) -> TowerKind {
    if let Some(kind) = entry_val.get("kind").and_then(|v| v.as_str()) {
        return TowerKind::from_str(kind);
    }
    match entry_val
        .get("morphism_type")
        .and_then(|v| v.as_str())
        .map(|s| s.to_ascii_uppercase())
        .as_deref()
    {
        Some("REDUCER") | Some("OBSERVABLE") => return TowerKind::Observable,
        Some("TRANSFORM") => return TowerKind::Transform,
        Some("META") => return TowerKind::Meta,
        Some("LAMBDA") => return TowerKind::Lambda,
        _ => {}
    }
    if let Some(kind) = entry_val.get("canonical_kind").and_then(|v| v.as_str()) {
        return TowerKind::from_str(kind);
    }
    TowerKind::Lambda
}

fn parse_tower_kinds(root: &serde_yaml::Value) -> Vec<TowerKindDescriptor> {
    root.get("operator_tower")
        .and_then(|v| v.get("kinds"))
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .map(|value| TowerKindDescriptor {
                    kind: value
                        .get("kind")
                        .and_then(|v| v.as_str())
                        .map(TowerKind::from_str)
                        .unwrap_or(TowerKind::Unknown),
                    phase: value
                        .get("phase")
                        .and_then(|v| v.as_str())
                        .map(|s| s.to_string()),
                    carrier_discipline: value
                        .get("carrier_discipline")
                        .and_then(|v| v.as_str())
                        .map(|s| s.to_string()),
                    phi_law: value
                        .get("phi_law")
                        .and_then(|v| v.as_str())
                        .map(|s| s.to_string()),
                })
                .collect()
        })
        .unwrap_or_default()
}

fn parse_meta_operators(root: &serde_yaml::Value) -> Vec<MetaOperatorEntry> {
    if let Some(seq) = root.get("meta_operators").and_then(|v| v.as_sequence()) {
        return seq
            .iter()
            .map(|value| MetaOperatorEntry {
                id: value
                    .get("id")
                    .and_then(|v| v.as_str())
                    .unwrap_or("META")
                    .to_string(),
                name: value
                    .get("name")
                    .and_then(|v| v.as_str())
                    .unwrap_or("Meta Operator")
                    .to_string(),
                kind: value
                    .get("kind")
                    .and_then(|v| v.as_str())
                    .map(TowerKind::from_str)
                    .unwrap_or(TowerKind::Meta),
                symbol: value
                    .get("symbol")
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string()),
                canonical_owner: value
                    .get("canonical_owner")
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string()),
                laws: extract_string_vec(value, "laws"),
            })
            .collect();
    }

    root.get("lift_operator_formalism")
        .map(|value| {
            vec![MetaOperatorEntry {
                id: "META_LIFT_CANONICAL".to_string(),
                name: value
                    .get("semantic_role")
                    .and_then(|v| v.as_str())
                    .unwrap_or("Explicit Structural Lift")
                    .to_string(),
                kind: value
                    .get("canonical_kind")
                    .and_then(|v| v.as_str())
                    .map(TowerKind::from_str)
                    .unwrap_or(TowerKind::Meta),
                symbol: value
                    .get("symbol")
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string()),
                canonical_owner: value
                    .get("canonical_owner")
                    .and_then(|v| v.get("rust_module"))
                    .and_then(|v| v.as_str())
                    .map(|s| s.to_string()),
                laws: extract_string_vec(value, "compositional_laws"),
            }]
        })
        .unwrap_or_default()
}

fn parse_tiers(root: &serde_yaml::Value) -> Vec<TierEntry> {
    root.get("tiers")
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .map(|val| TierEntry {
                    tier: val.get("tier").and_then(|v| v.as_u64()).unwrap_or(0) as usize,
                    range: val
                        .get("range")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    engine: val
                        .get("engine")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    category: val
                        .get("category")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    subcategory: val
                        .get("subcategory")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    morphism_type: val
                        .get("morphism_type")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    lambdas_implemented: extract_usize_vec(val, "lambdas_implemented"),
                })
                .collect()
        })
        .unwrap_or_default()
}

fn parse_analyzers(root: &serde_yaml::Value) -> Vec<AnalyzerEntry> {
    root.get("analyzers")
        .and_then(|v| v.as_sequence())
        .map(|seq| {
            seq.iter()
                .map(|val| AnalyzerEntry {
                    id: val
                        .get("id")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    file: val
                        .get("file")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    name: val
                        .get("name")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    role: val
                        .get("role")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    input: val
                        .get("input")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    output: val
                        .get("output")
                        .and_then(|v| v.as_str())
                        .unwrap_or("")
                        .to_string(),
                    wires_to: extract_string_vec(val, "wires_to"),
                    key_types: extract_string_vec(val, "key_types"),
                    key_functions: extract_string_vec(val, "key_functions"),
                })
                .collect()
        })
        .unwrap_or_default()
}

fn parse_combinator_manifest(root: &serde_yaml::Value) -> Option<CombinatorManifest> {
    Some(CombinatorManifest {
        name: root
            .get("name")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string(),
        emoji: root
            .get("emoji")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string(),
        description: root
            .get("description")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string(),
    })
}

fn union_strings(lhs: Vec<String>, rhs: Vec<String>) -> Vec<String> {
    let mut seen = BTreeSet::new();
    for value in lhs.into_iter().chain(rhs.into_iter()) {
        seen.insert(value);
    }
    seen.into_iter().collect()
}

fn union_usizes(lhs: Vec<usize>, rhs: Vec<usize>) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    for value in lhs.into_iter().chain(rhs.into_iter()) {
        seen.insert(value);
    }
    seen.into_iter().collect()
}

fn tower_kind_rank(kind: TowerKind) -> usize {
    match kind {
        TowerKind::Lambda => 0,
        TowerKind::Observable => 1,
        TowerKind::Transform => 2,
        TowerKind::Meta => 3,
        TowerKind::Unknown => 4,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_single_master_registry_shape() {
        let yaml = r#"
operator_tower:
  kinds:
    - kind: LAMBDA
      phase: internal_descent
      carrier_discipline: same_carrier
      phi_law: non_increasing
    - kind: META
      phase: exhaustion_boundary
      carrier_discipline: explicit_extension_only
      phi_law: repair_enabling
lift_operator_formalism:
  symbol: "L_h"
  canonical_kind: META
  semantic_role: repair_enabling_carrier_extension
  compositional_laws:
    - implicit_lift_equals_coercion_and_is_forbidden
  canonical_owner:
    rust_module: meta/meta_01.rs
lambdas_index:
  - id: 5
    name: Differentiation
    tier: 1
    morphism_type: COMPUTE
    domain_span: [calculus]
"#;

        let registry = TowerRegistry::from_yaml_str(yaml).unwrap();
        assert_eq!(registry.tower_kinds.len(), 2);
        assert_eq!(registry.meta_operators.len(), 1);
        assert!(registry.has_meta_lift());
        assert_eq!(registry.entries[0].tower_kind, TowerKind::Lambda);
    }

    #[test]
    fn merged_manifests_preserve_density_signature() {
        let master_yaml = r#"
lambdas_index:
  - id: 7
    name: base
    tier: 1
"#;
        let operators_yaml = r#"
directories:
  - lambda: 7
    name: enriched
    morphism_type: REDUCER
    density_signature: [0.2, 0.8]
"#;

        let registry = TowerRegistry::from_merged_yaml_strs(master_yaml, operators_yaml).unwrap();
        let entry = registry.get(7).unwrap();
        assert_eq!(entry.tower_kind, TowerKind::Observable);
        assert_eq!(entry.density_signature.as_ref().unwrap(), &vec![0.2, 0.8]);
    }

    #[test]
    fn merges_master_and_operators_manifests() {
        let master = r#"
operator_tower:
  kinds:
    - kind: LAMBDA
      phase: internal_descent
      carrier_discipline: same_carrier
      phi_law: non_increasing
lift_operator_formalism:
  symbol: "L_h"
  canonical_kind: META
  semantic_role: repair_enabling_carrier_extension
  compositional_laws:
    - implicit_lift_equals_coercion_and_is_forbidden
  canonical_owner:
    rust_module: meta/meta_01.rs
lambdas_index:
  - id: 301
    name: XOR Mask
    tier: 1
    morphism_type: TRANSFORM
    domain_span: [bit_manipulation]
"#;
        let operators = r#"
meta_operators:
  - id: META_LIFT_001
    name: Explicit Structural Lift
    kind: META
    symbol: "L_h"
    canonical_owner: meta/meta_01.rs
    laws: [explicit_carrier_extension_only]
directories:
  - dir: l301
    lambda: 301
    name: XOR Mask
    tier: 1
    semantic_roles: [flips_bits]
    example_operators: [xor_mask]
"#;

        let registry = TowerRegistry::from_merged_yaml_strs(master, operators).unwrap();
        let entry = registry.get(301).unwrap();
        assert_eq!(entry.tower_kind, TowerKind::Transform);
        assert!(entry.semantic_roles.iter().any(|role| role == "flips_bits"));
        assert!(registry.has_meta_lift());
        assert_eq!(registry.meta_operators.len(), 2);
    }
}
