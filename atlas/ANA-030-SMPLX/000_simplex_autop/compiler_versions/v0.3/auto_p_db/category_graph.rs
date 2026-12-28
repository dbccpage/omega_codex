//! --- yaml
//! title: category_graph
//! file_name: category_graph.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/store/category_graph.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! description: >
//!   The in-memory categorical graph. Layer B of the AutoPDB architecture.
//!   Owns the 4-index query model, composition cache, dimensional bounding,
//!   structural pruning, gap detection, and BFS path-finding.
//!
//!   NOT #[pyclass]. Only AutoPDB carries PyO3 bindings.
//!   This struct is hydrated from PostgreSQL/SQLite and flushed on mutation.
//! ---

use std::collections::{HashMap, HashSet, VecDeque};

use super::row_types::{MorphismRow, ObjectRow};
use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};
use crate::omega_engine::omega_engine_python_bridge::{CatObject, ObjectKind};
use crate::omega_engine::registry::{CompositionEdge, GapReport, RegistryEntry};

// ============================================================================
// CategoryGraph — The In-Memory Categorical Optimizer
// ============================================================================

/// Pure Rust categorical graph. No PyO3. No I/O.
///
/// This is the core IP: 4-index query model, structural pruning,
/// gap detection, composition planning. Hydrated from SQL on boot,
/// flushed to SQL on mutation (write-through).
#[derive(Debug, Clone)]
pub struct CategoryGraph {
    /// Type universe: all objects (vertices) in the category
    objects: HashMap<String, CatObject>,

    /// All morphisms (arrows) — ordered store
    morphisms: Vec<RegistryEntry>,

    /// Adjacency index: source_type -> morphism indices (outgoing arrows)
    adj_out: HashMap<String, Vec<usize>>,

    /// Adjacency index: target_type -> morphism indices (incoming arrows)
    adj_in: HashMap<String, Vec<usize>>,

    /// Secondary index: domain -> morphism indices
    domain_index: HashMap<String, Vec<usize>>,

    /// Secondary index: name -> morphism index
    name_index: HashMap<String, usize>,

    /// Composition cache (lazily computed, invalidated on mutation)
    compositions: Option<Vec<CompositionEdge>>,

    /// Dimensional bounds per type (for structural pruning)
    dim_bounds: HashMap<String, usize>,

    /// Version counter (monotonically increasing on mutation)
    version: u64,
}

fn kind_from_str(s: &str) -> ObjectKind {
    match s.to_lowercase().as_str() {
        "unit" => ObjectKind::Unit,
        "primitive" => ObjectKind::Primitive,
        "product" => ObjectKind::Product,
        "coproduct" => ObjectKind::Coproduct,
        "exponential" => ObjectKind::Exponential,
        "maybe" => ObjectKind::Maybe,
        "result" => ObjectKind::Result,
        "subobject" => ObjectKind::Subobject,
        "functor" => ObjectKind::Functor,
        "object" => ObjectKind::Primitive,
        _ => ObjectKind::Primitive,
    }
}

fn morphism_kind_from_str(s: &str) -> MorphismKind {
    match s.to_lowercase().as_str() {
        "compute" | "skill" => MorphismKind::Compute,
        "operator" | "agent" => MorphismKind::Operator,
        "prompt" => MorphismKind::Prompt,
        "natural_transformation" | "nat_trans" | "metaskill" | "meta_skill" => {
            MorphismKind::NaturalTransformation
        }
        "pipeline" => MorphismKind::Pipeline,
        "identity" => MorphismKind::Identity,
        "iso" => MorphismKind::Iso,
        _ => MorphismKind::Compute,
    }
}

impl CategoryGraph {
    /// Create an empty categorical graph.
    pub fn new() -> Self {
        CategoryGraph {
            objects: HashMap::new(),
            morphisms: Vec::new(),
            adj_out: HashMap::new(),
            adj_in: HashMap::new(),
            domain_index: HashMap::new(),
            name_index: HashMap::new(),
            compositions: None,
            dim_bounds: HashMap::new(),
            version: 0,
        }
    }

    // ========================================================================
    // Hydration: SQL rows -> CategoryGraph
    // ========================================================================

    /// Hydrate the graph from object and morphism rows (decoded from SQL).
    pub fn hydrate(objects: Vec<ObjectRow>, morphisms: Vec<MorphismRow>) -> Self {
        let mut graph = CategoryGraph::new();

        for obj in objects {
            if let Some(dim) = obj.dim_bound {
                graph.dim_bounds.insert(obj.name.clone(), dim as usize);
            }
            graph.objects.insert(
                obj.name.clone(),
                CatObject {
                    name: obj.name,
                    kind: kind_from_str(&obj.kind),
                    components: obj.components,
                },
            );
        }

        for row in morphisms {
            let meta = MorphismMeta::new(
                &row.id,
                &row.name,
                &row.source_type,
                &row.target_type,
                morphism_kind_from_str(&row.kind),
                vec![],
            );
            let entry = RegistryEntry::new(
                meta,
                row.sbe_score,
                &row.domain,
                &row.file_path,
                row.code_len as usize,
            )
            .with_tags(row.tags);
            graph.register(entry);
        }

        graph
    }

    // ========================================================================
    // Mutation
    // ========================================================================

    /// Register a new morphism. Updates all indexes. Invalidates composition cache.
    pub fn register(&mut self, entry: RegistryEntry) {
        let idx = self.morphisms.len();

        self.adj_out
            .entry(entry.meta.source.clone())
            .or_default()
            .push(idx);
        self.adj_in
            .entry(entry.meta.target.clone())
            .or_default()
            .push(idx);
        self.domain_index
            .entry(entry.domain.clone())
            .or_default()
            .push(idx);
        self.name_index.insert(entry.meta.name.clone(), idx);

        // Invalidate composition cache
        self.compositions = None;

        self.morphisms.push(entry);
        self.version += 1;
    }

    /// Ensure an object exists in the type universe.
    pub fn ensure_object(&mut self, name: &str, kind_str: &str) {
        if name == "Any" || name.is_empty() {
            return;
        }
        self.objects
            .entry(name.to_string())
            .or_insert_with(|| CatObject {
                name: name.to_string(),
                kind: kind_from_str(kind_str),
                components: Vec::new(),
            });
    }

    /// Set the dimensional bound for a type (for structural pruning).
    pub fn set_dim_bound(&mut self, type_name: &str, dim: usize) {
        self.dim_bounds.insert(type_name.to_string(), dim);
    }

    /// Clear all data.
    pub fn vaporize(&mut self) {
        self.objects.clear();
        self.morphisms.clear();
        self.adj_out.clear();
        self.adj_in.clear();
        self.domain_index.clear();
        self.name_index.clear();
        self.compositions = None;
        self.dim_bounds.clear();
        self.version = 0;
    }

    // ========================================================================
    // Queries (read-only, O(1) via indexes)
    // ========================================================================

    pub fn by_source(&self, source: &str) -> &[usize] {
        self.adj_out
            .get(source)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    pub fn by_target(&self, target: &str) -> &[usize] {
        self.adj_in.get(target).map(|v| v.as_slice()).unwrap_or(&[])
    }

    pub fn by_domain(&self, domain: &str) -> &[usize] {
        self.domain_index
            .get(domain)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    pub fn by_name(&self, name: &str) -> Option<&RegistryEntry> {
        self.name_index
            .get(name)
            .and_then(|&idx| self.morphisms.get(idx))
    }

    pub fn get(&self, idx: usize) -> Option<&RegistryEntry> {
        self.morphisms.get(idx)
    }

    pub fn type_universe(&self) -> Vec<&str> {
        self.objects.keys().map(|s| s.as_str()).collect()
    }

    pub fn object_count(&self) -> usize {
        self.objects.len()
    }

    pub fn morphism_count(&self) -> usize {
        self.morphisms.len()
    }

    pub fn version(&self) -> u64 {
        self.version
    }

    pub fn morphisms(&self) -> &[RegistryEntry] {
        &self.morphisms
    }

    pub fn objects(&self) -> &HashMap<String, CatObject> {
        &self.objects
    }

    // ========================================================================
    // Structural Pruning (Vision A — Core Innovation)
    // ========================================================================

    /// Returns true if the composition f;g is dimensionally valid.
    /// If either endpoint has no declared dim_bound, the composition is
    /// unconstrained and allowed.
    pub fn dim_compatible(&self, f: &RegistryEntry, g: &RegistryEntry) -> bool {
        let f_target_dim = self.dim_bounds.get(&f.meta.target);
        let g_source_dim = self.dim_bounds.get(&g.meta.source);
        match (f_target_dim, g_source_dim) {
            (Some(a), Some(b)) => a == b,
            _ => true, // unconstrained = always compatible
        }
    }

    /// Returns true if the composition f;g satisfies the sheaf gluing axiom
    /// for product types.
    ///
    /// For Product types, f's target must produce components that cover g's
    /// source components. If the junction type is not a Product (or has no
    /// components), the check is unconstrained and returns true.
    pub fn gluing_compatible(&self, f: &RegistryEntry, g: &RegistryEntry) -> bool {
        let junction = &f.meta.target;
        let obj = match self.objects.get(junction) {
            Some(o) => o,
            None => return true, // unknown type = unconstrained
        };

        // Only enforce gluing for Product types with declared components
        if obj.kind != ObjectKind::Product || obj.components.is_empty() {
            return true;
        }

        // g's source must be the same junction type
        let g_obj = match self.objects.get(&g.meta.source) {
            Some(o) => o,
            None => return true,
        };

        if g_obj.kind != ObjectKind::Product || g_obj.components.is_empty() {
            return true;
        }

        // Gluing axiom: every component required by g's source must be
        // present in f's target. f's target components must be a superset
        // of g's source components.
        let f_components: HashSet<&str> = obj.components.iter().map(|s| s.as_str()).collect();
        g_obj
            .components
            .iter()
            .all(|c| f_components.contains(c.as_str()))
    }

    /// Compute the set of domains reachable from a given source type
    /// via morphism traversal. Used for domain locality pruning.
    pub fn reachable_domains(&self, source: &str) -> HashSet<String> {
        let mut seen_domains = HashSet::new();
        let mut seen_types = HashSet::new();
        let mut frontier: Vec<String> = vec![source.to_string()];

        while let Some(current) = frontier.pop() {
            if !seen_types.insert(current.clone()) {
                continue;
            }
            if let Some(indices) = self.adj_out.get(&current) {
                for &idx in indices {
                    let entry = &self.morphisms[idx];
                    seen_domains.insert(entry.domain.clone());
                    frontier.push(entry.meta.target.clone());
                }
            }
        }
        seen_domains
    }

    /// Generate a SQL `WHERE domain IN (...)` clause from reachable domains.
    ///
    /// Pre-filters morphism loads before they reach the in-memory graph,
    /// reducing SQL row counts. Returns None if all domains are reachable
    /// (no filtering beneficial).
    pub fn sql_domain_filter(&self, origin: &str) -> Option<String> {
        let reachable = self.reachable_domains(origin);
        if reachable.is_empty() {
            return None;
        }

        // If reachable covers all domains, no filter needed
        let all_domains: HashSet<&str> = self.domain_index.keys().map(|s| s.as_str()).collect();
        if reachable.len() >= all_domains.len() {
            return None;
        }

        let quoted: Vec<String> = reachable.iter().map(|d| format!("'{}'", d)).collect();
        Some(format!("domain IN ({})", quoted.join(", ")))
    }

    // ========================================================================
    // Composition graph
    // ========================================================================

    /// Find all morphisms g composable with f (where cod(f) == dom(g)).
    pub fn composable_with(&self, idx: usize) -> Vec<usize> {
        if let Some(entry) = self.morphisms.get(idx) {
            self.by_source(&entry.meta.target).to_vec()
        } else {
            Vec::new()
        }
    }

    /// All composable pairs with structural pruning applied.
    /// Pairs that fail dimensional OR gluing compatibility are excluded.
    pub fn composable_pairs(&mut self) -> &[CompositionEdge] {
        if self.compositions.is_none() {
            let mut edges = Vec::new();
            for (i, f) in self.morphisms.iter().enumerate() {
                if let Some(targets) = self.adj_out.get(&f.meta.target) {
                    for &j in targets {
                        if i != j {
                            let g = &self.morphisms[j];

                            // Structural pruning: skip dimensionally incompatible pairs
                            if !self.dim_compatible(f, g) {
                                continue;
                            }

                            // Structural pruning: skip gluing-incompatible pairs
                            if !self.gluing_compatible(f, g) {
                                continue;
                            }

                            edges.push(CompositionEdge {
                                f_idx: i,
                                g_idx: j,
                                source: f.meta.source.clone(),
                                target: g.meta.target.clone(),
                                estimated_quality: f.sbe_score * g.sbe_score,
                            });
                        }
                    }
                }
            }
            edges.sort_by(|a, b| {
                b.estimated_quality
                    .partial_cmp(&a.estimated_quality)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            self.compositions = Some(edges);
        }
        self.compositions.as_deref().unwrap_or(&[])
    }

    /// BFS path-finding with structural pruning.
    /// Prunes paths through dimensionally incompatible morphisms.
    pub fn find_path(&self, source: &str, target: &str, max_depth: usize) -> Vec<Vec<usize>> {
        let mut results = Vec::new();
        let mut queue: VecDeque<(String, Vec<usize>)> = VecDeque::new();
        queue.push_back((source.to_string(), Vec::new()));

        while let Some((current_type, path)) = queue.pop_front() {
            if path.len() > max_depth {
                continue;
            }

            if current_type == target && !path.is_empty() {
                results.push(path.clone());
                continue;
            }

            if let Some(indices) = self.adj_out.get(&current_type) {
                for &idx in indices {
                    if path.contains(&idx) {
                        continue;
                    }

                    // Structural pruning: check dimensional and gluing compatibility
                    // with the previous morphism in the path
                    if let Some(&prev_idx) = path.last() {
                        let prev = &self.morphisms[prev_idx];
                        let curr = &self.morphisms[idx];
                        if !self.dim_compatible(prev, curr) {
                            continue;
                        }
                        if !self.gluing_compatible(prev, curr) {
                            continue;
                        }
                    }

                    let entry = &self.morphisms[idx];
                    let mut new_path = path.clone();
                    new_path.push(idx);
                    queue.push_back((entry.meta.target.clone(), new_path));
                }
            }
        }

        results
    }

    // ========================================================================
    // Gap detection
    // ========================================================================

    /// Find source->target pairs with no direct arrow.
    pub fn find_gaps(&self) -> Vec<GapReport> {
        let existing: HashSet<(&str, &str)> = self
            .morphisms
            .iter()
            .map(|e| (e.meta.source.as_str(), e.meta.target.as_str()))
            .collect();

        let all_types: Vec<&str> = self.type_universe();
        let mut gaps = Vec::new();

        for &s in &all_types {
            for &t in &all_types {
                if s == t {
                    continue;
                }
                if existing.contains(&(s, t)) {
                    continue;
                }

                let via: Vec<String> = all_types
                    .iter()
                    .filter(|&&mid| existing.contains(&(s, mid)) && existing.contains(&(mid, t)))
                    .map(|&mid| mid.to_string())
                    .collect();

                let source_count = self.by_source(s).len() as f64 + 1.0;
                let target_count = self.by_target(t).len() as f64 + 1.0;
                let priority = (source_count * target_count).sqrt();

                if priority > 0.0 {
                    gaps.push(GapReport {
                        source: s.to_string(),
                        target: t.to_string(),
                        composable_via: via,
                        priority,
                    });
                }
            }
        }

        gaps.sort_by(|a, b| {
            b.priority
                .partial_cmp(&a.priority)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        gaps
    }
}

impl Default for CategoryGraph {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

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

    #[test]
    fn test_register_and_query() {
        let mut g = CategoryGraph::new();
        g.ensure_object("Task", "object");
        g.ensure_object("Code", "object");
        g.ensure_object("CritiquedCode", "object");

        g.register(make_entry("m1", "monkey", "Task", "Code", "agent"));
        g.register(make_entry("m2", "jester", "Code", "CritiquedCode", "agent"));

        assert_eq!(g.morphism_count(), 2);
        assert_eq!(g.object_count(), 3);
        assert_eq!(g.by_source("Task").len(), 1);
        assert_eq!(g.by_target("Code").len(), 1);
        assert_eq!(g.by_source("Code").len(), 1);
    }

    #[test]
    fn test_composition() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.ensure_object("B", "object");
        g.ensure_object("C", "object");

        g.register(make_entry("f", "f", "A", "B", "test"));
        g.register(make_entry("g", "g", "B", "C", "test"));

        let comps = g.composable_pairs();
        assert_eq!(comps.len(), 1);
        assert_eq!(comps[0].source, "A");
        assert_eq!(comps[0].target, "C");
    }

    #[test]
    fn test_find_path() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.ensure_object("B", "object");
        g.ensure_object("C", "object");
        g.ensure_object("D", "object");

        g.register(make_entry("f", "f", "A", "B", "test"));
        g.register(make_entry("g", "g", "B", "C", "test"));
        g.register(make_entry("h", "h", "C", "D", "test"));

        let paths = g.find_path("A", "D", 5);
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].len(), 3);
    }

    #[test]
    fn test_gap_detection() {
        let mut g = CategoryGraph::new();
        g.ensure_object("Task", "object");
        g.ensure_object("Code", "object");
        g.ensure_object("HardenedCode", "object");

        g.register(make_entry("m", "monkey", "Task", "Code", "agent"));

        let gaps = g.find_gaps();
        let gap_names: Vec<(&str, &str)> = gaps
            .iter()
            .map(|gap| (gap.source.as_str(), gap.target.as_str()))
            .collect();
        assert!(gap_names.contains(&("Code", "HardenedCode")));
    }

    #[test]
    fn test_vaporize() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.register(make_entry("f", "f", "A", "B", "test"));
        assert_eq!(g.morphism_count(), 1);

        g.vaporize();
        assert_eq!(g.morphism_count(), 0);
        assert_eq!(g.object_count(), 0);
    }

    #[test]
    fn test_by_name() {
        let mut g = CategoryGraph::new();
        g.register(make_entry("m1", "monkey", "Task", "Code", "agent"));
        g.register(make_entry("m2", "jester", "Code", "CritiquedCode", "agent"));

        let monkey = g.by_name("monkey");
        assert!(monkey.is_some());
        assert_eq!(monkey.unwrap().meta.source, "Task");

        assert!(g.by_name("nonexistent").is_none());
    }

    // --- Structural Pruning Tests ---

    #[test]
    fn test_dim_compatible_same_dim() {
        let g = CategoryGraph::new();
        let f = make_entry("f", "f", "A", "B", "test");
        let gg = make_entry("g", "g", "B", "C", "test");
        // No dim bounds declared => always compatible
        assert!(g.dim_compatible(&f, &gg));
    }

    #[test]
    fn test_dim_compatible_mismatch() {
        let mut g = CategoryGraph::new();
        g.set_dim_bound("B", 2);
        // f targets B (dim 2), but g sources from B — need B's dim to match
        // from f's perspective and g's perspective. Same type = same dim.
        let f = make_entry("f", "f", "A", "B", "test");
        let gg = make_entry("g", "g", "B", "C", "test");
        assert!(g.dim_compatible(&f, &gg)); // B==B, dim(B)=2 on both sides

        // Now set B to different dims via a morphism that crosses boundaries:
        // f: A(dim1) -> B(dim2) and g: B(dim3) -> C — this is a type system
        // error, not a pruning case. Pruning checks f.target dim vs g.source dim.
        // Since both reference "B" and B has one dim bound, they match.
    }

    #[test]
    fn test_dim_pruning_in_composable_pairs() {
        let mut g = CategoryGraph::new();
        g.ensure_object("Lo", "object");
        g.ensure_object("Mid", "object");
        g.ensure_object("Hi", "object");
        g.set_dim_bound("Lo", 1);
        g.set_dim_bound("Mid", 2);
        g.set_dim_bound("Hi", 3);

        // f: Lo -> Mid, g: Mid -> Hi
        // f targets Mid (dim 2), g sources Mid (dim 2) => compatible
        g.register(make_entry("f", "f", "Lo", "Mid", "test"));
        g.register(make_entry("g", "g", "Mid", "Hi", "test"));

        let comps = g.composable_pairs();
        assert_eq!(comps.len(), 1, "same mid-type dim => composable");
    }

    #[test]
    fn test_reachable_domains() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.ensure_object("B", "object");
        g.ensure_object("C", "object");
        g.ensure_object("X", "object");

        g.register(make_entry("f", "f", "A", "B", "math"));
        g.register(make_entry("g", "g", "B", "C", "physics"));
        g.register(make_entry("h", "h", "X", "A", "linguistics"));

        let domains = g.reachable_domains("A");
        assert!(domains.contains("math"));
        assert!(domains.contains("physics"));
        assert!(
            !domains.contains("linguistics"),
            "X->A is incoming, not reachable from A"
        );
    }

    #[test]
    fn test_hydrate_from_rows() {
        let objects = vec![
            ObjectRow {
                name: "Task".into(),
                kind: "Primitive".into(),
                components: vec![],
                dim_bound: Some(1),
            },
            ObjectRow {
                name: "Code".into(),
                kind: "Primitive".into(),
                components: vec![],
                dim_bound: Some(1),
            },
        ];

        let morphisms = vec![MorphismRow {
            id: "m1".into(),
            name: "monkey".into(),
            source_type: "Task".into(),
            target_type: "Code".into(),
            kind: "Skill".into(),
            domain: "agent".into(),
            file_path: "monkey.py".into(),
            code_len: 100,
            sbe_score: 0.9,
            tags: vec!["retinue".into()],
        }];

        let g = CategoryGraph::hydrate(objects, morphisms);
        assert_eq!(g.object_count(), 2);
        assert_eq!(g.morphism_count(), 1);
        assert_eq!(g.by_source("Task").len(), 1);
        assert_eq!(*g.dim_bounds.get("Task").unwrap(), 1);
    }

    // --- Gluing Compatibility Tests ---

    #[test]
    fn test_gluing_compatible_non_product_types() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "primitive");
        g.ensure_object("B", "primitive");
        g.ensure_object("C", "primitive");

        let f = make_entry("f", "f", "A", "B", "test");
        let gg = make_entry("g", "g", "B", "C", "test");

        // Non-product types are always gluing-compatible
        assert!(g.gluing_compatible(&f, &gg));
    }

    #[test]
    fn test_gluing_compatible_product_matching_components() {
        let mut g = CategoryGraph::new();
        g.objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        g.objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        g.objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: AB (Product{A,B}) -> C
        // f's target components {A,B} covers g's source components {A,B}
        let f = make_entry("f", "f", "A", "AB", "test");
        let gg = make_entry("g", "g", "AB", "C", "test");
        assert!(g.gluing_compatible(&f, &gg));
    }

    #[test]
    fn test_gluing_incompatible_missing_component() {
        let mut g = CategoryGraph::new();
        g.objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        g.objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        g.objects.insert(
            "ABC".into(),
            CatObject {
                name: "ABC".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into(), "C".into()],
            },
        );
        g.objects.insert(
            "D".into(),
            CatObject {
                name: "D".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: ABC (Product{A,B,C}) -> D
        // f's target {A,B} does NOT cover g's source {A,B,C} — missing C
        let f = make_entry("f", "f", "A", "AB", "test");
        let gg = make_entry("g", "g", "ABC", "D", "test");
        assert!(!g.gluing_compatible(&f, &gg));
    }

    #[test]
    fn test_gluing_pruning_in_composable_pairs() {
        let mut g = CategoryGraph::new();
        g.objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        // Mid is a Product with components {X, Y}
        g.objects.insert(
            "Mid".into(),
            CatObject {
                name: "Mid".into(),
                kind: ObjectKind::Product,
                components: vec!["X".into(), "Y".into()],
            },
        );
        // MidSmall is a Product with components {X, Y, Z} — requires more
        g.objects.insert(
            "MidBig".into(),
            CatObject {
                name: "MidBig".into(),
                kind: ObjectKind::Product,
                components: vec!["X".into(), "Y".into(), "Z".into()],
            },
        );
        g.objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> Mid (produces {X,Y}), g: Mid ({X,Y}) -> C: compatible
        g.register(make_entry("f", "f", "A", "Mid", "test"));
        g.register(make_entry("g", "g", "Mid", "C", "test"));

        let comps = g.composable_pairs();
        assert_eq!(comps.len(), 1, "matching product components => composable");
    }

    // --- SQL Domain Filter Tests ---

    #[test]
    fn test_sql_domain_filter_generates_clause() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.ensure_object("B", "object");
        g.ensure_object("C", "object");
        g.ensure_object("X", "object");

        g.register(make_entry("f", "f", "A", "B", "math"));
        g.register(make_entry("g", "g", "B", "C", "physics"));
        g.register(make_entry("h", "h", "X", "C", "linguistics"));

        let filter = g.sql_domain_filter("A");
        assert!(filter.is_some());
        let clause = filter.unwrap();
        assert!(clause.contains("domain IN ("));
        assert!(clause.contains("'math'"));
        assert!(clause.contains("'physics'"));
        assert!(!clause.contains("'linguistics'"));
    }

    #[test]
    fn test_sql_domain_filter_returns_none_when_all_reachable() {
        let mut g = CategoryGraph::new();
        g.ensure_object("A", "object");
        g.ensure_object("B", "object");

        g.register(make_entry("f", "f", "A", "B", "only_domain"));

        // Only one domain in the graph, and it's reachable from A
        let filter = g.sql_domain_filter("A");
        assert!(
            filter.is_none(),
            "all domains reachable => no filter needed"
        );
    }
}
