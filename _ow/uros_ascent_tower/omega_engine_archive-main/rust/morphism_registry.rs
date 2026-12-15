// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__morphism_registry.rs bytes=38326 sha256=dfe04a96b8c19d3cdc37638ce3884651e88345151b4e3047dc86ef733063cc86
//! --- yaml
//! title: morphism_registry
//! file_name: morphism_registry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism_registry.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/morphism_registry.rs
//! content_hash: fb3f2d4bb30f71456734841d26ac05d795bf4375c07bea15938627327416bb2e
//! version: 2
//! ---
//!
//! # Morphism Registry with Composition Graph
//!
//! This module provides a `TypeId`-indexed registry for morphisms, enabling:
//!
//! 1. **Dynamic registration** with type erasure (store any `Morphism<A, B>`)
//! 2. **Type-indexed lookup** (find morphisms by source/target TypeId)
//! 3. **Composition graph** (BFS path finding from source type to target type)
//! 4. **Automatic morphism synthesis** via path composition
//!
//! ## Categorical Semantics
//!
//! The registry is the internal category of the system viewed as a database:
//! - **Objects** = Rust types (identified by `TypeId`)
//! - **Morphisms** = registered arrows (type-erased but tagged)
//! - **Composition** = path finding in the graph
//!
//! The BFS path finder computes the transitive closure of the morphism graph,
//! answering the question: "Given type A and type B, how can I get from A to B?"
//!
//! ## Type Erasure Strategy
//!
//! We use `Arc<dyn Any + Send + Sync>` for type-erased storage. The caller
//! must know the types when retrieving and composing morphisms. This is
//! a deliberate design choice:
//!
//! - **Registration**: Type-safe (generics ensure `TypeId` correctness)
//! - **Storage**: Type-erased (enables heterogeneous collection)
//! - **Retrieval**: Requires caller to know types (downcast)
//! - **Composition**: Via paths (caller composes with known types)
//!
//! ## Auto-Poietic Hook
//!
//! This registry is the foundation for self-modification: the system can
//! introspect its own morphism graph and discover composition paths that
//! it didn't explicitly construct. Given new types, it can ask "what
//! existing morphisms can I compose to reach this type?"

use std::any::{Any, TypeId};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::Arc;

use crate::ascent::lambdas::l161::structcat::Morphism;

// ---------------------------------------------------------------------------
// 1. RegisteredMorphism -- type-erased morphism with metadata
// ---------------------------------------------------------------------------

/// A registered morphism with type erasure.
///
/// The morphism is stored as `Arc<dyn Any + Send + Sync>` so it can be
/// placed in a heterogeneous collection. The `source_type` and `target_type`
/// are captured at registration time via `TypeId::of::<A>()` / `TypeId::of::<B>()`.
pub struct RegisteredMorphism {
    /// Unique identifier within this registry.
    pub id: usize,
    /// Human-readable name for debugging.
    pub name: String,
    /// The source type (domain) as a `TypeId`.
    pub source_type: TypeId,
    /// The target type (codomain) as a `TypeId`.
    pub target_type: TypeId,
    /// Human-readable source type name (from `std::any::type_name`).
    pub source_name: &'static str,
    /// Human-readable target type name (from `std::any::type_name`).
    pub target_name: &'static str,
    /// The actual morphism (type-erased).
    inner: Arc<dyn Any + Send + Sync>,
}

impl RegisteredMorphism {
    /// Attempt to downcast the inner morphism to a concrete type.
    ///
    /// Returns `None` if the types don't match. The caller must know
    /// the concrete morphism type `M` that implements `Morphism<A, B>`.
    ///
    /// # Example
    ///
    /// ```ignore
    /// let reg = registry.find_direct::<String, i32>()?;
    /// let morphism: &FnMorphism<String, i32> = reg.downcast::<FnMorphism<String, i32>>()?;
    /// ```
    pub fn downcast<M: 'static>(&self) -> Option<&M> {
        self.inner.downcast_ref::<M>()
    }

    /// Attempt to clone the inner morphism to a concrete `Arc<dyn Morphism<A, B>>`.
    ///
    /// This is the primary way to extract a usable morphism from the registry
    /// when you know the source/target types but not the concrete implementor.
    ///
    /// Returns `None` if the stored type doesn't match.
    pub fn downcast_arc<A: 'static, B: 'static>(&self) -> Option<Arc<dyn Morphism<A, B>>>
where
        // The stored type must be Arc<dyn Morphism<A, B>> itself
    {
        // We store Arc<dyn Morphism<A, B>> as Arc<dyn Any + Send + Sync>
        // To downcast, we need the inner to actually be Arc<dyn Morphism<A, B>>
        // But Arc<dyn Any> can't directly hold a trait object...
        //
        // Alternative strategy: we store a wrapper struct that implements Any.
        // See MorphismWrapper below.
        self.inner
            .downcast_ref::<MorphismWrapper<A, B>>()
            .map(|w| w.0.clone())
    }
}

impl fmt::Debug for RegisteredMorphism {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegisteredMorphism")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("source_name", &self.source_name)
            .field("target_name", &self.target_name)
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 1b. MorphismWrapper -- enables Arc<dyn Morphism> to be stored as Any
// ---------------------------------------------------------------------------

/// Wrapper to store `Arc<dyn Morphism<A, B>>` as `Arc<dyn Any + Send + Sync>`.
///
/// This is necessary because `Arc<dyn Morphism<A, B>>` cannot directly
/// implement `Any` (trait objects don't have a stable `TypeId`). By wrapping
/// in a struct parameterized by `A` and `B`, we get a unique `TypeId` per
/// source/target pair.
struct MorphismWrapper<A: 'static, B: 'static>(Arc<dyn Morphism<A, B>>);

// SAFETY: MorphismWrapper holds Arc<dyn Morphism<A, B>> which requires Send + Sync
// via the Morphism trait bound (Morphism: Send + Sync).
#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Send for MorphismWrapper<A, B> {}
#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Sync for MorphismWrapper<A, B> {}

// ---------------------------------------------------------------------------
// 2. CompositionPath -- a path through the morphism graph
// ---------------------------------------------------------------------------

/// A path through the composition graph.
///
/// Represents a sequence of morphisms that can be composed to form
/// a single morphism from `source_type` to `target_type`.
///
/// For path `[f, g, h]`:
/// - `f: A -> B`
/// - `g: B -> C`
/// - `h: C -> D`
/// - Composition: `h . g . f : A -> D`
#[derive(Clone, Debug)]
pub struct CompositionPath {
    /// Indices of morphisms in the registry (in composition order: first applied first).
    pub morphism_ids: Vec<usize>,
    /// Source type of the composed morphism.
    pub source_type: TypeId,
    /// Target type of the composed morphism.
    pub target_type: TypeId,
}

impl CompositionPath {
    /// Create a new composition path.
    pub fn new(morphism_ids: Vec<usize>, source_type: TypeId, target_type: TypeId) -> Self {
        Self {
            morphism_ids,
            source_type,
            target_type,
        }
    }

    /// Length of the path (number of morphisms).
    pub fn len(&self) -> usize {
        self.morphism_ids.len()
    }

    /// Is this a trivial (identity) path?
    pub fn is_empty(&self) -> bool {
        self.morphism_ids.is_empty()
    }

    /// Is this a direct morphism (single arrow)?
    pub fn is_direct(&self) -> bool {
        self.morphism_ids.len() == 1
    }
}

// ---------------------------------------------------------------------------
// 3. MorphismRegistry -- the typed morphism catalog
// ---------------------------------------------------------------------------

/// Registry for morphisms with categorical structure.
///
/// Provides:
/// - Type-safe registration via generics
/// - TypeId-indexed lookup (by source, target, or both)
/// - BFS path finding through the composition graph
/// - Composition synthesis via paths
///
/// ## Example
///
/// ```ignore
/// let mut registry = MorphismRegistry::new();
///
/// // Register morphisms
/// let f: Arc<dyn Morphism<String, i32>> = arr("parse", "parse", "String", "Int", |s| s.parse().map_err(Into::into));
/// let g: Arc<dyn Morphism<i32, f64>> = arr("to_f64", "to_f64", "Int", "Float", |i| Ok(i as f64));
///
/// registry.register("parse", f);
/// registry.register("to_f64", g);
///
/// // Find path from String to f64
/// let path = registry.find_shortest_path(TypeId::of::<String>(), TypeId::of::<f64>());
/// assert!(path.is_some());
/// assert_eq!(path.unwrap().len(), 2);
/// ```
pub struct MorphismRegistry {
    /// All registered morphisms.
    morphisms: Vec<RegisteredMorphism>,
    /// Index: source TypeId -> list of morphism indices.
    source_index: HashMap<TypeId, Vec<usize>>,
    /// Index: target TypeId -> list of morphism indices.
    target_index: HashMap<TypeId, Vec<usize>>,
    /// Next ID to assign.
    next_id: usize,
}

impl MorphismRegistry {
    /// Create a new empty registry.
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
            source_index: HashMap::new(),
            target_index: HashMap::new(),
            next_id: 0,
        }
    }

    /// Number of registered morphisms.
    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    /// Is the registry empty?
    pub fn is_empty(&self) -> bool {
        self.morphisms.is_empty()
    }

    // -----------------------------------------------------------------------
    // 3a. Registration
    // -----------------------------------------------------------------------

    /// Register a morphism with the registry.
    ///
    /// The morphism is type-erased but the source/target types are captured
    /// as `TypeId` values for indexing. Returns the assigned ID.
    ///
    /// # Type Parameters
    ///
    /// - `A`: Source type (domain)
    /// - `B`: Target type (codomain)
    /// - `M`: Concrete morphism type implementing `Morphism<A, B>`
    pub fn register<A, B, M>(&mut self, name: impl Into<String>, morphism: M) -> usize
    where
        A: 'static,
        B: 'static,
        M: Morphism<A, B> + 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        // Wrap the morphism for type-erased storage
        let wrapper = MorphismWrapper::<A, B>(Arc::new(morphism));
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        // Update indices
        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    /// Register a morphism that is already wrapped in `Arc<dyn Morphism<A, B>>`.
    pub fn register_arc<A, B>(
        &mut self,
        name: impl Into<String>,
        morphism: Arc<dyn Morphism<A, B>>,
    ) -> usize
    where
        A: 'static,
        B: 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(morphism);
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    // -----------------------------------------------------------------------
    // 3b. Lookup by TypeId
    // -----------------------------------------------------------------------

    /// Get a morphism by ID.
    pub fn get(&self, id: usize) -> Option<&RegisteredMorphism> {
        self.morphisms.get(id)
    }

    /// Find all morphisms with given source type.
    pub fn find_by_source<A: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_source_id(TypeId::of::<A>())
    }

    /// Find all morphisms with given source TypeId.
    pub fn find_by_source_id(&self, source: TypeId) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Find all morphisms with given target type.
    pub fn find_by_target<B: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_target_id(TypeId::of::<B>())
    }

    /// Find all morphisms with given target TypeId.
    pub fn find_by_target_id(&self, target: TypeId) -> Vec<&RegisteredMorphism> {
        self.target_index
            .get(&target)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Find direct morphism from A to B.
    pub fn find_direct<A: 'static, B: 'static>(&self) -> Option<&RegisteredMorphism> {
        self.find_direct_by_id(TypeId::of::<A>(), TypeId::of::<B>())
    }

    /// Find direct morphism from source to target TypeId.
    pub fn find_direct_by_id(&self, source: TypeId, target: TypeId) -> Option<&RegisteredMorphism> {
        self.source_index.get(&source).and_then(|ids| {
            ids.iter()
                .filter_map(|&id| self.morphisms.get(id))
                .find(|m| m.target_type == target)
        })
    }

    /// Find all direct morphisms from source to target.
    pub fn find_all_direct_by_id(
        &self,
        source: TypeId,
        target: TypeId,
    ) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .filter(|m| m.target_type == target)
                    .collect()
            })
            .unwrap_or_default()
    }

    // -----------------------------------------------------------------------
    // 3c. Composition Graph: BFS Path Finding
    // -----------------------------------------------------------------------

    /// Find all composition paths from source to target (BFS).
    ///
    /// Returns all paths up to `max_depth` morphisms. Paths are returned
    /// in order of increasing length (shortest first).
    ///
    /// # Arguments
    ///
    /// - `source`: Source TypeId
    /// - `target`: Target TypeId
    /// - `max_depth`: Maximum path length to search
    ///
    /// # Returns
    ///
    /// Vector of `CompositionPath` in order of increasing length.
    pub fn find_paths(
        &self,
        source: TypeId,
        target: TypeId,
        max_depth: usize,
    ) -> Vec<CompositionPath> {
        if max_depth == 0 {
            return Vec::new();
        }

        let mut results = Vec::new();
        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();

        // Start from source
        queue.push_back((source, Vec::new()));

        // Track visited states to avoid cycles (but allow revisiting with longer paths)
        // We use (current_type, path_length) as the key to allow different-length paths
        let mut visited_at_depth: HashMap<TypeId, usize> = HashMap::new();
        visited_at_depth.insert(source, 0);

        while let Some((current, path)) = queue.pop_front() {
            if path.len() > max_depth {
                continue;
            }

            // Found target?
            if current == target && !path.is_empty() {
                results.push(CompositionPath::new(path.clone(), source, target));
                // Don't stop -- we want all paths up to max_depth
                continue;
            }

            // Explore outgoing edges
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let new_path_len = path.len() + 1;

                        // Skip if we've visited this type at a shorter depth
                        // (unless it's the target, in which case we want to record the path)
                        if morph.target_type != target {
                            if let Some(&prev_depth) = visited_at_depth.get(&morph.target_type) {
                                if prev_depth <= new_path_len {
                                    continue;
                                }
                            }
                        }

                        if new_path_len <= max_depth {
                            let mut new_path = path.clone();
                            new_path.push(morph_id);

                            // Mark visited at this depth
                            visited_at_depth
                                .entry(morph.target_type)
                                .and_modify(|d| *d = (*d).min(new_path_len))
                                .or_insert(new_path_len);

                            queue.push_back((morph.target_type, new_path));
                        }
                    }
                }
            }
        }

        // Sort by path length
        results.sort_by_key(|p| p.len());
        results
    }

    /// Find the shortest composition path from source to target.
    ///
    /// Uses BFS to find the path with minimum number of morphisms.
    /// Returns `None` if no path exists.
    pub fn find_shortest_path(&self, source: TypeId, target: TypeId) -> Option<CompositionPath> {
        if source == target {
            // Identity path (empty)
            return Some(CompositionPath::new(Vec::new(), source, target));
        }

        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();
        let mut visited: HashSet<TypeId> = HashSet::new();

        queue.push_back((source, Vec::new()));
        visited.insert(source);

        while let Some((current, path)) = queue.pop_front() {
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let next_type = morph.target_type;

                        let mut new_path = path.clone();
                        new_path.push(morph_id);

                        // Found target!
                        if next_type == target {
                            return Some(CompositionPath::new(new_path, source, target));
                        }

                        // Continue BFS if not visited
                        if visited.insert(next_type) {
                            queue.push_back((next_type, new_path));
                        }
                    }
                }
            }
        }

        None
    }

    // -----------------------------------------------------------------------
    // 3d. Type Universe
    // -----------------------------------------------------------------------

    /// Get all types that appear as source or target.
    pub fn type_universe(&self) -> HashSet<TypeId> {
        let mut types = HashSet::new();
        for m in &self.morphisms {
            types.insert(m.source_type);
            types.insert(m.target_type);
        }
        types
    }

    /// Get type names for all types in the universe.
    pub fn type_names(&self) -> HashMap<TypeId, &'static str> {
        let mut names = HashMap::new();
        for m in &self.morphisms {
            names.insert(m.source_type, m.source_name);
            names.insert(m.target_type, m.target_name);
        }
        names
    }

    // -----------------------------------------------------------------------
    // 3e. Composition Synthesis
    // -----------------------------------------------------------------------

    /// Extract morphisms from a path and compose them.
    ///
    /// This is a helper that retrieves the `Arc<dyn Morphism<A, B>>` for each
    /// step in the path. The caller must compose them manually using the
    /// `compose` function from `morphism.rs`.
    ///
    /// # Type Safety Note
    ///
    /// Due to type erasure, composition requires the caller to know the
    /// intermediate types. This function returns the raw morphism wrappers;
    /// use `compose_path` for type-safe composition when types are known.
    pub fn get_path_morphisms(&self, path: &CompositionPath) -> Vec<&RegisteredMorphism> {
        path.morphism_ids
            .iter()
            .filter_map(|&id| self.get(id))
            .collect()
    }

    /// Compose a 2-step path into a single morphism.
    ///
    /// # Type Parameters
    ///
    /// - `A`: Source type of first morphism
    /// - `B`: Target type of first morphism / Source type of second morphism
    /// - `C`: Target type of second morphism
    ///
    /// # Returns
    ///
    /// `None` if:
    /// - Path doesn't have exactly 2 morphisms
    /// - Morphisms can't be downcast to the specified types
    pub fn compose_path_2<A, B, C>(&self, path: &CompositionPath) -> Option<Arc<dyn Morphism<A, C>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
    {
        if path.len() != 2 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(f, g))
    }

    /// Compose a 3-step path into a single morphism.
    pub fn compose_path_3<A, B, C, D>(
        &self,
        path: &CompositionPath,
    ) -> Option<Arc<dyn Morphism<A, D>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
        D: Send + Sync + 'static,
    {
        if path.len() != 3 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;
        let h = self.get(path.morphism_ids[2])?.downcast_arc::<C, D>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(
            crate::ascent::lambdas::l161::structcat::compose(f, g),
            h,
        ))
    }

    // -----------------------------------------------------------------------
    // 3f. Report / Debug
    // -----------------------------------------------------------------------

    /// Generate a human-readable report of the registry.
    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "# MorphismRegistry Report ({} morphisms)",
            self.len()
        ));
        lines.push(String::new());

        // Type universe
        let names = self.type_names();
        lines.push(format!("## Type Universe ({} types)", names.len()));
        for (tid, name) in &names {
            let outgoing = self.find_by_source_id(*tid).len();
            let incoming = self.find_by_target_id(*tid).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                name, outgoing, incoming
            ));
        }
        lines.push(String::new());

        // Morphisms
        lines.push("## Registered Morphisms".to_string());
        for m in &self.morphisms {
            lines.push(format!(
                "  - [{}] `{}`: {} -> {}",
                m.id, m.name, m.source_name, m.target_name
            ));
        }

        lines.join("\n")
    }
}

impl Default for MorphismRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for MorphismRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MorphismRegistry")
            .field("morphisms", &self.morphisms.len())
            .field("types", &self.type_universe().len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{arr, FnMorphism, MorphismKind, MorphismMeta};

    #[test]
    fn test_registry_empty() {
        let reg = MorphismRegistry::new();
        assert!(reg.is_empty());
        assert_eq!(reg.len(), 0);
    }

    #[test]
    fn test_register_and_lookup() {
        let mut reg = MorphismRegistry::new();

        // Register a simple morphism: i32 -> String
        let id = reg.register(
            "to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_string",
                    "to_string",
                    "i32",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x.to_string()),
            ),
        );

        assert_eq!(id, 0);
        assert_eq!(reg.len(), 1);

        // Find by source
        let by_source = reg.find_by_source::<i32>();
        assert_eq!(by_source.len(), 1);
        assert_eq!(by_source[0].name, "to_string");

        // Find by target
        let by_target = reg.find_by_target::<String>();
        assert_eq!(by_target.len(), 1);

        // Find direct
        let direct = reg.find_direct::<i32, String>();
        assert!(direct.is_some());
        assert_eq!(direct.unwrap().name, "to_string");
    }

    #[test]
    fn test_multiple_morphisms_same_types() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "double",
            FnMorphism::new(
                MorphismMeta::new(
                    "double",
                    "double",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 2),
            ),
        );

        reg.register(
            "triple",
            FnMorphism::new(
                MorphismMeta::new(
                    "triple",
                    "triple",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 3),
            ),
        );

        let all = reg.find_all_direct_by_id(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert_eq!(all.len(), 2);
    }

    #[test]
    fn test_shortest_path_direct() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "String", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 1);
        assert!(p.is_direct());
    }

    #[test]
    fn test_shortest_path_composed() {
        let mut reg = MorphismRegistry::new();

        // i32 -> u64 -> String
        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);
        assert!(!p.is_direct());
    }

    #[test]
    fn test_no_path() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        // No path from i32 to bool
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<bool>());
        assert!(path.is_none());
    }

    #[test]
    fn test_find_all_paths() {
        let mut reg = MorphismRegistry::new();

        // Two paths from i32 to String:
        // Path 1: i32 -> u64 -> String
        // Path 2: i32 -> f64 -> String
        reg.register(
            "to_u64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_u64",
                    "to_u64",
                    "i32",
                    "u64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "u64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "u64_to_string",
                    "u64_to_string",
                    "u64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: u64| Ok(x.to_string()),
            ),
        );

        reg.register(
            "to_f64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_f64",
                    "to_f64",
                    "i32",
                    "f64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as f64),
            ),
        );

        reg.register(
            "f64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "f64_to_string",
                    "f64_to_string",
                    "f64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: f64| Ok(x.to_string()),
            ),
        );

        let paths = reg.find_paths(TypeId::of::<i32>(), TypeId::of::<String>(), 5);
        assert_eq!(paths.len(), 2);
        assert!(paths.iter().all(|p| p.len() == 2));
    }

    #[test]
    fn test_identity_path() {
        let reg = MorphismRegistry::new();
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert!(path.is_some());
        assert!(path.unwrap().is_empty());
    }

    #[test]
    fn test_compose_path_2() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "double",
            arr::<i32, i32, _>("double", "double", "i32", "i32", |x| Ok(x * 2)),
        );

        reg.register_arc(
            "to_string",
            arr::<i32, String, _>("to_string", "to_string", "i32", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();

        // This should work: i32 -> i32 -> String
        // But actually our path is just i32 -> String (direct)
        // Let me add a 2-step path
        assert_eq!(p.len(), 1); // Direct path exists
    }

    #[test]
    fn test_compose_path_2_actual() {
        let mut reg = MorphismRegistry::new();

        // No direct i32 -> String, only via u64
        reg.register_arc(
            "to_u64",
            arr::<i32, u64, _>("to_u64", "to_u64", "i32", "u64", |x| Ok(x as u64)),
        );

        reg.register_arc(
            "u64_to_string",
            arr::<u64, String, _>("u64_to_string", "u64_to_string", "u64", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);

        // Compose the path
        let composed = reg.compose_path_2::<i32, u64, String>(&p);
        assert!(composed.is_some());

        // Apply the composed morphism
        let result = composed.unwrap().apply(42);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), "42");
    }

    #[test]
    fn test_type_universe() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let universe = reg.type_universe();
        assert_eq!(universe.len(), 3); // i32, u64, String
        assert!(universe.contains(&TypeId::of::<i32>()));
        assert!(universe.contains(&TypeId::of::<u64>()));
        assert!(universe.contains(&TypeId::of::<String>()));
    }

    #[test]
    fn test_report() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        let report = reg.report();
        assert!(report.contains("MorphismRegistry Report"));
        assert!(report.contains("1 morphisms"));
        assert!(report.contains("Type Universe"));
    }

    #[test]
    fn test_diamond_pipeline() {
        // Classic Diamond Press pipeline:
        // Task -> RawCode (Begemot)
        // RawCode -> CritiquedCode (Koroviev)
        // CritiquedCode -> HardenedCode (Woland)
        let mut reg = MorphismRegistry::new();

        // Use newtype wrappers for type safety
        #[derive(Debug, Clone)]
        struct Task(String);
        #[derive(Debug, Clone)]
        struct RawCode(String);
        #[derive(Debug, Clone)]
        struct CritiquedCode(String);
        #[derive(Debug, Clone)]
        struct HardenedCode(String);

        reg.register(
            "monkey",
            FnMorphism::new(
                MorphismMeta::new(
                    "monkey",
                    "Monkey",
                    "Task",
                    "RawCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |t: Task| Ok(RawCode(format!("// Generated: {}\nfn main() {{}}", t.0))),
            ),
        );

        reg.register(
            "jester",
            FnMorphism::new(
                MorphismMeta::new(
                    "jester",
                    "Jester",
                    "RawCode",
                    "CritiquedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: RawCode| Ok(CritiquedCode(format!("// Reviewed\n{}", c.0))),
            ),
        );

        reg.register(
            "sentinel",
            FnMorphism::new(
                MorphismMeta::new(
                    "sentinel",
                    "Sentinel",
                    "CritiquedCode",
                    "HardenedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: CritiquedCode| Ok(HardenedCode(format!("// Hardened\n{}", c.0))),
            ),
        );

        // Find path from Task to HardenedCode
        let path = reg.find_shortest_path(TypeId::of::<Task>(), TypeId::of::<HardenedCode>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 3);

        // Compose the full pipeline
        let composed = reg.compose_path_3::<Task, RawCode, CritiquedCode, HardenedCode>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(Task("solve hydrogen".into()));
        assert!(result.is_ok());
        let hardened = result.unwrap();
        assert!(hardened.0.contains("// Hardened"));
        assert!(hardened.0.contains("// Reviewed"));
        assert!(hardened.0.contains("// Generated"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__morphism_registry.rs
// --- begin source: omega_engine_v0/morphism_registry.rs bytes=36941 sha256=f914c79aab2e0a56655286601773251c1526b4f927ecb1867be2d1d8fd554d4b
//! --- yaml
//! title: morphism_registry
//! file_name: morphism_registry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism_registry.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---
//!
//! # Morphism Registry with Composition Graph
//!
//! This module provides a `TypeId`-indexed registry for morphisms, enabling:
//!
//! 1. **Dynamic registration** with type erasure (store any `Morphism<A, B>`)
//! 2. **Type-indexed lookup** (find morphisms by source/target TypeId)
//! 3. **Composition graph** (BFS path finding from source type to target type)
//! 4. **Automatic morphism synthesis** via path composition
//!
//! ## Categorical Semantics
//!
//! The registry is the internal category of the system viewed as a database:
//! - **Objects** = Rust types (identified by `TypeId`)
//! - **Morphisms** = registered arrows (type-erased but tagged)
//! - **Composition** = path finding in the graph
//!
//! The BFS path finder computes the transitive closure of the morphism graph,
//! answering the question: "Given type A and type B, how can I get from A to B?"
//!
//! ## Type Erasure Strategy
//!
//! We use `Arc<dyn Any + Send + Sync>` for type-erased storage. The caller
//! must know the types when retrieving and composing morphisms. This is
//! a deliberate design choice:
//!
//! - **Registration**: Type-safe (generics ensure `TypeId` correctness)
//! - **Storage**: Type-erased (enables heterogeneous collection)
//! - **Retrieval**: Requires caller to know types (downcast)
//! - **Composition**: Via paths (caller composes with known types)
//!
//! ## Auto-Poietic Hook
//!
//! This registry is the foundation for self-modification: the system can
//! introspect its own morphism graph and discover composition paths that
//! it didn't explicitly construct. Given new types, it can ask "what
//! existing morphisms can I compose to reach this type?"

use std::any::{Any, TypeId};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::Arc;

use super::morphism::Morphism;

// ---------------------------------------------------------------------------
// 1. RegisteredMorphism -- type-erased morphism with metadata
// ---------------------------------------------------------------------------

/// A registered morphism with type erasure.
///
/// The morphism is stored as `Arc<dyn Any + Send + Sync>` so it can be
/// placed in a heterogeneous collection. The `source_type` and `target_type`
/// are captured at registration time via `TypeId::of::<A>()` / `TypeId::of::<B>()`.
pub struct RegisteredMorphism {
    /// Unique identifier within this registry.
    pub id: usize,
    /// Human-readable name for debugging.
    pub name: String,
    /// The source type (domain) as a `TypeId`.
    pub source_type: TypeId,
    /// The target type (codomain) as a `TypeId`.
    pub target_type: TypeId,
    /// Human-readable source type name (from `std::any::type_name`).
    pub source_name: &'static str,
    /// Human-readable target type name (from `std::any::type_name`).
    pub target_name: &'static str,
    /// The actual morphism (type-erased).
    inner: Arc<dyn Any + Send + Sync>,
}

impl RegisteredMorphism {
    /// Attempt to downcast the inner morphism to a concrete type.
    ///
    /// Returns `None` if the types don't match. The caller must know
    /// the concrete morphism type `M` that implements `Morphism<A, B>`.
    ///
    /// # Example
    ///
    /// ```ignore
    /// let reg = registry.find_direct::<String, i32>()?;
    /// let morphism: &FnMorphism<String, i32> = reg.downcast::<FnMorphism<String, i32>>()?;
    /// ```
    pub fn downcast<M: 'static>(&self) -> Option<&M> {
        self.inner.downcast_ref::<M>()
    }

    /// Attempt to clone the inner morphism to a concrete `Arc<dyn Morphism<A, B>>`.
    ///
    /// This is the primary way to extract a usable morphism from the registry
    /// when you know the source/target types but not the concrete implementor.
    ///
    /// Returns `None` if the stored type doesn't match.
    pub fn downcast_arc<A: 'static, B: 'static>(&self) -> Option<Arc<dyn Morphism<A, B>>>
where
        // The stored type must be Arc<dyn Morphism<A, B>> itself
    {
        // We store Arc<dyn Morphism<A, B>> as Arc<dyn Any + Send + Sync>
        // To downcast, we need the inner to actually be Arc<dyn Morphism<A, B>>
        // But Arc<dyn Any> can't directly hold a trait object...
        //
        // Alternative strategy: we store a wrapper struct that implements Any.
        // See MorphismWrapper below.
        self.inner
            .downcast_ref::<MorphismWrapper<A, B>>()
            .map(|w| w.0.clone())
    }
}

impl fmt::Debug for RegisteredMorphism {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegisteredMorphism")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("source_name", &self.source_name)
            .field("target_name", &self.target_name)
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 1b. MorphismWrapper -- enables Arc<dyn Morphism> to be stored as Any
// ---------------------------------------------------------------------------

/// Wrapper to store `Arc<dyn Morphism<A, B>>` as `Arc<dyn Any + Send + Sync>`.
///
/// This is necessary because `Arc<dyn Morphism<A, B>>` cannot directly
/// implement `Any` (trait objects don't have a stable `TypeId`). By wrapping
/// in a struct parameterized by `A` and `B`, we get a unique `TypeId` per
/// source/target pair.
struct MorphismWrapper<A: 'static, B: 'static>(Arc<dyn Morphism<A, B>>);

// SAFETY: MorphismWrapper holds Arc<dyn Morphism<A, B>> which requires Send + Sync
// via the Morphism trait bound (Morphism: Send + Sync).
unsafe impl<A: 'static, B: 'static> Send for MorphismWrapper<A, B> {}
unsafe impl<A: 'static, B: 'static> Sync for MorphismWrapper<A, B> {}

// ---------------------------------------------------------------------------
// 2. CompositionPath -- a path through the morphism graph
// ---------------------------------------------------------------------------

/// A path through the composition graph.
///
/// Represents a sequence of morphisms that can be composed to form
/// a single morphism from `source_type` to `target_type`.
///
/// For path `[f, g, h]`:
/// - `f: A -> B`
/// - `g: B -> C`
/// - `h: C -> D`
/// - Composition: `h . g . f : A -> D`
#[derive(Clone, Debug)]
pub struct CompositionPath {
    /// Indices of morphisms in the registry (in composition order: first applied first).
    pub morphism_ids: Vec<usize>,
    /// Source type of the composed morphism.
    pub source_type: TypeId,
    /// Target type of the composed morphism.
    pub target_type: TypeId,
}

impl CompositionPath {
    /// Create a new composition path.
    pub fn new(morphism_ids: Vec<usize>, source_type: TypeId, target_type: TypeId) -> Self {
        Self {
            morphism_ids,
            source_type,
            target_type,
        }
    }

    /// Length of the path (number of morphisms).
    pub fn len(&self) -> usize {
        self.morphism_ids.len()
    }

    /// Is this a trivial (identity) path?
    pub fn is_empty(&self) -> bool {
        self.morphism_ids.is_empty()
    }

    /// Is this a direct morphism (single arrow)?
    pub fn is_direct(&self) -> bool {
        self.morphism_ids.len() == 1
    }
}

// ---------------------------------------------------------------------------
// 3. MorphismRegistry -- the typed morphism catalog
// ---------------------------------------------------------------------------

/// Registry for morphisms with categorical structure.
///
/// Provides:
/// - Type-safe registration via generics
/// - TypeId-indexed lookup (by source, target, or both)
/// - BFS path finding through the composition graph
/// - Composition synthesis via paths
///
/// ## Example
///
/// ```ignore
/// let mut registry = MorphismRegistry::new();
///
/// // Register morphisms
/// let f: Arc<dyn Morphism<String, i32>> = arr("parse", "parse", "String", "Int", |s| s.parse().map_err(Into::into));
/// let g: Arc<dyn Morphism<i32, f64>> = arr("to_f64", "to_f64", "Int", "Float", |i| Ok(i as f64));
///
/// registry.register("parse", f);
/// registry.register("to_f64", g);
///
/// // Find path from String to f64
/// let path = registry.find_shortest_path(TypeId::of::<String>(), TypeId::of::<f64>());
/// assert!(path.is_some());
/// assert_eq!(path.unwrap().len(), 2);
/// ```
pub struct MorphismRegistry {
    /// All registered morphisms.
    morphisms: Vec<RegisteredMorphism>,
    /// Index: source TypeId -> list of morphism indices.
    source_index: HashMap<TypeId, Vec<usize>>,
    /// Index: target TypeId -> list of morphism indices.
    target_index: HashMap<TypeId, Vec<usize>>,
    /// Next ID to assign.
    next_id: usize,
}

impl MorphismRegistry {
    /// Create a new empty registry.
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
            source_index: HashMap::new(),
            target_index: HashMap::new(),
            next_id: 0,
        }
    }

    /// Number of registered morphisms.
    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    /// Is the registry empty?
    pub fn is_empty(&self) -> bool {
        self.morphisms.is_empty()
    }

    // -----------------------------------------------------------------------
    // 3a. Registration
    // -----------------------------------------------------------------------

    /// Register a morphism with the registry.
    ///
    /// The morphism is type-erased but the source/target types are captured
    /// as `TypeId` values for indexing. Returns the assigned ID.
    ///
    /// # Type Parameters
    ///
    /// - `A`: Source type (domain)
    /// - `B`: Target type (codomain)
    /// - `M`: Concrete morphism type implementing `Morphism<A, B>`
    pub fn register<A, B, M>(&mut self, name: impl Into<String>, morphism: M) -> usize
    where
        A: 'static,
        B: 'static,
        M: Morphism<A, B> + 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        // Wrap the morphism for type-erased storage
        let wrapper = MorphismWrapper::<A, B>(Arc::new(morphism));
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        // Update indices
        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    /// Register a morphism that is already wrapped in `Arc<dyn Morphism<A, B>>`.
    pub fn register_arc<A, B>(
        &mut self,
        name: impl Into<String>,
        morphism: Arc<dyn Morphism<A, B>>,
    ) -> usize
    where
        A: 'static,
        B: 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(morphism);
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    // -----------------------------------------------------------------------
    // 3b. Lookup by TypeId
    // -----------------------------------------------------------------------

    /// Get a morphism by ID.
    pub fn get(&self, id: usize) -> Option<&RegisteredMorphism> {
        self.morphisms.get(id)
    }

    /// Find all morphisms with given source type.
    pub fn find_by_source<A: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_source_id(TypeId::of::<A>())
    }

    /// Find all morphisms with given source TypeId.
    pub fn find_by_source_id(&self, source: TypeId) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Find all morphisms with given target type.
    pub fn find_by_target<B: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_target_id(TypeId::of::<B>())
    }

    /// Find all morphisms with given target TypeId.
    pub fn find_by_target_id(&self, target: TypeId) -> Vec<&RegisteredMorphism> {
        self.target_index
            .get(&target)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Find direct morphism from A to B.
    pub fn find_direct<A: 'static, B: 'static>(&self) -> Option<&RegisteredMorphism> {
        self.find_direct_by_id(TypeId::of::<A>(), TypeId::of::<B>())
    }

    /// Find direct morphism from source to target TypeId.
    pub fn find_direct_by_id(&self, source: TypeId, target: TypeId) -> Option<&RegisteredMorphism> {
        self.source_index.get(&source).and_then(|ids| {
            ids.iter()
                .filter_map(|&id| self.morphisms.get(id))
                .find(|m| m.target_type == target)
        })
    }

    /// Find all direct morphisms from source to target.
    pub fn find_all_direct_by_id(
        &self,
        source: TypeId,
        target: TypeId,
    ) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .filter(|m| m.target_type == target)
                    .collect()
            })
            .unwrap_or_default()
    }

    // -----------------------------------------------------------------------
    // 3c. Composition Graph: BFS Path Finding
    // -----------------------------------------------------------------------

    /// Find all composition paths from source to target (BFS).
    ///
    /// Returns all paths up to `max_depth` morphisms. Paths are returned
    /// in order of increasing length (shortest first).
    ///
    /// # Arguments
    ///
    /// - `source`: Source TypeId
    /// - `target`: Target TypeId
    /// - `max_depth`: Maximum path length to search
    ///
    /// # Returns
    ///
    /// Vector of `CompositionPath` in order of increasing length.
    pub fn find_paths(
        &self,
        source: TypeId,
        target: TypeId,
        max_depth: usize,
    ) -> Vec<CompositionPath> {
        if max_depth == 0 {
            return Vec::new();
        }

        let mut results = Vec::new();
        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();

        // Start from source
        queue.push_back((source, Vec::new()));

        // Track visited states to avoid cycles (but allow revisiting with longer paths)
        // We use (current_type, path_length) as the key to allow different-length paths
        let mut visited_at_depth: HashMap<TypeId, usize> = HashMap::new();
        visited_at_depth.insert(source, 0);

        while let Some((current, path)) = queue.pop_front() {
            if path.len() > max_depth {
                continue;
            }

            // Found target?
            if current == target && !path.is_empty() {
                results.push(CompositionPath::new(path.clone(), source, target));
                // Don't stop -- we want all paths up to max_depth
                continue;
            }

            // Explore outgoing edges
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let new_path_len = path.len() + 1;

                        // Skip if we've visited this type at a shorter depth
                        // (unless it's the target, in which case we want to record the path)
                        if morph.target_type != target {
                            if let Some(&prev_depth) = visited_at_depth.get(&morph.target_type) {
                                if prev_depth <= new_path_len {
                                    continue;
                                }
                            }
                        }

                        if new_path_len <= max_depth {
                            let mut new_path = path.clone();
                            new_path.push(morph_id);

                            // Mark visited at this depth
                            visited_at_depth
                                .entry(morph.target_type)
                                .and_modify(|d| *d = (*d).min(new_path_len))
                                .or_insert(new_path_len);

                            queue.push_back((morph.target_type, new_path));
                        }
                    }
                }
            }
        }

        // Sort by path length
        results.sort_by_key(|p| p.len());
        results
    }

    /// Find the shortest composition path from source to target.
    ///
    /// Uses BFS to find the path with minimum number of morphisms.
    /// Returns `None` if no path exists.
    pub fn find_shortest_path(&self, source: TypeId, target: TypeId) -> Option<CompositionPath> {
        if source == target {
            // Identity path (empty)
            return Some(CompositionPath::new(Vec::new(), source, target));
        }

        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();
        let mut visited: HashSet<TypeId> = HashSet::new();

        queue.push_back((source, Vec::new()));
        visited.insert(source);

        while let Some((current, path)) = queue.pop_front() {
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let next_type = morph.target_type;

                        let mut new_path = path.clone();
                        new_path.push(morph_id);

                        // Found target!
                        if next_type == target {
                            return Some(CompositionPath::new(new_path, source, target));
                        }

                        // Continue BFS if not visited
                        if visited.insert(next_type) {
                            queue.push_back((next_type, new_path));
                        }
                    }
                }
            }
        }

        None
    }

    // -----------------------------------------------------------------------
    // 3d. Type Universe
    // -----------------------------------------------------------------------

    /// Get all types that appear as source or target.
    pub fn type_universe(&self) -> HashSet<TypeId> {
        let mut types = HashSet::new();
        for m in &self.morphisms {
            types.insert(m.source_type);
            types.insert(m.target_type);
        }
        types
    }

    /// Get type names for all types in the universe.
    pub fn type_names(&self) -> HashMap<TypeId, &'static str> {
        let mut names = HashMap::new();
        for m in &self.morphisms {
            names.insert(m.source_type, m.source_name);
            names.insert(m.target_type, m.target_name);
        }
        names
    }

    // -----------------------------------------------------------------------
    // 3e. Composition Synthesis
    // -----------------------------------------------------------------------

    /// Extract morphisms from a path and compose them.
    ///
    /// This is a helper that retrieves the `Arc<dyn Morphism<A, B>>` for each
    /// step in the path. The caller must compose them manually using the
    /// `compose` function from `morphism.rs`.
    ///
    /// # Type Safety Note
    ///
    /// Due to type erasure, composition requires the caller to know the
    /// intermediate types. This function returns the raw morphism wrappers;
    /// use `compose_path` for type-safe composition when types are known.
    pub fn get_path_morphisms(&self, path: &CompositionPath) -> Vec<&RegisteredMorphism> {
        path.morphism_ids
            .iter()
            .filter_map(|&id| self.get(id))
            .collect()
    }

    /// Compose a 2-step path into a single morphism.
    ///
    /// # Type Parameters
    ///
    /// - `A`: Source type of first morphism
    /// - `B`: Target type of first morphism / Source type of second morphism
    /// - `C`: Target type of second morphism
    ///
    /// # Returns
    ///
    /// `None` if:
    /// - Path doesn't have exactly 2 morphisms
    /// - Morphisms can't be downcast to the specified types
    pub fn compose_path_2<A, B, C>(&self, path: &CompositionPath) -> Option<Arc<dyn Morphism<A, C>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
    {
        if path.len() != 2 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;

        Some(super::morphism::compose(f, g))
    }

    /// Compose a 3-step path into a single morphism.
    pub fn compose_path_3<A, B, C, D>(
        &self,
        path: &CompositionPath,
    ) -> Option<Arc<dyn Morphism<A, D>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
        D: Send + Sync + 'static,
    {
        if path.len() != 3 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;
        let h = self.get(path.morphism_ids[2])?.downcast_arc::<C, D>()?;

        Some(super::morphism::compose(super::morphism::compose(f, g), h))
    }

    // -----------------------------------------------------------------------
    // 3f. Report / Debug
    // -----------------------------------------------------------------------

    /// Generate a human-readable report of the registry.
    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "# MorphismRegistry Report ({} morphisms)",
            self.len()
        ));
        lines.push(String::new());

        // Type universe
        let names = self.type_names();
        lines.push(format!("## Type Universe ({} types)", names.len()));
        for (tid, name) in &names {
            let outgoing = self.find_by_source_id(*tid).len();
            let incoming = self.find_by_target_id(*tid).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                name, outgoing, incoming
            ));
        }
        lines.push(String::new());

        // Morphisms
        lines.push("## Registered Morphisms".to_string());
        for m in &self.morphisms {
            lines.push(format!(
                "  - [{}] `{}`: {} -> {}",
                m.id, m.name, m.source_name, m.target_name
            ));
        }

        lines.join("\n")
    }
}

impl Default for MorphismRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for MorphismRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MorphismRegistry")
            .field("morphisms", &self.morphisms.len())
            .field("types", &self.type_universe().len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::morphism::{arr, FnMorphism, MorphismKind, MorphismMeta};

    #[test]
    fn test_registry_empty() {
        let reg = MorphismRegistry::new();
        assert!(reg.is_empty());
        assert_eq!(reg.len(), 0);
    }

    #[test]
    fn test_register_and_lookup() {
        let mut reg = MorphismRegistry::new();

        // Register a simple morphism: i32 -> String
        let id = reg.register(
            "to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_string",
                    "to_string",
                    "i32",
                    "String",
                    MorphismKind::Skill,
                ),
                |x: i32| Ok(x.to_string()),
            ),
        );

        assert_eq!(id, 0);
        assert_eq!(reg.len(), 1);

        // Find by source
        let by_source = reg.find_by_source::<i32>();
        assert_eq!(by_source.len(), 1);
        assert_eq!(by_source[0].name, "to_string");

        // Find by target
        let by_target = reg.find_by_target::<String>();
        assert_eq!(by_target.len(), 1);

        // Find direct
        let direct = reg.find_direct::<i32, String>();
        assert!(direct.is_some());
        assert_eq!(direct.unwrap().name, "to_string");
    }

    #[test]
    fn test_multiple_morphisms_same_types() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "double",
            FnMorphism::new(
                MorphismMeta::new("double", "double", "i32", "i32", MorphismKind::Skill),
                |x: i32| Ok(x * 2),
            ),
        );

        reg.register(
            "triple",
            FnMorphism::new(
                MorphismMeta::new("triple", "triple", "i32", "i32", MorphismKind::Skill),
                |x: i32| Ok(x * 3),
            ),
        );

        let all = reg.find_all_direct_by_id(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert_eq!(all.len(), 2);
    }

    #[test]
    fn test_shortest_path_direct() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "String", MorphismKind::Skill),
                |x: i32| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 1);
        assert!(p.is_direct());
    }

    #[test]
    fn test_shortest_path_composed() {
        let mut reg = MorphismRegistry::new();

        // i32 -> u64 -> String
        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Skill),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Skill),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);
        assert!(!p.is_direct());
    }

    #[test]
    fn test_no_path() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Skill),
                |x: i32| Ok(x as u64),
            ),
        );

        // No path from i32 to bool
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<bool>());
        assert!(path.is_none());
    }

    #[test]
    fn test_find_all_paths() {
        let mut reg = MorphismRegistry::new();

        // Two paths from i32 to String:
        // Path 1: i32 -> u64 -> String
        // Path 2: i32 -> f64 -> String
        reg.register(
            "to_u64",
            FnMorphism::new(
                MorphismMeta::new("to_u64", "to_u64", "i32", "u64", MorphismKind::Skill),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "u64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "u64_to_string",
                    "u64_to_string",
                    "u64",
                    "String",
                    MorphismKind::Skill,
                ),
                |x: u64| Ok(x.to_string()),
            ),
        );

        reg.register(
            "to_f64",
            FnMorphism::new(
                MorphismMeta::new("to_f64", "to_f64", "i32", "f64", MorphismKind::Skill),
                |x: i32| Ok(x as f64),
            ),
        );

        reg.register(
            "f64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "f64_to_string",
                    "f64_to_string",
                    "f64",
                    "String",
                    MorphismKind::Skill,
                ),
                |x: f64| Ok(x.to_string()),
            ),
        );

        let paths = reg.find_paths(TypeId::of::<i32>(), TypeId::of::<String>(), 5);
        assert_eq!(paths.len(), 2);
        assert!(paths.iter().all(|p| p.len() == 2));
    }

    #[test]
    fn test_identity_path() {
        let reg = MorphismRegistry::new();
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert!(path.is_some());
        assert!(path.unwrap().is_empty());
    }

    #[test]
    fn test_compose_path_2() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "double",
            arr::<i32, i32, _>("double", "double", "i32", "i32", |x| Ok(x * 2)),
        );

        reg.register_arc(
            "to_string",
            arr::<i32, String, _>("to_string", "to_string", "i32", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();

        // This should work: i32 -> i32 -> String
        // But actually our path is just i32 -> String (direct)
        // Let me add a 2-step path
        assert_eq!(p.len(), 1); // Direct path exists
    }

    #[test]
    fn test_compose_path_2_actual() {
        let mut reg = MorphismRegistry::new();

        // No direct i32 -> String, only via u64
        reg.register_arc(
            "to_u64",
            arr::<i32, u64, _>("to_u64", "to_u64", "i32", "u64", |x| Ok(x as u64)),
        );

        reg.register_arc(
            "u64_to_string",
            arr::<u64, String, _>("u64_to_string", "u64_to_string", "u64", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);

        // Compose the path
        let composed = reg.compose_path_2::<i32, u64, String>(&p);
        assert!(composed.is_some());

        // Apply the composed morphism
        let result = composed.unwrap().apply(42);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), "42");
    }

    #[test]
    fn test_type_universe() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Skill),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Skill),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let universe = reg.type_universe();
        assert_eq!(universe.len(), 3); // i32, u64, String
        assert!(universe.contains(&TypeId::of::<i32>()));
        assert!(universe.contains(&TypeId::of::<u64>()));
        assert!(universe.contains(&TypeId::of::<String>()));
    }

    #[test]
    fn test_report() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Skill),
                |x: i32| Ok(x as u64),
            ),
        );

        let report = reg.report();
        assert!(report.contains("MorphismRegistry Report"));
        assert!(report.contains("1 morphisms"));
        assert!(report.contains("Type Universe"));
    }

    #[test]
    fn test_diamond_pipeline() {
        // Classic Diamond Press pipeline:
        // Task -> RawCode (Monkey)
        // RawCode -> CritiquedCode (Jester)
        // CritiquedCode -> HardenedCode (Sentinel)
        let mut reg = MorphismRegistry::new();

        // Use newtype wrappers for type safety
        #[derive(Debug, Clone)]
        struct Task(String);
        #[derive(Debug, Clone)]
        struct RawCode(String);
        #[derive(Debug, Clone)]
        struct CritiquedCode(String);
        #[derive(Debug, Clone)]
        struct HardenedCode(String);

        reg.register(
            "monkey",
            FnMorphism::new(
                MorphismMeta::new("monkey", "Monkey", "Task", "RawCode", MorphismKind::Agent),
                |t: Task| Ok(RawCode(format!("// Generated: {}\nfn main() {{}}", t.0))),
            ),
        );

        reg.register(
            "jester",
            FnMorphism::new(
                MorphismMeta::new(
                    "jester",
                    "Jester",
                    "RawCode",
                    "CritiquedCode",
                    MorphismKind::Agent,
                ),
                |c: RawCode| Ok(CritiquedCode(format!("// Reviewed\n{}", c.0))),
            ),
        );

        reg.register(
            "sentinel",
            FnMorphism::new(
                MorphismMeta::new(
                    "sentinel",
                    "Sentinel",
                    "CritiquedCode",
                    "HardenedCode",
                    MorphismKind::Agent,
                ),
                |c: CritiquedCode| Ok(HardenedCode(format!("// Hardened\n{}", c.0))),
            ),
        );

        // Find path from Task to HardenedCode
        let path = reg.find_shortest_path(TypeId::of::<Task>(), TypeId::of::<HardenedCode>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 3);

        // Compose the full pipeline
        let composed = reg.compose_path_3::<Task, RawCode, CritiquedCode, HardenedCode>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(Task("solve hydrogen".into()));
        assert!(result.is_ok());
        let hardened = result.unwrap();
        assert!(hardened.0.contains("// Hardened"));
        assert!(hardened.0.contains("// Reviewed"));
        assert!(hardened.0.contains("// Generated"));
    }
}
// --- end source: omega_engine_v0/morphism_registry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morphism_registry.rs bytes=25145 sha256=345887a4625c933d21f6a4e52b8478deefaff20e07428baef5b0e5bdf0457474

use std::any::{Any, TypeId};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::Arc;

use crate::ascent::lambdas::l161::structcat::Morphism;

pub struct RegisteredMorphism {
    pub id: usize,
    pub name: String,
    pub source_type: TypeId,
    pub target_type: TypeId,
    pub source_name: &'static str,
    pub target_name: &'static str,
    inner: Arc<dyn Any + Send + Sync>,
}

impl RegisteredMorphism {
    pub fn downcast<M: 'static>(&self) -> Option<&M> {
        self.inner.downcast_ref::<M>()
    }

    pub fn downcast_arc<A: 'static, B: 'static>(&self) -> Option<Arc<dyn Morphism<A, B>>>
where
    {
        self.inner
            .downcast_ref::<MorphismWrapper<A, B>>()
            .map(|w| w.0.clone())
    }
}

impl fmt::Debug for RegisteredMorphism {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegisteredMorphism")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("source_name", &self.source_name)
            .field("target_name", &self.target_name)
            .finish()
    }
}

struct MorphismWrapper<A: 'static, B: 'static>(Arc<dyn Morphism<A, B>>);

#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Send for MorphismWrapper<A, B> {}
#[allow(unsafe_code)]
unsafe impl<A: 'static, B: 'static> Sync for MorphismWrapper<A, B> {}

#[derive(Clone, Debug)]
pub struct CompositionPath {
    pub morphism_ids: Vec<usize>,
    pub source_type: TypeId,
    pub target_type: TypeId,
}

impl CompositionPath {
    pub fn new(morphism_ids: Vec<usize>, source_type: TypeId, target_type: TypeId) -> Self {
        Self {
            morphism_ids,
            source_type,
            target_type,
        }
    }

    pub fn len(&self) -> usize {
        self.morphism_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.morphism_ids.is_empty()
    }

    pub fn is_direct(&self) -> bool {
        self.morphism_ids.len() == 1
    }
}

pub struct MorphismRegistry {
    morphisms: Vec<RegisteredMorphism>,
    source_index: HashMap<TypeId, Vec<usize>>,
    target_index: HashMap<TypeId, Vec<usize>>,
    next_id: usize,
}

impl MorphismRegistry {
    pub fn new() -> Self {
        Self {
            morphisms: Vec::new(),
            source_index: HashMap::new(),
            target_index: HashMap::new(),
            next_id: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.morphisms.is_empty()
    }

    pub fn register<A, B, M>(&mut self, name: impl Into<String>, morphism: M) -> usize
    where
        A: 'static,
        B: 'static,
        M: Morphism<A, B> + 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(Arc::new(morphism));
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    pub fn register_arc<A, B>(
        &mut self,
        name: impl Into<String>,
        morphism: Arc<dyn Morphism<A, B>>,
    ) -> usize
    where
        A: 'static,
        B: 'static,
    {
        let id = self.next_id;
        self.next_id += 1;

        let source_type = TypeId::of::<A>();
        let target_type = TypeId::of::<B>();

        let wrapper = MorphismWrapper::<A, B>(morphism);
        let inner: Arc<dyn Any + Send + Sync> = Arc::new(wrapper);

        let registered = RegisteredMorphism {
            id,
            name: name.into(),
            source_type,
            target_type,
            source_name: std::any::type_name::<A>(),
            target_name: std::any::type_name::<B>(),
            inner,
        };

        self.source_index.entry(source_type).or_default().push(id);
        self.target_index.entry(target_type).or_default().push(id);

        self.morphisms.push(registered);

        id
    }

    pub fn get(&self, id: usize) -> Option<&RegisteredMorphism> {
        self.morphisms.get(id)
    }

    pub fn find_by_source<A: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_source_id(TypeId::of::<A>())
    }

    pub fn find_by_source_id(&self, source: TypeId) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_by_target<B: 'static>(&self) -> Vec<&RegisteredMorphism> {
        self.find_by_target_id(TypeId::of::<B>())
    }

    pub fn find_by_target_id(&self, target: TypeId) -> Vec<&RegisteredMorphism> {
        self.target_index
            .get(&target)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_direct<A: 'static, B: 'static>(&self) -> Option<&RegisteredMorphism> {
        self.find_direct_by_id(TypeId::of::<A>(), TypeId::of::<B>())
    }

    pub fn find_direct_by_id(&self, source: TypeId, target: TypeId) -> Option<&RegisteredMorphism> {
        self.source_index.get(&source).and_then(|ids| {
            ids.iter()
                .filter_map(|&id| self.morphisms.get(id))
                .find(|m| m.target_type == target)
        })
    }

    pub fn find_all_direct_by_id(
        &self,
        source: TypeId,
        target: TypeId,
    ) -> Vec<&RegisteredMorphism> {
        self.source_index
            .get(&source)
            .map(|ids| {
                ids.iter()
                    .filter_map(|&id| self.morphisms.get(id))
                    .filter(|m| m.target_type == target)
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn find_paths(
        &self,
        source: TypeId,
        target: TypeId,
        max_depth: usize,
    ) -> Vec<CompositionPath> {
        if max_depth == 0 {
            return Vec::new();
        }

        let mut results = Vec::new();
        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();

        queue.push_back((source, Vec::new()));

        let mut visited_at_depth: HashMap<TypeId, usize> = HashMap::new();
        visited_at_depth.insert(source, 0);

        while let Some((current, path)) = queue.pop_front() {
            if path.len() > max_depth {
                continue;
            }

            if current == target && !path.is_empty() {
                results.push(CompositionPath::new(path.clone(), source, target));
                continue;
            }

            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let new_path_len = path.len() + 1;

                        if morph.target_type != target {
                            if let Some(&prev_depth) = visited_at_depth.get(&morph.target_type) {
                                if prev_depth <= new_path_len {
                                    continue;
                                }
                            }
                        }

                        if new_path_len <= max_depth {
                            let mut new_path = path.clone();
                            new_path.push(morph_id);

                            visited_at_depth
                                .entry(morph.target_type)
                                .and_modify(|d| *d = (*d).min(new_path_len))
                                .or_insert(new_path_len);

                            queue.push_back((morph.target_type, new_path));
                        }
                    }
                }
            }
        }

        results.sort_by_key(|p| p.len());
        results
    }

    pub fn find_shortest_path(&self, source: TypeId, target: TypeId) -> Option<CompositionPath> {
        if source == target {
            return Some(CompositionPath::new(Vec::new(), source, target));
        }

        let mut queue: VecDeque<(TypeId, Vec<usize>)> = VecDeque::new();
        let mut visited: HashSet<TypeId> = HashSet::new();

        queue.push_back((source, Vec::new()));
        visited.insert(source);

        while let Some((current, path)) = queue.pop_front() {
            if let Some(outgoing_ids) = self.source_index.get(&current) {
                for &morph_id in outgoing_ids {
                    if let Some(morph) = self.morphisms.get(morph_id) {
                        let next_type = morph.target_type;

                        let mut new_path = path.clone();
                        new_path.push(morph_id);

                        if next_type == target {
                            return Some(CompositionPath::new(new_path, source, target));
                        }

                        if visited.insert(next_type) {
                            queue.push_back((next_type, new_path));
                        }
                    }
                }
            }
        }

        None
    }

    pub fn type_universe(&self) -> HashSet<TypeId> {
        let mut types = HashSet::new();
        for m in &self.morphisms {
            types.insert(m.source_type);
            types.insert(m.target_type);
        }
        types
    }

    pub fn type_names(&self) -> HashMap<TypeId, &'static str> {
        let mut names = HashMap::new();
        for m in &self.morphisms {
            names.insert(m.source_type, m.source_name);
            names.insert(m.target_type, m.target_name);
        }
        names
    }

    pub fn get_path_morphisms(&self, path: &CompositionPath) -> Vec<&RegisteredMorphism> {
        path.morphism_ids
            .iter()
            .filter_map(|&id| self.get(id))
            .collect()
    }

    pub fn compose_path_2<A, B, C>(&self, path: &CompositionPath) -> Option<Arc<dyn Morphism<A, C>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
    {
        if path.len() != 2 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(f, g))
    }

    pub fn compose_path_3<A, B, C, D>(
        &self,
        path: &CompositionPath,
    ) -> Option<Arc<dyn Morphism<A, D>>>
    where
        A: Send + Sync + 'static,
        B: Send + Sync + 'static,
        C: Send + Sync + 'static,
        D: Send + Sync + 'static,
    {
        if path.len() != 3 {
            return None;
        }

        let f = self.get(path.morphism_ids[0])?.downcast_arc::<A, B>()?;
        let g = self.get(path.morphism_ids[1])?.downcast_arc::<B, C>()?;
        let h = self.get(path.morphism_ids[2])?.downcast_arc::<C, D>()?;

        Some(crate::ascent::lambdas::l161::structcat::compose(
            crate::ascent::lambdas::l161::structcat::compose(f, g),
            h,
        ))
    }

    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "# MorphismRegistry Report ({} morphisms)",
            self.len()
        ));
        lines.push(String::new());

        let names = self.type_names();
        lines.push(format!("## Type Universe ({} types)", names.len()));
        for (tid, name) in &names {
            let outgoing = self.find_by_source_id(*tid).len();
            let incoming = self.find_by_target_id(*tid).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                name, outgoing, incoming
            ));
        }
        lines.push(String::new());

        lines.push("## Registered Morphisms".to_string());
        for m in &self.morphisms {
            lines.push(format!(
                "  - [{}] `{}`: {} -> {}",
                m.id, m.name, m.source_name, m.target_name
            ));
        }

        lines.join("\n")
    }
}

impl Default for MorphismRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for MorphismRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MorphismRegistry")
            .field("morphisms", &self.morphisms.len())
            .field("types", &self.type_universe().len())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{arr, FnMorphism, MorphismKind, MorphismMeta};

    #[test]
    fn test_registry_empty() {
        let reg = MorphismRegistry::new();
        assert!(reg.is_empty());
        assert_eq!(reg.len(), 0);
    }

    #[test]
    fn test_register_and_lookup() {
        let mut reg = MorphismRegistry::new();

        let id = reg.register(
            "to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_string",
                    "to_string",
                    "i32",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x.to_string()),
            ),
        );

        assert_eq!(id, 0);
        assert_eq!(reg.len(), 1);

        let by_source = reg.find_by_source::<i32>();
        assert_eq!(by_source.len(), 1);
        assert_eq!(by_source[0].name, "to_string");

        let by_target = reg.find_by_target::<String>();
        assert_eq!(by_target.len(), 1);

        let direct = reg.find_direct::<i32, String>();
        assert!(direct.is_some());
        assert_eq!(direct.unwrap().name, "to_string");
    }

    #[test]
    fn test_multiple_morphisms_same_types() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "double",
            FnMorphism::new(
                MorphismMeta::new(
                    "double",
                    "double",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 2),
            ),
        );

        reg.register(
            "triple",
            FnMorphism::new(
                MorphismMeta::new(
                    "triple",
                    "triple",
                    "i32",
                    "i32",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x * 3),
            ),
        );

        let all = reg.find_all_direct_by_id(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert_eq!(all.len(), 2);
    }

    #[test]
    fn test_shortest_path_direct() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "String", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 1);
        assert!(p.is_direct());
    }

    #[test]
    fn test_shortest_path_composed() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);
        assert!(!p.is_direct());
    }

    #[test]
    fn test_no_path() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<bool>());
        assert!(path.is_none());
    }

    #[test]
    fn test_find_all_paths() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "to_u64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_u64",
                    "to_u64",
                    "i32",
                    "u64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "u64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "u64_to_string",
                    "u64_to_string",
                    "u64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: u64| Ok(x.to_string()),
            ),
        );

        reg.register(
            "to_f64",
            FnMorphism::new(
                MorphismMeta::new(
                    "to_f64",
                    "to_f64",
                    "i32",
                    "f64",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: i32| Ok(x as f64),
            ),
        );

        reg.register(
            "f64_to_string",
            FnMorphism::new(
                MorphismMeta::new(
                    "f64_to_string",
                    "f64_to_string",
                    "f64",
                    "String",
                    MorphismKind::Compute,
                    vec![],
                ),
                |x: f64| Ok(x.to_string()),
            ),
        );

        let paths = reg.find_paths(TypeId::of::<i32>(), TypeId::of::<String>(), 5);
        assert_eq!(paths.len(), 2);
        assert!(paths.iter().all(|p| p.len() == 2));
    }

    #[test]
    fn test_identity_path() {
        let reg = MorphismRegistry::new();
        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<i32>());
        assert!(path.is_some());
        assert!(path.unwrap().is_empty());
    }

    #[test]
    fn test_compose_path_2() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "double",
            arr::<i32, i32, _>("double", "double", "i32", "i32", |x| Ok(x * 2)),
        );

        reg.register_arc(
            "to_string",
            arr::<i32, String, _>("to_string", "to_string", "i32", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();

        assert_eq!(p.len(), 1); // Direct path exists
    }

    #[test]
    fn test_compose_path_2_actual() {
        let mut reg = MorphismRegistry::new();

        reg.register_arc(
            "to_u64",
            arr::<i32, u64, _>("to_u64", "to_u64", "i32", "u64", |x| Ok(x as u64)),
        );

        reg.register_arc(
            "u64_to_string",
            arr::<u64, String, _>("u64_to_string", "u64_to_string", "u64", "String", |x| {
                Ok(x.to_string())
            }),
        );

        let path = reg.find_shortest_path(TypeId::of::<i32>(), TypeId::of::<String>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 2);

        let composed = reg.compose_path_2::<i32, u64, String>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(42);
        assert!(result.is_ok());
        assert_eq!(result.unwrap(), "42");
    }

    #[test]
    fn test_type_universe() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        reg.register(
            "g",
            FnMorphism::new(
                MorphismMeta::new("g", "g", "u64", "String", MorphismKind::Compute, vec![]),
                |x: u64| Ok(x.to_string()),
            ),
        );

        let universe = reg.type_universe();
        assert_eq!(universe.len(), 3); // i32, u64, String
        assert!(universe.contains(&TypeId::of::<i32>()));
        assert!(universe.contains(&TypeId::of::<u64>()));
        assert!(universe.contains(&TypeId::of::<String>()));
    }

    #[test]
    fn test_report() {
        let mut reg = MorphismRegistry::new();

        reg.register(
            "f",
            FnMorphism::new(
                MorphismMeta::new("f", "f", "i32", "u64", MorphismKind::Compute, vec![]),
                |x: i32| Ok(x as u64),
            ),
        );

        let report = reg.report();
        assert!(report.contains("MorphismRegistry Report"));
        assert!(report.contains("1 morphisms"));
        assert!(report.contains("Type Universe"));
    }

    #[test]
    fn test_diamond_pipeline() {
        let mut reg = MorphismRegistry::new();

        #[derive(Debug, Clone)]
        struct Task(String);
        #[derive(Debug, Clone)]
        struct RawCode(String);
        #[derive(Debug, Clone)]
        struct CritiquedCode(String);
        #[derive(Debug, Clone)]
        struct HardenedCode(String);

        reg.register(
            "monkey",
            FnMorphism::new(
                MorphismMeta::new(
                    "monkey",
                    "Monkey",
                    "Task",
                    "RawCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |t: Task| Ok(RawCode(format!("// Generated: {}\nfn main() {{}}", t.0))),
            ),
        );

        reg.register(
            "jester",
            FnMorphism::new(
                MorphismMeta::new(
                    "jester",
                    "Jester",
                    "RawCode",
                    "CritiquedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: RawCode| Ok(CritiquedCode(format!("// Reviewed\n{}", c.0))),
            ),
        );

        reg.register(
            "sentinel",
            FnMorphism::new(
                MorphismMeta::new(
                    "sentinel",
                    "Sentinel",
                    "CritiquedCode",
                    "HardenedCode",
                    MorphismKind::Operator,
                    vec![],
                ),
                |c: CritiquedCode| Ok(HardenedCode(format!("// Hardened\n{}", c.0))),
            ),
        );

        let path = reg.find_shortest_path(TypeId::of::<Task>(), TypeId::of::<HardenedCode>());
        assert!(path.is_some());
        let p = path.unwrap();
        assert_eq!(p.len(), 3);

        let composed = reg.compose_path_3::<Task, RawCode, CritiquedCode, HardenedCode>(&p);
        assert!(composed.is_some());

        let result = composed.unwrap().apply(Task("solve hydrogen".into()));
        assert!(result.is_ok());
        let hardened = result.unwrap();
        assert!(hardened.0.contains("// Hardened"));
        assert!(hardened.0.contains("// Reviewed"));
        assert!(hardened.0.contains("// Generated"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__morphism_registry.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__morphism_registry.rs bytes=631 sha256=45148dfbcc0dbbd03cc425ec058b2325ea92d8ac76b3578a109030101cb6a266
use std::any::TypeId;

pub struct MorphismRecord {
    pub id: String,
    pub name: String,
    pub source_type: TypeId,
    pub target_type: TypeId,
    pub source_name: &'static str,
    pub target_name: &'static str,
}

pub struct MorphismRegistry {
    pub morphisms: Vec<MorphismRecord>,
}

impl MorphismRegistry {
    pub fn len(&self) -> usize {
        self.morphisms.len()
    }

    pub fn find_by_source_id(&self, _tid: TypeId) -> Vec<&MorphismRecord> {
        vec![] // Stub
    }

    pub fn find_by_target_id(&self, _tid: TypeId) -> Vec<&MorphismRecord> {
        vec![] // Stub
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__morphism_registry.rs
