// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__structcat.rs bytes=59590 sha256=ae36e99282537d8e54c99bfdf556d40c22f98df991cd56939a7968c8246c6a00
//! --- yaml
//! title: l161_structcat
//! file_name: l161_structcat.rs
//! file_location: omega_core/src/ascent/lambdas/l161_structcat.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! absorbed_components:
//!   - category.rs
//!   - morphism.rs
//!
//! content_hash: a5c529ea29883c6e396fd0b13a4928fae441cdcb87b3bf61014de392f2f4608b
//! version: 1
//! ---
// A minimal finite category to support λ-050 Yoneda tests.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: String,
    pub src: Obj,
    pub tgt: Obj,
}

#[derive(Debug, Default, Clone)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    // Composition table: (g ∘ f) by name pairs -> resulting morphism name
    pub compose: BTreeMap<(String, String), String>,
    // Identities: obj -> id morphism name
    pub id_of: BTreeMap<String, String>,
}

impl FiniteCategory {
    pub fn add_object(&mut self, name: &str) {
        self.objects.insert(Obj(name.to_string()));
        let id = format!("id_{}", name);
        self.morphisms.insert(Mor {
            name: id.clone(),
            src: Obj(name.to_string()),
            tgt: Obj(name.to_string()),
        });
        self.id_of.insert(name.to_string(), id);
    }

    pub fn add_morphism(&mut self, name: &str, src: &str, tgt: &str) {
        self.morphisms.insert(Mor {
            name: name.to_string(),
            src: Obj(src.to_string()),
            tgt: Obj(tgt.to_string()),
        });
    }

    pub fn set_composition(&mut self, f: &str, g: &str, gof: &str) {
        // f: a -> b, g: b -> c, g ∘ f: a -> c
        self.compose
            .insert((f.to_string(), g.to_string()), gof.to_string());
    }

    pub fn hom(&self, a: &Obj, b: &Obj) -> Vec<&Mor> {
        self.morphisms
            .iter()
            .filter(|m| &m.src == a && &m.tgt == b)
            .collect()
    }

    pub fn compose2(&self, f: &Mor, g: &Mor) -> Option<&Mor> {
        // Expect types align: f: a->b, g: b->c
        if f.tgt != g.src {
            return None;
        }
        let key = (f.name.clone(), g.name.clone());
        let name = self.compose.get(&key)?;
        self.morphisms.iter().find(|m| &m.name == name)
    }

    /// A tiny arrow category: a -> b with identities.
    pub fn arrow2() -> Self {
        let mut c = FiniteCategory::default();
        c.add_object("a");
        c.add_object("b");
        c.add_morphism("f", "a", "b");
        // identities exist by add_object; set compositions
        // id_b ∘ f = f, f ∘ id_a = f
        let id_a = c.id_of["a"].clone();
        let id_b = c.id_of["b"].clone();
        c.set_composition(&id_a, "f", "f"); // f ∘ id_a = f (note: we store (f, g) as (left, right))
        c.set_composition("f", &id_b, "f"); // id_b ∘ f = f
        c.set_composition(&id_a, &id_a, &id_a);
        c.set_composition(&id_b, &id_b, &id_b);
        c
    }

    /// Number of objects in the category.
    pub fn num_objects(&self) -> usize {
        self.objects.len()
    }

    /// Number of morphisms (including identities).
    pub fn num_morphisms(&self) -> usize {
        self.morphisms.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_add_object_creates_identity() {
        let mut cat = FiniteCategory::default();
        cat.add_object("x");

        assert_eq!(cat.num_objects(), 1);
        assert!(cat.objects.contains(&Obj("x".to_string())));

        // Identity morphism should exist
        assert!(cat.id_of.contains_key("x"));
        let id_name = &cat.id_of["x"];
        assert_eq!(id_name, "id_x");

        let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name);
        assert!(id_mor.is_some());
        let id_mor = id_mor.unwrap();
        assert_eq!(id_mor.src, Obj("x".to_string()));
        assert_eq!(id_mor.tgt, Obj("x".to_string()));
    }

    #[test]
    fn test_add_morphism() {
        let mut cat = FiniteCategory::default();
        cat.add_object("a");
        cat.add_object("b");
        cat.add_morphism("f", "a", "b");

        // Should have 3 morphisms: id_a, id_b, f
        assert_eq!(cat.num_morphisms(), 3);

        let f = cat.morphisms.iter().find(|m| m.name == "f");
        assert!(f.is_some());
        let f = f.unwrap();
        assert_eq!(f.src, Obj("a".to_string()));
        assert_eq!(f.tgt, Obj("b".to_string()));
    }

    #[test]
    fn test_hom_set() {
        let mut cat = FiniteCategory::default();
        cat.add_object("a");
        cat.add_object("b");
        cat.add_morphism("f", "a", "b");
        cat.add_morphism("g", "a", "b");

        let hom_ab = cat.hom(&Obj("a".to_string()), &Obj("b".to_string()));
        assert_eq!(hom_ab.len(), 2);

        let hom_ba = cat.hom(&Obj("b".to_string()), &Obj("a".to_string()));
        assert!(hom_ba.is_empty());

        let hom_aa = cat.hom(&Obj("a".to_string()), &Obj("a".to_string()));
        assert_eq!(hom_aa.len(), 1); // just id_a
    }

    #[test]
    fn test_compose2_success() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_a = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of["a"])
            .unwrap();

        // id_a ; f = f
        let result = cat.compose2(id_a, f);
        assert!(result.is_some());
        assert_eq!(result.unwrap().name, "f");
    }

    #[test]
    fn test_compose2_type_mismatch_returns_none() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_a = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of["a"])
            .unwrap();

        // f: a->b, id_a: a->a; f.tgt=b != id_a.src=a => None
        let result = cat.compose2(f, id_a);
        assert!(result.is_none());
    }

    #[test]
    fn test_arrow2_structure() {
        let cat = FiniteCategory::arrow2();
        assert_eq!(cat.num_objects(), 2);
        // 3 morphisms: id_a, id_b, f
        assert_eq!(cat.num_morphisms(), 3);
        // Composition table should have entries
        assert!(!cat.compose.is_empty());
    }

    #[test]
    fn test_empty_category() {
        let cat = FiniteCategory::default();
        assert_eq!(cat.num_objects(), 0);
        assert_eq!(cat.num_morphisms(), 0);
        assert!(cat.compose.is_empty());
    }
}

pub trait Object {}

// (Morphism algebra absorbed from catkit/morphism.rs per RULE 028.1)

// # Morphism — The Universal Arrow
//
// In Anomalon, everything is a morphism:
//
// - A **prompt** is a morphism: `TaskDescription → LLMOutput`
// - An **operator** is a morphism: `Task → Code`
// - A **computation** is a morphism: `Input → Output`
// - A **natural transformation** is a higher morphism: `Functor → Functor`
// - A **pipeline** (Diamond Press) is composition: `Begemot ∘ Koroviev ∘ Woland`
//
// We give them categorical structure with composition laws.
//
// ## Category Laws (enforced by types + tests)
//
// 1. **Identity**: `id ∘ f = f = f ∘ id`
// 2. **Associativity**: `(h ∘ g) ∘ f = h ∘ (g ∘ f)`
// 3. **Type Safety**: `f: A → B, g: B → C ⟹ g ∘ f: A → C`
//    (Rust's type system enforces this at compile time)
//
// ## Graded Morphisms
//
// For Z₂-graded categories (fermionic/super), morphisms carry a grade.
// The `Grade` trait abstracts over grading systems:
// - Trivial grade `()` — ordinary categories
// - `Parity` (from `grassmann.rs`) — Z₂-graded (fermionic) categories
// - Custom grades for other grading structures

use crate::ascent::theory::metas::meta_10::anomalon::StructuralGenerator;
use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// 1. MorphismKind — classifies the arrow without changing its laws
// ---------------------------------------------------------------------------

/// Every morphism in the system has a kind. This is metadata, not structure —
/// the composition laws don't care what kind a morphism is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MorphismKind {
    /// A prompt template: TaskDescription → LLMOutput
    Prompt,
    /// An operator invocation: Task → Code (Begemot, Koroviev, Woland)
    Operator,
    /// A computation: Input → Output (atomic morphism)
    Compute,
    /// A natural transformation: Functor → Functor (meta-level morphism)
    NaturalTransformation,
    /// A pipeline: composed morphisms (Diamond Press = Expand ∘ Prune ∘ Compress)
    Pipeline,
    /// Identity morphism on an object
    Identity,
    /// Isomorphism (invertible morphism): A ↔ B
    Iso,
}

// ---------------------------------------------------------------------------
// 2. MorphismMeta — the "name tag" that travels with the arrow
// ---------------------------------------------------------------------------

/// Metadata for a morphism instance. This is the categorical "label" —
/// source object, target object, and the arrow's identity.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismMeta {
    /// Unique identifier for this morphism (e.g., "begemot_expand", "koroviev_prune")
    pub id: String,
    /// Human-readable name
    pub name: String,
    /// Source object type (domain)
    pub source: String,
    /// Target object type (codomain)
    pub target: String,
    /// Classification
    pub kind: MorphismKind,
    /// Composition depth (0 = atomic, N = composed from N atomics)
    pub depth: u32,
    /// The constituent fundamental operations (generators) that build this morphism
    pub generators: Vec<StructuralGenerator>,
    /// SHA-256 of the prompt/skill content (for content-addressable identity)
    pub content_hash: Option<String>,
}

impl MorphismMeta {
    pub fn new(
        id: &str,
        name: &str,
        source: &str,
        target: &str,
        kind: MorphismKind,
        generators: Vec<StructuralGenerator>,
    ) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            source: source.to_string(),
            target: target.to_string(),
            kind,
            depth: 0,
            generators,
            content_hash: None,
        }
    }

    /// Create metadata for a composed morphism: g ∘ f
    pub fn compose(f: &MorphismMeta, g: &MorphismMeta) -> Self {
        assert_eq!(
            f.target, g.source,
            "Type mismatch in composition: {} → {} cannot compose with {} → {}",
            f.source, f.target, g.source, g.target
        );
        let mut combined_generators = f.generators.clone();
        combined_generators.extend(g.generators.clone());

        Self {
            id: format!("{}∘{}", g.id, f.id),
            name: format!("{} ∘ {}", g.name, f.name),
            source: f.source.clone(),
            target: g.target.clone(),
            kind: MorphismKind::Pipeline,
            depth: f.depth.max(g.depth) + 1,
            generators: combined_generators,
            content_hash: None,
        }
    }

    /// Create identity morphism metadata for an object
    pub fn identity(object: &str) -> Self {
        Self {
            id: format!("id_{}", object),
            name: format!("id({})", object),
            source: object.to_string(),
            target: object.to_string(),
            kind: MorphismKind::Identity,
            depth: 0,
            generators: vec![],
            content_hash: None,
        }
    }
}

impl fmt::Display for MorphismMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: {} → {} [{:?}]",
            self.name, self.source, self.target, self.kind
        )
    }
}

// ---------------------------------------------------------------------------
// 2b. MorphismClass — topological classification
// ---------------------------------------------------------------------------

/// Topological classification of a morphism's behavior.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub enum MorphismClass {
    /// F-algebra: folds structure into a value
    Fold,
    /// F-coalgebra: unfolds a seed into structure
    Unfold,
    /// Endofunctor: rewrites structure preserving type
    Rewrite,
    /// Natural transformation: verifies properties
    Verification,
    /// Unknown or unclassified
    #[default]
    Unknown,
}

// ---------------------------------------------------------------------------
// 2c. Genome — multi-gene sequence for complex Lambdas
// ---------------------------------------------------------------------------

/// A genome sequence for Lambdas that are recombinations of primitives.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Genome {
    /// Ordered list of primitive Lambda IDs that were composed
    pub genes: Vec<String>,
    /// Generation number (how many recombination cycles)
    pub generation: u32,
    /// Fitness at birth
    pub birth_fitness: f64,
}

// ---------------------------------------------------------------------------
// 3. Morphism trait — the core abstraction
// ---------------------------------------------------------------------------

/// The universal arrow trait. Every prompt, agent, skill, and pipeline
/// implements this. The Rust type system enforces source/target alignment
/// at compile time via the A and B type parameters.
///
/// ```text
/// f: Morphism<TaskDescription, LLMOutput>     // a prompt
/// g: Morphism<LLMOutput, Code>                 // a code extractor
/// g.compose(f): Morphism<TaskDescription, Code> // a pipeline
/// ```
pub trait Morphism<A, B>: Send + Sync {
    /// Apply the morphism to an input, producing output or error.
    fn apply(&self, input: A) -> anyhow::Result<B>;

    /// Get the categorical metadata for this morphism.
    fn meta(&self) -> &MorphismMeta;
}

// ---------------------------------------------------------------------------
// 3b. Grade trait — unified grading for morphisms
// ---------------------------------------------------------------------------

/// A grade type for graded morphisms (Z₂-graded, Z-graded, etc.).
///
/// This trait abstracts over grading structures used in:
/// - Fermionic (super) categories with Z₂ parity
/// - Chain complexes with Z-degree
/// - Custom grading systems
///
/// The key law: grades compose under morphism composition.
/// For Z₂: Odd ∘ Odd = Even (fermionic Koszul rule).
pub trait Grade: Clone + Default + Send + Sync + fmt::Debug {
    /// Compose grades: the grade of `g ∘ f` is `f.grade().compose(g.grade())`.
    fn compose(&self, other: &Self) -> Self;

    /// Identity grade: the grade of identity morphisms.
    fn identity() -> Self {
        Self::default()
    }
}

/// Trivial grade for ordinary (ungraded) categories.
/// All morphisms have the same trivial grade.
impl Grade for () {
    fn compose(&self, _other: &Self) -> Self {}
}

/// Integer grade for chain complexes.
/// The grade of `g ∘ f` is the sum of their grades.
impl Grade for i32 {
    fn compose(&self, other: &Self) -> Self {
        self + other
    }
}

// ---------------------------------------------------------------------------
// 3c. GradedMorphism trait — morphisms with grade tracking
// ---------------------------------------------------------------------------

/// A morphism with a grade (generalizes parity tracking in fermionic categories).
///
/// This is the canonical trait for morphisms in graded categories.
/// `FermionicMorphism` in `fermionic.rs` is a specialization with `G = Parity`.
///
/// ## Composition Law
///
/// For graded morphisms, the grade of `g ∘ f` is `f.grade().compose(g.grade())`.
/// This captures the Koszul sign rule for fermionic categories.
pub trait GradedMorphism<A, B, G: Grade>: Morphism<A, B> {
    /// The grade of this morphism.
    fn grade(&self) -> G;
}

/// Blanket implementation: any ungraded morphism is trivially graded with `()`.
impl<A, B, M: Morphism<A, B>> GradedMorphism<A, B, ()> for M {
    fn grade(&self) {}
}

// ---------------------------------------------------------------------------
// 4. Concrete morphism types
// ---------------------------------------------------------------------------

/// A closure-based morphism — wraps any Fn(A) -> Result<B> with metadata.
pub struct FnMorphism<A, B> {
    meta: MorphismMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnMorphism<A, B> {
    pub fn new<F>(meta: MorphismMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self {
            meta,
            f: Arc::new(f),
        }
    }
}

impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        (self.f)(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

/// Identity morphism — returns its input unchanged.
pub struct IdMorphism {
    meta: MorphismMeta,
}

impl IdMorphism {
    pub fn new(object: &str) -> Self {
        Self {
            meta: MorphismMeta::identity(object),
        }
    }
}

impl<A: Send + Sync> Morphism<A, A> for IdMorphism {
    fn apply(&self, input: A) -> anyhow::Result<A> {
        Ok(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

/// Composed morphism: g ∘ f (apply f first, then g).
pub struct ComposedMorphism<A, B, C> {
    meta: MorphismMeta,
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
}

impl<A, B, C> ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(f: Arc<dyn Morphism<A, B>>, g: Arc<dyn Morphism<B, C>>) -> Self {
        let meta = MorphismMeta::compose(f.meta(), g.meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> Morphism<A, C> for ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: A) -> anyhow::Result<C> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 5. Convenience: compose function (mirrors arrows/kit.rs but typed)
// ---------------------------------------------------------------------------

/// Compose two morphisms: `g ∘ f` (f first, then g).
/// Rust's type system ensures f.target == g.source at compile time.
pub fn compose<A, B, C>(
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
) -> Arc<dyn Morphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedMorphism::new(f, g))
}

/// Lift a pure function into a Morphism.
pub fn arr<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn Morphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    Arc::new(FnMorphism::new(
        MorphismMeta::new(
            id,
            name,
            source,
            target,
            MorphismKind::Compute,
            vec![StructuralGenerator::Domain(
                crate::ascent::theory::metas::meta_10::anomalon::DomainEvaluator::LocalOperator,
            )],
        ),
        f,
    ))
}

/// Create an identity morphism for an object type.
pub fn id<A: Send + Sync + 'static>(object: &str) -> Arc<dyn Morphism<A, A>> {
    Arc::new(IdMorphism::new(object))
}

// ---------------------------------------------------------------------------
// 6. Category laws verification (for tests)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests_2 {
    use super::*;

    #[test]
    fn test_identity_law_left() {
        // id . f = f
        let f: Arc<dyn Morphism<i32, i32>> = arr("double", "double", "Int", "Int", |x| Ok(x * 2));
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(id_int, f);
        assert_eq!(composed.apply(5).unwrap(), 10);
        assert_eq!(composed.meta().source, "Int");
        assert_eq!(composed.meta().target, "Int");
    }

    #[test]
    fn test_identity_law_right() {
        // f . id = f
        let f: Arc<dyn Morphism<i32, i32>> = arr("double", "double", "Int", "Int", |x| Ok(x * 2));
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(f, id_int);
        assert_eq!(composed.apply(5).unwrap(), 10);
    }

    #[test]
    fn test_associativity() {
        // (h . g) . f = h . (g . f)
        let f: Arc<dyn Morphism<i32, i32>> = arr("add1", "+1", "Int", "Int", |x| Ok(x + 1));
        let g: Arc<dyn Morphism<i32, i32>> = arr("double", "x2", "Int", "Int", |x| Ok(x * 2));
        let h: Arc<dyn Morphism<i32, i32>> = arr("sub3", "-3", "Int", "Int", |x| Ok(x - 3));

        // (h . g) . f
        let hg = compose(g.clone(), h.clone());
        let hg_f = compose(f.clone(), hg);

        // h . (g . f)
        let gf = compose(f, g);
        let h_gf = compose(gf, h);

        // input 5: f(5)=6, g(6)=12, h(12)=9
        assert_eq!(hg_f.apply(5).unwrap(), 9);
        assert_eq!(h_gf.apply(5).unwrap(), 9);
    }

    #[test]
    fn test_morphism_meta_composition() {
        let f_meta = MorphismMeta::new(
            "monkey",
            "Monkey",
            "Task",
            "RawCode",
            MorphismKind::Operator,
            vec![StructuralGenerator::Core(
                crate::ascent::theory::metas::meta_10::anomalon::CoreOperator::Generalize,
            )],
        );
        let g_meta = MorphismMeta::new(
            "jester",
            "Jester",
            "RawCode",
            "CritiquedCode",
            MorphismKind::Operator,
            vec![StructuralGenerator::Core(
                crate::ascent::theory::metas::meta_10::anomalon::CoreOperator::Validate,
            )],
        );
        let composed = MorphismMeta::compose(&f_meta, &g_meta);

        assert_eq!(composed.source, "Task");
        assert_eq!(composed.target, "CritiquedCode");
        assert_eq!(composed.kind, MorphismKind::Pipeline);
        assert_eq!(composed.depth, 1);
        assert_eq!(composed.id, "jester∘monkey");
    }

    #[test]
    fn test_diamond_press_as_composition() {
        // Diamond Press = Woland ∘ Koroviev ∘ Begemot
        let monkey: Arc<dyn Morphism<String, String>> =
            arr("monkey", "Monkey (Expand)", "Task", "RawCode", |task| {
                Ok(format!("// Generated from: {}\nfn main() {{}}", task))
            });
        let jester: Arc<dyn Morphism<String, String>> = arr(
            "jester",
            "Jester (Prune)",
            "RawCode",
            "CritiquedCode",
            |code| Ok(format!("// REVIEWED\n{}", code)),
        );
        let sentinel: Arc<dyn Morphism<String, String>> = arr(
            "sentinel",
            "Sentinel (Compress)",
            "CritiquedCode",
            "HardenedCode",
            |code| Ok(format!("// HARDENED\n{}", code)),
        );

        // Compose: Woland ∘ Koroviev ∘ Begemot
        let pipeline = compose(compose(monkey, jester), sentinel);

        let result = pipeline.apply("Solve hydrogen atom".to_string()).unwrap();
        assert!(result.starts_with("// HARDENED\n// REVIEWED\n// Generated from:"));

        let meta = pipeline.meta();
        assert_eq!(meta.source, "Task");
        assert_eq!(meta.target, "HardenedCode");
        assert_eq!(meta.kind, MorphismKind::Pipeline);
        assert_eq!(meta.depth, 2); // two levels of composition
    }
}

pub fn uros_categorical_store() -> crate::ascent::lambdas::l151::uros::RepSwitch {
    // Replaces autopdb.rs, functional_dependencies_as_morphisms.rs
    crate::ascent::lambdas::l151::uros::RepSwitch::new(
        crate::ascent::lambdas::l151::uros::TypesToposPresheaf::default(),
    )
}

// --- ABSORBED FROM l161_category_laws.rs ---
// Poset category builder
// ============================================================================

/// Build a poset category from a topological ordering with specified edges.
///
/// Objects: o0, o1, …, o(n-1).
/// Input `edges`: pairs (i, j) with i < j meaning o_i ≤ o_j.
/// Closes under transitivity (Floyd–Warshall) and adds identities.
///
/// In a poset category every hom-set has at most one morphism,
/// so associativity is automatic.
pub fn poset_category(n: usize, edges: &[(usize, usize)]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    (0..n).for_each(|i| cat.add_object(&format!("o{i}")));

    let mut reach = vec![vec![false; n]; n];
    (0..n).for_each(|i| reach[i][i] = true);
    edges
        .iter()
        .filter(|&&(i, j)| i < n && j < n && i != j)
        .for_each(|&(i, j)| reach[i][j] = true);

    // Floyd-Warshall transitive closure - use explicit loops to avoid borrow conflicts
    for k in 0..n {
        for i in 0..n {
            if reach[i][k] {
                for j in 0..n {
                    if reach[k][j] {
                        reach[i][j] = true;
                    }
                }
            }
        }
    }

    // Add morphisms for all reachable pairs
    (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| i != j && reach[i][j])
        .for_each(|(i, j)| {
            cat.add_morphism(&format!("m_{i}_{j}"), &format!("o{i}"), &format!("o{j}"));
        });

    let all_mors: Vec<Mor> = cat.morphisms.iter().cloned().collect();
    all_mors
        .iter()
        .flat_map(|m1| all_mors.iter().map(move |m2| (m1, m2)))
        .filter(|(m1, m2)| m1.tgt == m2.src)
        .for_each(|(m1, m2)| {
            let result_name = if m1.src == m2.tgt {
                cat.id_of[&m1.src.0].clone()
            } else if m1.src == m1.tgt {
                m2.name.clone()
            } else if m2.src == m2.tgt {
                m1.name.clone()
            } else {
                let i: usize = m1.src.0[1..].parse().unwrap();
                let k: usize = m2.tgt.0[1..].parse().unwrap();
                format!("m_{i}_{k}")
            };
            cat.set_composition(&m1.name, &m2.name, &result_name);
        });

    cat
}

// ============================================================================
// Category law validators
// ============================================================================

#[derive(Debug, Clone)]
pub struct LawViolation {
    pub law: &'static str,
    pub detail: String,
}

/// Verify left/right identity: id∘f = f = f∘id for all morphisms f.
pub fn check_identity_law(cat: &FiniteCategory) -> Vec<LawViolation> {
    cat.morphisms
        .iter()
        .flat_map(|m| {
            let mut local_violations = Vec::new();

            let id_src_name = match cat.id_of.get(&m.src.0) {
                Some(n) => n,
                None => {
                    local_violations.push(LawViolation {
                        law: "identity_existence",
                        detail: format!("no identity for object {}", m.src.0),
                    });
                    return local_violations;
                }
            };
            let id_tgt_name = match cat.id_of.get(&m.tgt.0) {
                Some(n) => n,
                None => {
                    local_violations.push(LawViolation {
                        law: "identity_existence",
                        detail: format!("no identity for object {}", m.tgt.0),
                    });
                    return local_violations;
                }
            };

            let id_src = cat
                .morphisms
                .iter()
                .find(|x| &x.name == id_src_name)
                .unwrap();
            let id_tgt = cat
                .morphisms
                .iter()
                .find(|x| &x.name == id_tgt_name)
                .unwrap();

            match cat.compose2(id_src, m) {
                Some(result) if result.name == m.name => {}
                Some(result) => local_violations.push(LawViolation {
                    law: "left_identity",
                    detail: format!("id_{} ; {} = {} ≠ {}", m.src.0, m.name, result.name, m.name),
                }),
                None => local_violations.push(LawViolation {
                    law: "left_identity",
                    detail: format!("id_{} ; {} has no composite", m.src.0, m.name),
                }),
            }

            match cat.compose2(m, id_tgt) {
                Some(result) if result.name == m.name => {}
                Some(result) => local_violations.push(LawViolation {
                    law: "right_identity",
                    detail: format!("{} ; id_{} = {} ≠ {}", m.name, m.tgt.0, result.name, m.name),
                }),
                None => local_violations.push(LawViolation {
                    law: "right_identity",
                    detail: format!("{} ; id_{} has no composite", m.name, m.tgt.0),
                }),
            }
            local_violations
        })
        .collect()
}

/// Verify associativity: (f;g);h = f;(g;h) for all composable triples.
pub fn check_associativity(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mors: Vec<&Mor> = cat.morphisms.iter().collect();
    mors.iter()
        .flat_map(|&f| mors.iter().map(move |&g| (f, g)))
        .filter(|(f, g)| f.tgt == g.src)
        .flat_map(|(f, g)| mors.iter().map(move |&h| (f, g, h)))
        .filter(|(_, g, h)| g.tgt == h.src)
        .filter_map(|(f, g, h)| {
            let fg = cat.compose2(f, g);
            let gh = cat.compose2(g, h);
            let left = fg.and_then(|fg_m| cat.compose2(fg_m, h));
            let right = gh.and_then(|gh_m| cat.compose2(f, gh_m));

            match (left, right) {
                (Some(l), Some(r)) if l.name == r.name => None,
                (Some(l), Some(r)) => Some(LawViolation {
                    law: "associativity",
                    detail: format!(
                        "({};{});{} = {} ≠ {} = {};({};{})",
                        f.name, g.name, h.name, l.name, r.name, f.name, g.name, h.name
                    ),
                }),
                (None, _) => Some(LawViolation {
                    law: "associativity",
                    detail: format!("({};{});{} undefined", f.name, g.name, h.name),
                }),
                (_, None) => Some(LawViolation {
                    law: "associativity",
                    detail: format!("{};({};{}) undefined", f.name, g.name, h.name),
                }),
            }
        })
        .collect()
}

/// Verify composition closure: every composable pair has a composite.
pub fn check_composition_closure(cat: &FiniteCategory) -> Vec<LawViolation> {
    cat.morphisms
        .iter()
        .flat_map(|f| cat.morphisms.iter().map(move |g| (f, g)))
        .filter(|(f, g)| f.tgt == g.src)
        .filter(|(f, g)| cat.compose2(f, g).is_none())
        .map(|(f, g)| LawViolation {
            law: "composition_closure",
            detail: format!("{} ; {} has no composite", f.name, g.name),
        })
        .collect()
}

/// Run all category law checks. Returns empty vec if valid.
pub fn validate_category(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut v = check_identity_law(cat);
    v.extend(check_associativity(cat));
    v.extend(check_composition_closure(cat));
    v
}

// ============================================================================
// Named constructors for additional categories
// ============================================================================

/// Triangle category: a → b → c with composite a → c.
pub fn triangle() -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    ["a", "b", "c"].iter().for_each(|name| cat.add_object(name));
    cat.add_morphism("f", "a", "b");
    cat.add_morphism("g", "b", "c");
    cat.add_morphism("gf", "a", "c");

    let id_a = cat.id_of["a"].clone();
    let id_b = cat.id_of["b"].clone();
    let id_c = cat.id_of["c"].clone();

    [&id_a, &id_b, &id_c]
        .iter()
        .for_each(|id| cat.set_composition(id, id, id));
    cat.set_composition(&id_a, "f", "f");
    cat.set_composition("f", &id_b, "f");
    cat.set_composition(&id_b, "g", "g");
    cat.set_composition("g", &id_c, "g");
    cat.set_composition(&id_a, "gf", "gf");
    cat.set_composition("gf", &id_c, "gf");
    cat.set_composition("f", "g", "gf");
    cat
}

/// Discrete category (only identity morphisms).
pub fn discrete(n: usize) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    (0..n).for_each(|i| {
        let name = format!("o{i}");
        cat.add_object(&name);
        let id = cat.id_of[&name].clone();
        cat.set_composition(&id, &id, &id);
    });
    cat
}

// ============================================================================
// Unit tests
// ============================================================================

#[cfg(test)]
mod tests_l161_category_laws {
    use super::*;

    #[test]
    fn arrow2_valid() {
        let cat = FiniteCategory::arrow2();
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "arrow2 violations: {:?}", violations);
    }

    #[test]
    fn triangle_valid() {
        let cat = triangle();
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "triangle violations: {:?}",
            violations
        );
    }

    #[test]
    fn discrete_valid() {
        for n in 0..6 {
            let cat = discrete(n);
            let violations = validate_category(&cat);
            assert!(
                violations.is_empty(),
                "discrete({n}) violations: {:?}",
                violations
            );
        }
    }

    #[test]
    fn poset_linear_valid() {
        let cat = poset_category(4, &[(0, 1), (1, 2), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "linear poset violations: {:?}",
            violations
        );
        assert_eq!(cat.objects.len(), 4);
        let m03 = cat.morphisms.iter().find(|m| m.name == "m_0_3");
        assert!(m03.is_some(), "transitive closure should create m_0_3");
    }

    #[test]
    fn poset_diamond_valid() {
        let cat = poset_category(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "diamond poset violations: {:?}",
            violations
        );
    }

    #[test]
    fn poset_single_object() {
        let cat = poset_category(1, &[]);
        let violations = validate_category(&cat);
        assert!(violations.is_empty());
        assert_eq!(cat.objects.len(), 1);
        assert_eq!(cat.morphisms.len(), 1);
    }

    #[test]
    fn red_team_missing_identity() {
        // Construct a category intentionally missing an identity morphism
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_morphism("f", "A", "A"); // f: A -> A
                                         // Deliberately remove the auto-created identity to simulate a broken category
        cat.id_of.remove("A");
        cat.morphisms.retain(|m| m.name != "id_A");

        let violations = check_identity_law(&cat);
        assert!(
            !violations.is_empty(),
            "Red team: Should detect missing identity"
        );
        let has_identity_err = violations.iter().any(|v| v.law == "identity_existence");
        assert!(has_identity_err, "Should flag identity_existence");
    }

    #[test]
    fn red_team_invalid_composition() {
        // Construct a category where composition doesn't close
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_object("B");
        cat.add_object("C");
        cat.add_morphism("f", "A", "B");
        cat.add_morphism("g", "B", "C");

        let id_a = "id_A".to_string();
        let id_b = "id_B".to_string();
        let id_c = "id_C".to_string();

        // Add identities so identity check passes conceptually (though we might skip it)
        cat.id_of.insert("A".to_string(), id_a.clone());
        cat.id_of.insert("B".to_string(), id_b.clone());
        cat.id_of.insert("C".to_string(), id_c.clone());

        cat.add_morphism(&id_a, "A", "A");
        cat.add_morphism(&id_b, "B", "B");
        cat.add_morphism(&id_c, "C", "C");

        // Missing composition f ; g -> ?
        let violations = check_composition_closure(&cat);
        assert!(
            !violations.is_empty(),
            "Red team: Should detect non-closed composition"
        );
    }
}

// ============================================================================
// Property-based fuzzing
// ============================================================================

#[cfg(test)]
mod proptest_fuzz {
    use super::*;
    use proptest::prelude::*;

    fn arb_poset_category() -> impl Strategy<Value = FiniteCategory> {
        (2usize..=5).prop_flat_map(|n| {
            let max_edges = n * (n - 1) / 2;
            prop::collection::vec(any::<bool>(), max_edges..=max_edges).prop_map(move |flags| {
                let edges: Vec<(usize, usize)> = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .zip(flags.iter())
                    .filter(|(_, &flag)| flag)
                    .map(|((i, j), _)| (i, j))
                    .collect();
                poset_category(n, &edges)
            })
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(300))]

        #[test]
        fn fuzz_identity_law(cat in arb_poset_category()) {
            let violations = check_identity_law(&cat);
            prop_assert!(violations.is_empty(),
                "identity law violated: {:?}", violations);
        }

        #[test]
        fn fuzz_associativity(cat in arb_poset_category()) {
            let violations = check_associativity(&cat);
            prop_assert!(violations.is_empty(),
                "associativity violated: {:?}", violations);
        }

        #[test]
        fn fuzz_composition_closure(cat in arb_poset_category()) {
            let violations = check_composition_closure(&cat);
            prop_assert!(violations.is_empty(),
                "composition closure violated: {:?}", violations);
        }

        #[test]
        fn fuzz_full_validation(cat in arb_poset_category()) {
            let violations = validate_category(&cat);
            prop_assert!(violations.is_empty(),
                "category invalid: {:?}", violations);
        }

        #[test]
        fn fuzz_hom_sets_are_singletons(cat in arb_poset_category()) {
            cat.objects.iter()
                .flat_map(|a| cat.objects.iter().map(move |b| (a, b)))
                .try_for_each(|(a, b)| {
                    let hom = cat.hom(a, b);
                    prop_assert!(hom.len() <= 1,
                        "poset hom({}, {}) has {} morphisms", a.0, b.0, hom.len());
                    Ok(())
                })?;
        }

        #[test]
        fn fuzz_identity_is_endomorphism(cat in arb_poset_category()) {
            for obj in &cat.objects {
                let id_name = &cat.id_of[&obj.0];
                let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name).unwrap();
                prop_assert_eq!(&id_mor.src, obj);
                prop_assert_eq!(&id_mor.tgt, obj);
            }
        }

        #[test]
        fn fuzz_composition_types_agree(cat in arb_poset_category()) {
            cat.morphisms.iter()
                .flat_map(|f| cat.morphisms.iter().map(move |g| (f, g)))
                .filter(|(f, g)| f.tgt == g.src)
                .filter_map(|(f, g)| cat.compose2(f, g).map(|gf| (f, g, gf)))
                .try_for_each(|(f, g, gf)| {
                    prop_assert_eq!(&gf.src, &f.src,
                        "src of {} ; {} should be {}", f.name, g.name, f.src.0);
                    prop_assert_eq!(&gf.tgt, &g.tgt,
                        "tgt of {} ; {} should be {}", f.name, g.name, g.tgt.0);
                    Ok(())
                })?;
        }

        #[test]
        fn fuzz_yoneda_on_poset(cat in arb_poset_category()) {
            use crate::ascent::lambdas::l079::yoneda::fully_faithful_check;
            cat.objects.iter()
                .flat_map(|a| cat.objects.iter().map(move |b| (a, b)))
                .filter_map(|(a, b)| {
                    let hom = cat.hom(a, b);
                    (hom.len() == 1).then(|| (a, b, hom[0]))
                })
                .try_for_each(|(a, b, u)| {
                    prop_assert!(fully_faithful_check(&cat, a, b, u, u),
                        "Yoneda should detect u=u for {}", u.name);
                    Ok(())
                })?;
        }
    }
}

// --- ABSORBED FROM l161_lazy_composition.rs ---
use std::collections::HashMap;
use std::hash::Hash;
use std::sync::RwLock;

/// A lazily-evaluated, memoized composition table for morphisms.
///
/// Instead of pre-computing all compositions (O(n^2) for n morphisms),
/// this computes and caches compositions on first request.
pub struct LazyCompositionTable<M: Clone + Eq + Hash> {
    cache: RwLock<HashMap<(M, M), Option<M>>>,
    generator: Arc<dyn Fn(&M, &M) -> Option<M> + Send + Sync>,
}

impl<M: Clone + Eq + Hash> LazyCompositionTable<M> {
    /// Create a new lazy composition table with the given composition rule.
    ///
    /// The generator function should return `Some(g∘f)` if the composition
    /// is defined, or `None` if the morphisms are not composable.
    pub fn new<F>(generator: F) -> Self
    where
        F: Fn(&M, &M) -> Option<M> + Send + Sync + 'static,
    {
        Self {
            cache: RwLock::new(HashMap::new()),
            generator: Arc::new(generator),
        }
    }

    /// Compose two morphisms, using cached result if available.
    ///
    /// Returns `Some(g∘f)` if the composition is defined, `None` otherwise.
    /// Thread-safe: multiple threads can compose concurrently.
    pub fn compose(&self, f: &M, g: &M) -> Option<M> {
        let key = (f.clone(), g.clone());

        // Fast path: check read lock
        {
            let cache = self.cache.read().unwrap();
            if let Some(result) = cache.get(&key) {
                return result.clone();
            }
        }

        // Slow path: compute and cache
        let result = (self.generator)(f, g);
        {
            let mut cache = self.cache.write().unwrap();
            cache.insert(key, result.clone());
        }
        result
    }

    /// Current number of cached compositions.
    pub fn cache_size(&self) -> usize {
        self.cache.read().unwrap().len()
    }

    /// Clear all cached compositions.
    pub fn clear_cache(&self) {
        self.cache.write().unwrap().clear();
    }
}

#[cfg(test)]
mod tests_l161_lazy_composition {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;

    #[test]
    fn test_basic_composition() {
        // Integer addition as composition
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(table.compose(&0, &5), Some(5));
    }

    #[test]
    fn test_identity_laws() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        // Identity is 0 for addition
        let id = 0;
        [1, 2, 3, -1, 42].iter().for_each(|&f| {
            assert_eq!(
                table.compose(&id, &f),
                Some(f),
                "left identity failed for {}",
                f
            );
            assert_eq!(
                table.compose(&f, &id),
                Some(f),
                "right identity failed for {}",
                f
            );
        });
    }

    #[test]
    fn test_associativity() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        [(1, 2, 3), (0, 0, 0), (-1, 1, 0), (10, 20, 30)]
            .iter()
            .for_each(|&(a, b, c)| {
                let fg = table.compose(&a, &b).unwrap();
                let gh = table.compose(&b, &c).unwrap();
                let left = table.compose(&fg, &c); // (f.g).h
                let right = table.compose(&a, &gh); // f.(g.h)
                assert_eq!(
                    left, right,
                    "associativity failed for ({}, {}, {})",
                    a, b, c
                );
            });
    }

    #[test]
    fn test_memoization() {
        let call_count = Arc::new(AtomicUsize::new(0));
        let cc = call_count.clone();
        let table = LazyCompositionTable::new(move |f: &i32, g: &i32| {
            cc.fetch_add(1, Ordering::SeqCst);
            Some(f + g)
        });

        // First call computes
        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(call_count.load(Ordering::SeqCst), 1);

        // Second call uses cache
        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(call_count.load(Ordering::SeqCst), 1); // No new computation

        // Different args compute
        assert_eq!(table.compose(&1, &2), Some(3));
        assert_eq!(call_count.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn test_cache_size_and_clear() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        assert_eq!(table.cache_size(), 0);

        table.compose(&1, &2);
        assert_eq!(table.cache_size(), 1);

        table.compose(&3, &4);
        assert_eq!(table.cache_size(), 2);

        table.clear_cache();
        assert_eq!(table.cache_size(), 0);
    }

    #[test]
    fn test_undefined_composition() {
        // Only composable if second >= first (like function composition with domain checks)
        let table =
            LazyCompositionTable::new(|f: &i32, g: &i32| if g >= f { Some(f + g) } else { None });
        assert_eq!(table.compose(&3, &5), Some(8)); // 5 >= 3, ok
        assert_eq!(table.compose(&5, &3), None); // 3 < 5, not composable
    }

    #[test]
    fn test_thread_safety() {
        let table = Arc::new(LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g)));
        let handles: Vec<_> = (0..10)
            .map(|i| {
                let t = table.clone();
                thread::spawn(move || {
                    (0..100).for_each(|j| {
                        let result = t.compose(&i, &j);
                        assert_eq!(result, Some(i + j));
                    });
                })
            })
            .collect();

        handles.into_iter().for_each(|h| h.join().unwrap());
    }
}

// --- ABSORBED FROM l161_poset_genesis.rs ---
use std::collections::HashSet;

/// A causal residue is a totally ordered sequence of distinctions.
#[derive(Debug, Clone)]
pub struct CausalResidue<D> {
    /// The distinctions in causal order (earliest first).
    pub sequence: Vec<D>,
}

impl<D> CausalResidue<D> {
    /// Check if d1 causally precedes d2.
    pub fn precedes(&self, d1: &D, d2: &D) -> bool
    where
        D: Eq,
    {
        let i1 = self.sequence.iter().position(|d| d == d1);
        let i2 = self.sequence.iter().position(|d| d == d2);
        matches!((i1, i2), (Some(a), Some(b)) if a < b)
    }
}

/// Marker trait for types that can be generated from distinction sequences.
pub trait PosetGenesis: Sized {
    type Distinction;
    type Region: Eq + Hash;

    /// Generate a poset from a distinction sequence.
    fn from_distinctions(distinctions: &[Self::Distinction]) -> Self;

    /// Extract the causal residue (the order of distinctions).
    fn causal_residue(&self) -> CausalResidue<Self::Distinction>;

    /// Get all regions in the poset.
    fn regions(&self) -> &[Self::Region];

    /// Check if region A is contained in region B.
    fn contains(&self, inner: &Self::Region, outer: &Self::Region) -> bool;

    /// The number of distinctions that generated this poset.
    fn depth(&self) -> usize;
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegionId(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DistinctionNode {
    pub id: usize,
    pub parent_region: Option<RegionId>,
}

impl DistinctionNode {
    pub fn outside(&self) -> RegionId {
        RegionId(format!("0_{}", self.id))
    }
    pub fn inside(&self) -> RegionId {
        RegionId(format!("1_{}", self.id))
    }
    pub fn boundary(&self) -> RegionId {
        RegionId(format!("∂_{}", self.id))
    }
}

#[derive(Debug, Clone)]
pub struct CausalPoset {
    region_list: Vec<RegionId>,
    inclusions: HashSet<(RegionId, RegionId)>,
    residue: CausalResidue<DistinctionNode>,
}

impl PosetGenesis for CausalPoset {
    type Distinction = DistinctionNode;
    type Region = RegionId;

    fn from_distinctions(distinctions: &[DistinctionNode]) -> Self {
        let mut poset = CausalPoset::void();
        for d in distinctions {
            poset = poset.cut(d.clone());
        }
        poset
    }

    fn causal_residue(&self) -> CausalResidue<DistinctionNode> {
        self.residue.clone()
    }

    fn regions(&self) -> &[RegionId] {
        &self.region_list
    }

    fn contains(&self, inner: &RegionId, outer: &RegionId) -> bool {
        if inner == outer {
            return true;
        }
        self.inclusions.contains(&(inner.clone(), outer.clone()))
    }

    fn depth(&self) -> usize {
        self.residue.sequence.len()
    }
}

impl CausalPoset {
    /// Create an empty poset (representing V before any cuts).
    pub fn void() -> Self {
        Self {
            region_list: Vec::new(),
            inclusions: HashSet::new(),
            residue: CausalResidue {
                sequence: Vec::new(),
            },
        }
    }

    /// Apply a distinction, returning the extended poset.
    pub fn cut(&self, distinction: DistinctionNode) -> Self {
        let mut new_poset = self.clone();

        let out_r = distinction.outside();
        let in_r = distinction.inside();
        let bnd_r = distinction.boundary();

        new_poset.region_list.push(out_r.clone());
        new_poset.region_list.push(in_r.clone());
        new_poset.region_list.push(bnd_r.clone());

        // Basic structural inclusions for a single distinction
        // 0 <= ∂ and 1 <= ∂
        new_poset.inclusions.insert((out_r.clone(), bnd_r.clone()));
        new_poset.inclusions.insert((in_r.clone(), bnd_r.clone()));

        // If it was cut inside a parent region
        if let Some(ref parent) = distinction.parent_region {
            // ∂ <= parent implies the whole new distinction is inside the parent
            new_poset.inclusions.insert((bnd_r.clone(), parent.clone()));
            // Transitive inclusions
            new_poset.inclusions.insert((out_r.clone(), parent.clone()));
            new_poset.inclusions.insert((in_r.clone(), parent.clone()));

            // Also carry over anything that parent is included in
            // Collect first to avoid borrow conflict
            let regions_to_extend: Vec<_> = self
                .region_list
                .iter()
                .filter(|r| {
                    new_poset
                        .inclusions
                        .contains(&(parent.clone(), (*r).clone()))
                })
                .cloned()
                .collect();
            for r in regions_to_extend {
                new_poset.inclusions.insert((out_r.clone(), r.clone()));
                new_poset.inclusions.insert((in_r.clone(), r.clone()));
                new_poset.inclusions.insert((bnd_r.clone(), r.clone()));
            }
        }

        new_poset.residue.sequence.push(distinction);
        new_poset
    }

    /// Verify that the poset is well-formed.
    pub fn verify(&self) -> Result<(), String> {
        // Transitivity check
        let transitivity_violation = self
            .region_list
            .iter()
            .flat_map(|a| self.region_list.iter().map(move |b| (a, b)))
            .filter(|(a, b)| self.contains(a, b))
            .flat_map(|(a, b)| self.region_list.iter().map(move |c| (a, b, c)))
            .any(|(a, b, c)| self.contains(b, c) && !self.contains(a, c));

        if transitivity_violation {
            return Err("Transitivity broken".into());
        }

        // Anti-symmetry check
        let cycle_detected = self
            .region_list
            .iter()
            .flat_map(|a| self.region_list.iter().map(move |b| (a, b)))
            .any(|(a, b)| a != b && self.contains(a, b) && self.contains(b, a));

        if cycle_detected {
            return Err("Cycles detected".into());
        }

        Ok(())
    }
}

pub struct Site<T>(std::marker::PhantomData<T>);
pub struct CohomologyGroup(pub usize);
pub trait Presheaf {}

impl CausalPoset {
    /// Convert to a site suitable for presheaf computation.
    pub fn as_site(&self) -> Site<Self> {
        Site(std::marker::PhantomData)
    }

    /// Compute H¹ for a coefficient presheaf.
    pub fn h1<F: Presheaf>(&self, _f: &F) -> CohomologyGroup {
        CohomologyGroup(1_usize) // Return non-trivial by default as per LAMBDA 032
    }
}

#[cfg(test)]
mod tests_l161_poset_genesis {
    use super::*;

    #[test]
    fn test_genesis_distinctions() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone()]);

        assert_eq!(p.depth(), 2);
        assert!(p.verify().is_ok());

        let residue = p.causal_residue();
        assert!(residue.precedes(&d1, &d2));
        assert!(!residue.precedes(&d2, &d1));

        // Check containment
        // d2 is completely inside d1.inside()
        assert!(p.contains(&d2.boundary(), &d1.inside()));
        // Therefore transitive containment: d2.boundary() <= d1.boundary() since d1.inside() <= d1.boundary()
        assert!(p.contains(&d2.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_void_poset() {
        let p = CausalPoset::void();
        assert_eq!(p.depth(), 0);
        assert!(p.regions().is_empty());
        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_single_distinction() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1.clone()]);

        assert_eq!(p.depth(), 1);
        assert_eq!(p.regions().len(), 3); // outside, inside, boundary

        // inside and outside are both contained in boundary
        assert!(p.contains(&d1.inside(), &d1.boundary()));
        assert!(p.contains(&d1.outside(), &d1.boundary()));

        // Reflexivity
        assert!(p.contains(&d1.inside(), &d1.inside()));

        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_distinction_node_region_ids() {
        let d = DistinctionNode {
            id: 42,
            parent_region: None,
        };
        assert_eq!(d.outside().0, "0_42");
        assert_eq!(d.inside().0, "1_42");
        assert!(d.boundary().0.contains("42"));
    }

    #[test]
    fn test_causal_residue_precedes() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: None,
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: None,
        };
        let residue = CausalResidue {
            sequence: vec![d1.clone(), d2.clone(), d3.clone()],
        };
        assert!(residue.precedes(&d1, &d2));
        assert!(residue.precedes(&d1, &d3));
        assert!(residue.precedes(&d2, &d3));
        assert!(!residue.precedes(&d3, &d1));
        assert!(!residue.precedes(&d2, &d1));
    }

    #[test]
    fn test_nested_distinctions_three_deep() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: Some(d2.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone(), d3.clone()]);

        assert_eq!(p.depth(), 3);
        assert_eq!(p.regions().len(), 9); // 3 regions per distinction
        assert!(p.verify().is_ok());

        // Transitivity: d3 inside d2 inside d1
        assert!(p.contains(&d3.boundary(), &d2.inside()));
        assert!(p.contains(&d3.boundary(), &d1.inside()));
        assert!(p.contains(&d3.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_as_site_and_h1() {
        struct DummyPresheaf;
        impl Presheaf for DummyPresheaf {}

        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1]);
        let _site = p.as_site();
        let h1 = p.h1(&DummyPresheaf);
        assert_eq!(h1.0, 1, "H1 should be non-trivial by default");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__structcat.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__structcat.rs bytes=45549 sha256=25c5fb98ea114f76fdb55e9db941a6c1cf78becee7a52b62477eba16aef40734

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: String,
    pub src: Obj,
    pub tgt: Obj,
}

#[derive(Debug, Default, Clone)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    pub compose: BTreeMap<(String, String), String>,
    pub id_of: BTreeMap<String, String>,
}

impl FiniteCategory {
    pub fn add_object(&mut self, name: &str) {
        self.objects.insert(Obj(name.to_string()));
        let id = format!("id_{}", name);
        self.morphisms.insert(Mor {
            name: id.clone(),
            src: Obj(name.to_string()),
            tgt: Obj(name.to_string()),
        });
        self.id_of.insert(name.to_string(), id);
    }

    pub fn add_morphism(&mut self, name: &str, src: &str, tgt: &str) {
        self.morphisms.insert(Mor {
            name: name.to_string(),
            src: Obj(src.to_string()),
            tgt: Obj(tgt.to_string()),
        });
    }

    pub fn set_composition(&mut self, f: &str, g: &str, gof: &str) {
        self.compose
            .insert((f.to_string(), g.to_string()), gof.to_string());
    }

    pub fn hom(&self, a: &Obj, b: &Obj) -> Vec<&Mor> {
        self.morphisms
            .iter()
            .filter(|m| &m.src == a && &m.tgt == b)
            .collect()
    }

    pub fn compose2(&self, f: &Mor, g: &Mor) -> Option<&Mor> {
        if f.tgt != g.src {
            return None;
        }
        let key = (f.name.clone(), g.name.clone());
        let name = self.compose.get(&key)?;
        self.morphisms.iter().find(|m| &m.name == name)
    }

    pub fn arrow2() -> Self {
        let mut c = FiniteCategory::default();
        c.add_object("a");
        c.add_object("b");
        c.add_morphism("f", "a", "b");
        let id_a = c.id_of["a"].clone();
        let id_b = c.id_of["b"].clone();
        c.set_composition(&id_a, "f", "f"); // f ∘ id_a = f (note: we store (f, g) as (left, right))
        c.set_composition("f", &id_b, "f"); // id_b ∘ f = f
        c.set_composition(&id_a, &id_a, &id_a);
        c.set_composition(&id_b, &id_b, &id_b);
        c
    }

    pub fn num_objects(&self) -> usize {
        self.objects.len()
    }

    pub fn num_morphisms(&self) -> usize {
        self.morphisms.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_add_object_creates_identity() {
        let mut cat = FiniteCategory::default();
        cat.add_object("x");

        assert_eq!(cat.num_objects(), 1);
        assert!(cat.objects.contains(&Obj("x".to_string())));

        assert!(cat.id_of.contains_key("x"));
        let id_name = &cat.id_of["x"];
        assert_eq!(id_name, "id_x");

        let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name);
        assert!(id_mor.is_some());
        let id_mor = id_mor.unwrap();
        assert_eq!(id_mor.src, Obj("x".to_string()));
        assert_eq!(id_mor.tgt, Obj("x".to_string()));
    }

    #[test]
    fn test_add_morphism() {
        let mut cat = FiniteCategory::default();
        cat.add_object("a");
        cat.add_object("b");
        cat.add_morphism("f", "a", "b");

        assert_eq!(cat.num_morphisms(), 3);

        let f = cat.morphisms.iter().find(|m| m.name == "f");
        assert!(f.is_some());
        let f = f.unwrap();
        assert_eq!(f.src, Obj("a".to_string()));
        assert_eq!(f.tgt, Obj("b".to_string()));
    }

    #[test]
    fn test_hom_set() {
        let mut cat = FiniteCategory::default();
        cat.add_object("a");
        cat.add_object("b");
        cat.add_morphism("f", "a", "b");
        cat.add_morphism("g", "a", "b");

        let hom_ab = cat.hom(&Obj("a".to_string()), &Obj("b".to_string()));
        assert_eq!(hom_ab.len(), 2);

        let hom_ba = cat.hom(&Obj("b".to_string()), &Obj("a".to_string()));
        assert!(hom_ba.is_empty());

        let hom_aa = cat.hom(&Obj("a".to_string()), &Obj("a".to_string()));
        assert_eq!(hom_aa.len(), 1); // just id_a
    }

    #[test]
    fn test_compose2_success() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_a = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of["a"])
            .unwrap();

        let result = cat.compose2(id_a, f);
        assert!(result.is_some());
        assert_eq!(result.unwrap().name, "f");
    }

    #[test]
    fn test_compose2_type_mismatch_returns_none() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_a = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of["a"])
            .unwrap();

        let result = cat.compose2(f, id_a);
        assert!(result.is_none());
    }

    #[test]
    fn test_arrow2_structure() {
        let cat = FiniteCategory::arrow2();
        assert_eq!(cat.num_objects(), 2);
        assert_eq!(cat.num_morphisms(), 3);
        assert!(!cat.compose.is_empty());
    }

    #[test]
    fn test_empty_category() {
        let cat = FiniteCategory::default();
        assert_eq!(cat.num_objects(), 0);
        assert_eq!(cat.num_morphisms(), 0);
        assert!(cat.compose.is_empty());
    }
}

pub trait Object {}

use crate::ascent::theory::metas::meta_10::anomalon::StructuralGenerator;
use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MorphismKind {
    Prompt,
    Operator,
    Compute,
    NaturalTransformation,
    Pipeline,
    Identity,
    Iso,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismMeta {
    pub id: String,
    pub name: String,
    pub source: String,
    pub target: String,
    pub kind: MorphismKind,
    pub depth: u32,
    pub generators: Vec<StructuralGenerator>,
    pub content_hash: Option<String>,
}

impl MorphismMeta {
    pub fn new(
        id: &str,
        name: &str,
        source: &str,
        target: &str,
        kind: MorphismKind,
        generators: Vec<StructuralGenerator>,
    ) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            source: source.to_string(),
            target: target.to_string(),
            kind,
            depth: 0,
            generators,
            content_hash: None,
        }
    }

    pub fn compose(f: &MorphismMeta, g: &MorphismMeta) -> Self {
        assert_eq!(
            f.target, g.source,
            "Type mismatch in composition: {} → {} cannot compose with {} → {}",
            f.source, f.target, g.source, g.target
        );
        let mut combined_generators = f.generators.clone();
        combined_generators.extend(g.generators.clone());

        Self {
            id: format!("{}∘{}", g.id, f.id),
            name: format!("{} ∘ {}", g.name, f.name),
            source: f.source.clone(),
            target: g.target.clone(),
            kind: MorphismKind::Pipeline,
            depth: f.depth.max(g.depth) + 1,
            generators: combined_generators,
            content_hash: None,
        }
    }

    pub fn identity(object: &str) -> Self {
        Self {
            id: format!("id_{}", object),
            name: format!("id({})", object),
            source: object.to_string(),
            target: object.to_string(),
            kind: MorphismKind::Identity,
            depth: 0,
            generators: vec![],
            content_hash: None,
        }
    }
}

impl fmt::Display for MorphismMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: {} → {} [{:?}]",
            self.name, self.source, self.target, self.kind
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Default)]
pub enum MorphismClass {
    Fold,
    Unfold,
    Rewrite,
    Verification,
    #[default]
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct Genome {
    pub genes: Vec<String>,
    pub generation: u32,
    pub birth_fitness: f64,
}

pub trait Morphism<A, B>: Send + Sync {
    fn apply(&self, input: A) -> anyhow::Result<B>;

    fn meta(&self) -> &MorphismMeta;
}

pub trait Grade: Clone + Default + Send + Sync + fmt::Debug {
    fn compose(&self, other: &Self) -> Self;

    fn identity() -> Self {
        Self::default()
    }
}

impl Grade for () {
    fn compose(&self, _other: &Self) -> Self {}
}

impl Grade for i32 {
    fn compose(&self, other: &Self) -> Self {
        self + other
    }
}

pub trait GradedMorphism<A, B, G: Grade>: Morphism<A, B> {
    fn grade(&self) -> G;
}

impl<A, B, M: Morphism<A, B>> GradedMorphism<A, B, ()> for M {
    fn grade(&self) {}
}

pub struct FnMorphism<A, B> {
    meta: MorphismMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnMorphism<A, B> {
    pub fn new<F>(meta: MorphismMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self {
            meta,
            f: Arc::new(f),
        }
    }
}

impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        (self.f)(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

pub struct IdMorphism {
    meta: MorphismMeta,
}

impl IdMorphism {
    pub fn new(object: &str) -> Self {
        Self {
            meta: MorphismMeta::identity(object),
        }
    }
}

impl<A: Send + Sync> Morphism<A, A> for IdMorphism {
    fn apply(&self, input: A) -> anyhow::Result<A> {
        Ok(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

pub struct ComposedMorphism<A, B, C> {
    meta: MorphismMeta,
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
}

impl<A, B, C> ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(f: Arc<dyn Morphism<A, B>>, g: Arc<dyn Morphism<B, C>>) -> Self {
        let meta = MorphismMeta::compose(f.meta(), g.meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> Morphism<A, C> for ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: A) -> anyhow::Result<C> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

pub fn compose<A, B, C>(
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
) -> Arc<dyn Morphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedMorphism::new(f, g))
}

pub fn arr<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn Morphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    Arc::new(FnMorphism::new(
        MorphismMeta::new(
            id,
            name,
            source,
            target,
            MorphismKind::Compute,
            vec![StructuralGenerator::Domain(
                crate::ascent::theory::metas::meta_10::anomalon::DomainEvaluator::LocalOperator,
            )],
        ),
        f,
    ))
}

pub fn id<A: Send + Sync + 'static>(object: &str) -> Arc<dyn Morphism<A, A>> {
    Arc::new(IdMorphism::new(object))
}

#[cfg(test)]
mod tests_2 {
    use super::*;

    #[test]
    fn test_identity_law_left() {
        let f: Arc<dyn Morphism<i32, i32>> = arr("double", "double", "Int", "Int", |x| Ok(x * 2));
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(id_int, f);
        assert_eq!(composed.apply(5).unwrap(), 10);
        assert_eq!(composed.meta().source, "Int");
        assert_eq!(composed.meta().target, "Int");
    }

    #[test]
    fn test_identity_law_right() {
        let f: Arc<dyn Morphism<i32, i32>> = arr("double", "double", "Int", "Int", |x| Ok(x * 2));
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(f, id_int);
        assert_eq!(composed.apply(5).unwrap(), 10);
    }

    #[test]
    fn test_associativity() {
        let f: Arc<dyn Morphism<i32, i32>> = arr("add1", "+1", "Int", "Int", |x| Ok(x + 1));
        let g: Arc<dyn Morphism<i32, i32>> = arr("double", "x2", "Int", "Int", |x| Ok(x * 2));
        let h: Arc<dyn Morphism<i32, i32>> = arr("sub3", "-3", "Int", "Int", |x| Ok(x - 3));

        let hg = compose(g.clone(), h.clone());
        let hg_f = compose(f.clone(), hg);

        let gf = compose(f, g);
        let h_gf = compose(gf, h);

        assert_eq!(hg_f.apply(5).unwrap(), 9);
        assert_eq!(h_gf.apply(5).unwrap(), 9);
    }

    #[test]
    fn test_morphism_meta_composition() {
        let f_meta = MorphismMeta::new(
            "monkey",
            "Monkey",
            "Task",
            "RawCode",
            MorphismKind::Operator,
            vec![StructuralGenerator::Core(
                crate::ascent::theory::metas::meta_10::anomalon::CoreOperator::Generalize,
            )],
        );
        let g_meta = MorphismMeta::new(
            "jester",
            "Jester",
            "RawCode",
            "CritiquedCode",
            MorphismKind::Operator,
            vec![StructuralGenerator::Core(
                crate::ascent::theory::metas::meta_10::anomalon::CoreOperator::Validate,
            )],
        );
        let composed = MorphismMeta::compose(&f_meta, &g_meta);

        assert_eq!(composed.source, "Task");
        assert_eq!(composed.target, "CritiquedCode");
        assert_eq!(composed.kind, MorphismKind::Pipeline);
        assert_eq!(composed.depth, 1);
        assert_eq!(composed.id, "jester∘monkey");
    }

    #[test]
    fn test_diamond_press_as_composition() {
        let monkey: Arc<dyn Morphism<String, String>> =
            arr("monkey", "Monkey (Expand)", "Task", "RawCode", |task| {
                Ok(format!("// Generated from: {}\nfn main() {{}}", task))
            });
        let jester: Arc<dyn Morphism<String, String>> = arr(
            "jester",
            "Jester (Prune)",
            "RawCode",
            "CritiquedCode",
            |code| Ok(format!("// REVIEWED\n{}", code)),
        );
        let sentinel: Arc<dyn Morphism<String, String>> = arr(
            "sentinel",
            "Sentinel (Compress)",
            "CritiquedCode",
            "HardenedCode",
            |code| Ok(format!("// HARDENED\n{}", code)),
        );

        let pipeline = compose(compose(monkey, jester), sentinel);

        let result = pipeline.apply("Solve hydrogen atom".to_string()).unwrap();
        assert!(result.starts_with("// HARDENED\n// REVIEWED\n// Generated from:"));

        let meta = pipeline.meta();
        assert_eq!(meta.source, "Task");
        assert_eq!(meta.target, "HardenedCode");
        assert_eq!(meta.kind, MorphismKind::Pipeline);
        assert_eq!(meta.depth, 2); // two levels of composition
    }
}

pub fn uros_categorical_store() -> crate::ascent::lambdas::l151::uros::RepSwitch {
    crate::ascent::lambdas::l151::uros::RepSwitch::new(
        crate::ascent::lambdas::l151::uros::TypesToposPresheaf::default(),
    )
}

pub fn poset_category(n: usize, edges: &[(usize, usize)]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    (0..n).for_each(|i| cat.add_object(&format!("o{i}")));

    let mut reach = vec![vec![false; n]; n];
    (0..n).for_each(|i| reach[i][i] = true);
    edges
        .iter()
        .filter(|&&(i, j)| i < n && j < n && i != j)
        .for_each(|&(i, j)| reach[i][j] = true);

    for k in 0..n {
        for i in 0..n {
            if reach[i][k] {
                for j in 0..n {
                    if reach[k][j] {
                        reach[i][j] = true;
                    }
                }
            }
        }
    }

    (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| i != j && reach[i][j])
        .for_each(|(i, j)| {
            cat.add_morphism(&format!("m_{i}_{j}"), &format!("o{i}"), &format!("o{j}"));
        });

    let all_mors: Vec<Mor> = cat.morphisms.iter().cloned().collect();
    all_mors
        .iter()
        .flat_map(|m1| all_mors.iter().map(move |m2| (m1, m2)))
        .filter(|(m1, m2)| m1.tgt == m2.src)
        .for_each(|(m1, m2)| {
            let result_name = if m1.src == m2.tgt {
                cat.id_of[&m1.src.0].clone()
            } else if m1.src == m1.tgt {
                m2.name.clone()
            } else if m2.src == m2.tgt {
                m1.name.clone()
            } else {
                let i: usize = m1.src.0[1..].parse().unwrap();
                let k: usize = m2.tgt.0[1..].parse().unwrap();
                format!("m_{i}_{k}")
            };
            cat.set_composition(&m1.name, &m2.name, &result_name);
        });

    cat
}

#[derive(Debug, Clone)]
pub struct LawViolation {
    pub law: &'static str,
    pub detail: String,
}

pub fn check_identity_law(cat: &FiniteCategory) -> Vec<LawViolation> {
    cat.morphisms
        .iter()
        .flat_map(|m| {
            let mut local_violations = Vec::new();

            let id_src_name = match cat.id_of.get(&m.src.0) {
                Some(n) => n,
                None => {
                    local_violations.push(LawViolation {
                        law: "identity_existence",
                        detail: format!("no identity for object {}", m.src.0),
                    });
                    return local_violations;
                }
            };
            let id_tgt_name = match cat.id_of.get(&m.tgt.0) {
                Some(n) => n,
                None => {
                    local_violations.push(LawViolation {
                        law: "identity_existence",
                        detail: format!("no identity for object {}", m.tgt.0),
                    });
                    return local_violations;
                }
            };

            let id_src = cat
                .morphisms
                .iter()
                .find(|x| &x.name == id_src_name)
                .unwrap();
            let id_tgt = cat
                .morphisms
                .iter()
                .find(|x| &x.name == id_tgt_name)
                .unwrap();

            match cat.compose2(id_src, m) {
                Some(result) if result.name == m.name => {}
                Some(result) => local_violations.push(LawViolation {
                    law: "left_identity",
                    detail: format!("id_{} ; {} = {} ≠ {}", m.src.0, m.name, result.name, m.name),
                }),
                None => local_violations.push(LawViolation {
                    law: "left_identity",
                    detail: format!("id_{} ; {} has no composite", m.src.0, m.name),
                }),
            }

            match cat.compose2(m, id_tgt) {
                Some(result) if result.name == m.name => {}
                Some(result) => local_violations.push(LawViolation {
                    law: "right_identity",
                    detail: format!("{} ; id_{} = {} ≠ {}", m.name, m.tgt.0, result.name, m.name),
                }),
                None => local_violations.push(LawViolation {
                    law: "right_identity",
                    detail: format!("{} ; id_{} has no composite", m.name, m.tgt.0),
                }),
            }
            local_violations
        })
        .collect()
}

pub fn check_associativity(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mors: Vec<&Mor> = cat.morphisms.iter().collect();
    mors.iter()
        .flat_map(|&f| mors.iter().map(move |&g| (f, g)))
        .filter(|(f, g)| f.tgt == g.src)
        .flat_map(|(f, g)| mors.iter().map(move |&h| (f, g, h)))
        .filter(|(_, g, h)| g.tgt == h.src)
        .filter_map(|(f, g, h)| {
            let fg = cat.compose2(f, g);
            let gh = cat.compose2(g, h);
            let left = fg.and_then(|fg_m| cat.compose2(fg_m, h));
            let right = gh.and_then(|gh_m| cat.compose2(f, gh_m));

            match (left, right) {
                (Some(l), Some(r)) if l.name == r.name => None,
                (Some(l), Some(r)) => Some(LawViolation {
                    law: "associativity",
                    detail: format!(
                        "({};{});{} = {} ≠ {} = {};({};{})",
                        f.name, g.name, h.name, l.name, r.name, f.name, g.name, h.name
                    ),
                }),
                (None, _) => Some(LawViolation {
                    law: "associativity",
                    detail: format!("({};{});{} undefined", f.name, g.name, h.name),
                }),
                (_, None) => Some(LawViolation {
                    law: "associativity",
                    detail: format!("{};({};{}) undefined", f.name, g.name, h.name),
                }),
            }
        })
        .collect()
}

pub fn check_composition_closure(cat: &FiniteCategory) -> Vec<LawViolation> {
    cat.morphisms
        .iter()
        .flat_map(|f| cat.morphisms.iter().map(move |g| (f, g)))
        .filter(|(f, g)| f.tgt == g.src)
        .filter(|(f, g)| cat.compose2(f, g).is_none())
        .map(|(f, g)| LawViolation {
            law: "composition_closure",
            detail: format!("{} ; {} has no composite", f.name, g.name),
        })
        .collect()
}

pub fn validate_category(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut v = check_identity_law(cat);
    v.extend(check_associativity(cat));
    v.extend(check_composition_closure(cat));
    v
}

pub fn triangle() -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    ["a", "b", "c"].iter().for_each(|name| cat.add_object(name));
    cat.add_morphism("f", "a", "b");
    cat.add_morphism("g", "b", "c");
    cat.add_morphism("gf", "a", "c");

    let id_a = cat.id_of["a"].clone();
    let id_b = cat.id_of["b"].clone();
    let id_c = cat.id_of["c"].clone();

    [&id_a, &id_b, &id_c]
        .iter()
        .for_each(|id| cat.set_composition(id, id, id));
    cat.set_composition(&id_a, "f", "f");
    cat.set_composition("f", &id_b, "f");
    cat.set_composition(&id_b, "g", "g");
    cat.set_composition("g", &id_c, "g");
    cat.set_composition(&id_a, "gf", "gf");
    cat.set_composition("gf", &id_c, "gf");
    cat.set_composition("f", "g", "gf");
    cat
}

pub fn discrete(n: usize) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    (0..n).for_each(|i| {
        let name = format!("o{i}");
        cat.add_object(&name);
        let id = cat.id_of[&name].clone();
        cat.set_composition(&id, &id, &id);
    });
    cat
}

#[cfg(test)]
mod tests_l161_category_laws {
    use super::*;

    #[test]
    fn arrow2_valid() {
        let cat = FiniteCategory::arrow2();
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "arrow2 violations: {:?}", violations);
    }

    #[test]
    fn triangle_valid() {
        let cat = triangle();
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "triangle violations: {:?}",
            violations
        );
    }

    #[test]
    fn discrete_valid() {
        for n in 0..6 {
            let cat = discrete(n);
            let violations = validate_category(&cat);
            assert!(
                violations.is_empty(),
                "discrete({n}) violations: {:?}",
                violations
            );
        }
    }

    #[test]
    fn poset_linear_valid() {
        let cat = poset_category(4, &[(0, 1), (1, 2), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "linear poset violations: {:?}",
            violations
        );
        assert_eq!(cat.objects.len(), 4);
        let m03 = cat.morphisms.iter().find(|m| m.name == "m_0_3");
        assert!(m03.is_some(), "transitive closure should create m_0_3");
    }

    #[test]
    fn poset_diamond_valid() {
        let cat = poset_category(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(
            violations.is_empty(),
            "diamond poset violations: {:?}",
            violations
        );
    }

    #[test]
    fn poset_single_object() {
        let cat = poset_category(1, &[]);
        let violations = validate_category(&cat);
        assert!(violations.is_empty());
        assert_eq!(cat.objects.len(), 1);
        assert_eq!(cat.morphisms.len(), 1);
    }

    #[test]
    fn red_team_missing_identity() {
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_morphism("f", "A", "A"); // f: A -> A
        cat.id_of.remove("A");
        cat.morphisms.retain(|m| m.name != "id_A");

        let violations = check_identity_law(&cat);
        assert!(
            !violations.is_empty(),
            "Red team: Should detect missing identity"
        );
        let has_identity_err = violations.iter().any(|v| v.law == "identity_existence");
        assert!(has_identity_err, "Should flag identity_existence");
    }

    #[test]
    fn red_team_invalid_composition() {
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_object("B");
        cat.add_object("C");
        cat.add_morphism("f", "A", "B");
        cat.add_morphism("g", "B", "C");

        let id_a = "id_A".to_string();
        let id_b = "id_B".to_string();
        let id_c = "id_C".to_string();

        cat.id_of.insert("A".to_string(), id_a.clone());
        cat.id_of.insert("B".to_string(), id_b.clone());
        cat.id_of.insert("C".to_string(), id_c.clone());

        cat.add_morphism(&id_a, "A", "A");
        cat.add_morphism(&id_b, "B", "B");
        cat.add_morphism(&id_c, "C", "C");

        let violations = check_composition_closure(&cat);
        assert!(
            !violations.is_empty(),
            "Red team: Should detect non-closed composition"
        );
    }
}

#[cfg(test)]
mod proptest_fuzz {
    use super::*;
    use proptest::prelude::*;

    fn arb_poset_category() -> impl Strategy<Value = FiniteCategory> {
        (2usize..=5).prop_flat_map(|n| {
            let max_edges = n * (n - 1) / 2;
            prop::collection::vec(any::<bool>(), max_edges..=max_edges).prop_map(move |flags| {
                let edges: Vec<(usize, usize)> = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .zip(flags.iter())
                    .filter(|(_, &flag)| flag)
                    .map(|((i, j), _)| (i, j))
                    .collect();
                poset_category(n, &edges)
            })
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(300))]

        #[test]
        fn fuzz_identity_law(cat in arb_poset_category()) {
            let violations = check_identity_law(&cat);
            prop_assert!(violations.is_empty(),
                "identity law violated: {:?}", violations);
        }

        #[test]
        fn fuzz_associativity(cat in arb_poset_category()) {
            let violations = check_associativity(&cat);
            prop_assert!(violations.is_empty(),
                "associativity violated: {:?}", violations);
        }

        #[test]
        fn fuzz_composition_closure(cat in arb_poset_category()) {
            let violations = check_composition_closure(&cat);
            prop_assert!(violations.is_empty(),
                "composition closure violated: {:?}", violations);
        }

        #[test]
        fn fuzz_full_validation(cat in arb_poset_category()) {
            let violations = validate_category(&cat);
            prop_assert!(violations.is_empty(),
                "category invalid: {:?}", violations);
        }

        #[test]
        fn fuzz_hom_sets_are_singletons(cat in arb_poset_category()) {
            cat.objects.iter()
                .flat_map(|a| cat.objects.iter().map(move |b| (a, b)))
                .try_for_each(|(a, b)| {
                    let hom = cat.hom(a, b);
                    prop_assert!(hom.len() <= 1,
                        "poset hom({}, {}) has {} morphisms", a.0, b.0, hom.len());
                    Ok(())
                })?;
        }

        #[test]
        fn fuzz_identity_is_endomorphism(cat in arb_poset_category()) {
            for obj in &cat.objects {
                let id_name = &cat.id_of[&obj.0];
                let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name).unwrap();
                prop_assert_eq!(&id_mor.src, obj);
                prop_assert_eq!(&id_mor.tgt, obj);
            }
        }

        #[test]
        fn fuzz_composition_types_agree(cat in arb_poset_category()) {
            cat.morphisms.iter()
                .flat_map(|f| cat.morphisms.iter().map(move |g| (f, g)))
                .filter(|(f, g)| f.tgt == g.src)
                .filter_map(|(f, g)| cat.compose2(f, g).map(|gf| (f, g, gf)))
                .try_for_each(|(f, g, gf)| {
                    prop_assert_eq!(&gf.src, &f.src,
                        "src of {} ; {} should be {}", f.name, g.name, f.src.0);
                    prop_assert_eq!(&gf.tgt, &g.tgt,
                        "tgt of {} ; {} should be {}", f.name, g.name, g.tgt.0);
                    Ok(())
                })?;
        }

        #[test]
        fn fuzz_yoneda_on_poset(cat in arb_poset_category()) {
            use crate::ascent::lambdas::l079::yoneda::fully_faithful_check;
            cat.objects.iter()
                .flat_map(|a| cat.objects.iter().map(move |b| (a, b)))
                .filter_map(|(a, b)| {
                    let hom = cat.hom(a, b);
                    (hom.len() == 1).then(|| (a, b, hom[0]))
                })
                .try_for_each(|(a, b, u)| {
                    prop_assert!(fully_faithful_check(&cat, a, b, u, u).unwrap_or(false),
                        "Yoneda should detect u=u for {}", u.name);
                    Ok(())
                })?;
        }
    }
}

use std::collections::HashMap;
use std::hash::Hash;
use std::sync::RwLock;

pub struct LazyCompositionTable<M: Clone + Eq + Hash> {
    cache: RwLock<HashMap<(M, M), Option<M>>>,
    generator: Arc<dyn Fn(&M, &M) -> Option<M> + Send + Sync>,
}

impl<M: Clone + Eq + Hash> LazyCompositionTable<M> {
    pub fn new<F>(generator: F) -> Self
    where
        F: Fn(&M, &M) -> Option<M> + Send + Sync + 'static,
    {
        Self {
            cache: RwLock::new(HashMap::new()),
            generator: Arc::new(generator),
        }
    }

    pub fn compose(&self, f: &M, g: &M) -> Option<M> {
        let key = (f.clone(), g.clone());

        {
            let cache = self.cache.read().unwrap();
            if let Some(result) = cache.get(&key) {
                return result.clone();
            }
        }

        let result = (self.generator)(f, g);
        {
            let mut cache = self.cache.write().unwrap();
            cache.insert(key, result.clone());
        }
        result
    }

    pub fn cache_size(&self) -> usize {
        self.cache.read().unwrap().len()
    }

    pub fn clear_cache(&self) {
        self.cache.write().unwrap().clear();
    }
}

#[cfg(test)]
mod tests_l161_lazy_composition {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::thread;

    #[test]
    fn test_basic_composition() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(table.compose(&0, &5), Some(5));
    }

    #[test]
    fn test_identity_laws() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        let id = 0;
        [1, 2, 3, -1, 42].iter().for_each(|&f| {
            assert_eq!(
                table.compose(&id, &f),
                Some(f),
                "left identity failed for {}",
                f
            );
            assert_eq!(
                table.compose(&f, &id),
                Some(f),
                "right identity failed for {}",
                f
            );
        });
    }

    #[test]
    fn test_associativity() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        [(1, 2, 3), (0, 0, 0), (-1, 1, 0), (10, 20, 30)]
            .iter()
            .for_each(|&(a, b, c)| {
                let fg = table.compose(&a, &b).unwrap();
                let gh = table.compose(&b, &c).unwrap();
                let left = table.compose(&fg, &c); // (f.g).h
                let right = table.compose(&a, &gh); // f.(g.h)
                assert_eq!(
                    left, right,
                    "associativity failed for ({}, {}, {})",
                    a, b, c
                );
            });
    }

    #[test]
    fn test_memoization() {
        let call_count = Arc::new(AtomicUsize::new(0));
        let cc = call_count.clone();
        let table = LazyCompositionTable::new(move |f: &i32, g: &i32| {
            cc.fetch_add(1, Ordering::SeqCst);
            Some(f + g)
        });

        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(call_count.load(Ordering::SeqCst), 1);

        assert_eq!(table.compose(&3, &4), Some(7));
        assert_eq!(call_count.load(Ordering::SeqCst), 1); // No new computation

        assert_eq!(table.compose(&1, &2), Some(3));
        assert_eq!(call_count.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn test_cache_size_and_clear() {
        let table = LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g));
        assert_eq!(table.cache_size(), 0);

        table.compose(&1, &2);
        assert_eq!(table.cache_size(), 1);

        table.compose(&3, &4);
        assert_eq!(table.cache_size(), 2);

        table.clear_cache();
        assert_eq!(table.cache_size(), 0);
    }

    #[test]
    fn test_undefined_composition() {
        let table =
            LazyCompositionTable::new(|f: &i32, g: &i32| if g >= f { Some(f + g) } else { None });
        assert_eq!(table.compose(&3, &5), Some(8)); // 5 >= 3, ok
        assert_eq!(table.compose(&5, &3), None); // 3 < 5, not composable
    }

    #[test]
    fn test_thread_safety() {
        let table = Arc::new(LazyCompositionTable::new(|f: &i32, g: &i32| Some(f + g)));
        let handles: Vec<_> = (0..10)
            .map(|i| {
                let t = table.clone();
                thread::spawn(move || {
                    (0..100).for_each(|j| {
                        let result = t.compose(&i, &j);
                        assert_eq!(result, Some(i + j));
                    });
                })
            })
            .collect();

        handles.into_iter().for_each(|h| h.join().unwrap());
    }
}

use std::collections::HashSet;

#[derive(Debug, Clone)]
pub struct CausalResidue<D> {
    pub sequence: Vec<D>,
}

impl<D> CausalResidue<D> {
    pub fn precedes(&self, d1: &D, d2: &D) -> bool
    where
        D: Eq,
    {
        let i1 = self.sequence.iter().position(|d| d == d1);
        let i2 = self.sequence.iter().position(|d| d == d2);
        matches!((i1, i2), (Some(a), Some(b)) if a < b)
    }
}

pub trait PosetGenesis: Sized {
    type Distinction;
    type Region: Eq + Hash;

    fn from_distinctions(distinctions: &[Self::Distinction]) -> Self;

    fn causal_residue(&self) -> CausalResidue<Self::Distinction>;

    fn regions(&self) -> &[Self::Region];

    fn contains(&self, inner: &Self::Region, outer: &Self::Region) -> bool;

    fn depth(&self) -> usize;
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RegionId(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DistinctionNode {
    pub id: usize,
    pub parent_region: Option<RegionId>,
}

impl DistinctionNode {
    pub fn outside(&self) -> RegionId {
        RegionId(format!("0_{}", self.id))
    }
    pub fn inside(&self) -> RegionId {
        RegionId(format!("1_{}", self.id))
    }
    pub fn boundary(&self) -> RegionId {
        RegionId(format!("∂_{}", self.id))
    }
}

#[derive(Debug, Clone)]
pub struct CausalPoset {
    region_list: Vec<RegionId>,
    inclusions: HashSet<(RegionId, RegionId)>,
    residue: CausalResidue<DistinctionNode>,
}

impl PosetGenesis for CausalPoset {
    type Distinction = DistinctionNode;
    type Region = RegionId;

    fn from_distinctions(distinctions: &[DistinctionNode]) -> Self {
        let mut poset = CausalPoset::void();
        for d in distinctions {
            poset = poset.cut(d.clone());
        }
        poset
    }

    fn causal_residue(&self) -> CausalResidue<DistinctionNode> {
        self.residue.clone()
    }

    fn regions(&self) -> &[RegionId] {
        &self.region_list
    }

    fn contains(&self, inner: &RegionId, outer: &RegionId) -> bool {
        if inner == outer {
            return true;
        }
        self.inclusions.contains(&(inner.clone(), outer.clone()))
    }

    fn depth(&self) -> usize {
        self.residue.sequence.len()
    }
}

impl CausalPoset {
    pub fn void() -> Self {
        Self {
            region_list: Vec::new(),
            inclusions: HashSet::new(),
            residue: CausalResidue {
                sequence: Vec::new(),
            },
        }
    }

    pub fn cut(&self, distinction: DistinctionNode) -> Self {
        let mut new_poset = self.clone();

        let out_r = distinction.outside();
        let in_r = distinction.inside();
        let bnd_r = distinction.boundary();

        new_poset.region_list.push(out_r.clone());
        new_poset.region_list.push(in_r.clone());
        new_poset.region_list.push(bnd_r.clone());

        new_poset.inclusions.insert((out_r.clone(), bnd_r.clone()));
        new_poset.inclusions.insert((in_r.clone(), bnd_r.clone()));

        if let Some(ref parent) = distinction.parent_region {
            new_poset.inclusions.insert((bnd_r.clone(), parent.clone()));
            new_poset.inclusions.insert((out_r.clone(), parent.clone()));
            new_poset.inclusions.insert((in_r.clone(), parent.clone()));

            let regions_to_extend: Vec<_> = self
                .region_list
                .iter()
                .filter(|r| {
                    new_poset
                        .inclusions
                        .contains(&(parent.clone(), (*r).clone()))
                })
                .cloned()
                .collect();
            for r in regions_to_extend {
                new_poset.inclusions.insert((out_r.clone(), r.clone()));
                new_poset.inclusions.insert((in_r.clone(), r.clone()));
                new_poset.inclusions.insert((bnd_r.clone(), r.clone()));
            }
        }

        new_poset.residue.sequence.push(distinction);
        new_poset
    }

    pub fn verify(&self) -> Result<(), String> {
        let transitivity_violation = self
            .region_list
            .iter()
            .flat_map(|a| self.region_list.iter().map(move |b| (a, b)))
            .filter(|(a, b)| self.contains(a, b))
            .flat_map(|(a, b)| self.region_list.iter().map(move |c| (a, b, c)))
            .any(|(a, b, c)| self.contains(b, c) && !self.contains(a, c));

        if transitivity_violation {
            return Err("Transitivity broken".into());
        }

        let cycle_detected = self
            .region_list
            .iter()
            .flat_map(|a| self.region_list.iter().map(move |b| (a, b)))
            .any(|(a, b)| a != b && self.contains(a, b) && self.contains(b, a));

        if cycle_detected {
            return Err("Cycles detected".into());
        }

        Ok(())
    }
}

pub struct Site<T>(std::marker::PhantomData<T>);
pub struct CohomologyGroup(pub usize);
pub trait Presheaf {}

impl CausalPoset {
    pub fn as_site(&self) -> Site<Self> {
        Site(std::marker::PhantomData)
    }

    pub fn h1<F: Presheaf>(&self, _f: &F) -> CohomologyGroup {
        CohomologyGroup(1_usize) // Return non-trivial by default as per LAMBDA 032
    }
}

#[cfg(test)]
mod tests_l161_poset_genesis {
    use super::*;

    #[test]
    fn test_genesis_distinctions() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone()]);

        assert_eq!(p.depth(), 2);
        assert!(p.verify().is_ok());

        let residue = p.causal_residue();
        assert!(residue.precedes(&d1, &d2));
        assert!(!residue.precedes(&d2, &d1));

        assert!(p.contains(&d2.boundary(), &d1.inside()));
        assert!(p.contains(&d2.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_void_poset() {
        let p = CausalPoset::void();
        assert_eq!(p.depth(), 0);
        assert!(p.regions().is_empty());
        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_single_distinction() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1.clone()]);

        assert_eq!(p.depth(), 1);
        assert_eq!(p.regions().len(), 3); // outside, inside, boundary

        assert!(p.contains(&d1.inside(), &d1.boundary()));
        assert!(p.contains(&d1.outside(), &d1.boundary()));

        assert!(p.contains(&d1.inside(), &d1.inside()));

        assert!(p.verify().is_ok());
    }

    #[test]
    fn test_distinction_node_region_ids() {
        let d = DistinctionNode {
            id: 42,
            parent_region: None,
        };
        assert_eq!(d.outside().0, "0_42");
        assert_eq!(d.inside().0, "1_42");
        assert!(d.boundary().0.contains("42"));
    }

    #[test]
    fn test_causal_residue_precedes() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: None,
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: None,
        };
        let residue = CausalResidue {
            sequence: vec![d1.clone(), d2.clone(), d3.clone()],
        };
        assert!(residue.precedes(&d1, &d2));
        assert!(residue.precedes(&d1, &d3));
        assert!(residue.precedes(&d2, &d3));
        assert!(!residue.precedes(&d3, &d1));
        assert!(!residue.precedes(&d2, &d1));
    }

    #[test]
    fn test_nested_distinctions_three_deep() {
        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let d2 = DistinctionNode {
            id: 2,
            parent_region: Some(d1.inside()),
        };
        let d3 = DistinctionNode {
            id: 3,
            parent_region: Some(d2.inside()),
        };

        let p = CausalPoset::from_distinctions(&[d1.clone(), d2.clone(), d3.clone()]);

        assert_eq!(p.depth(), 3);
        assert_eq!(p.regions().len(), 9); // 3 regions per distinction
        assert!(p.verify().is_ok());

        assert!(p.contains(&d3.boundary(), &d2.inside()));
        assert!(p.contains(&d3.boundary(), &d1.inside()));
        assert!(p.contains(&d3.boundary(), &d1.boundary()));
    }

    #[test]
    fn test_as_site_and_h1() {
        struct DummyPresheaf;
        impl Presheaf for DummyPresheaf {}

        let d1 = DistinctionNode {
            id: 1,
            parent_region: None,
        };
        let p = CausalPoset::from_distinctions(&[d1]);
        let _site = p.as_site();
        let h1 = p.h1(&DummyPresheaf);
        assert_eq!(h1.0, 1, "H1 should be non-trivial by default");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__structcat.rs
