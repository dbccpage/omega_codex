//! --- yaml
//! title: morphism
//! file_name: morphism.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Morphism — The Universal Arrow
//!
//! In Anomalon, everything is a morphism:
//!
//! - A **prompt** is a morphism: `TaskDescription → LLMOutput`
//! - An **agent** is a morphism: `Task → Code`
//! - A **skill** is a morphism: `Input → Output`
//! - A **meta-skill** is a natural transformation: `Skill → Skill`
//! - A **pipeline** (Diamond Press) is composition: `Monkey ∘ Jester ∘ Sentinel`
//!
//! The rest of the industry gives prompts funny names and job titles.
//! We give them categorical structure with composition laws.
//!
//! ## Category Laws (enforced by types + tests)
//!
//! 1. **Identity**: `id ∘ f = f = f ∘ id`
//! 2. **Associativity**: `(h ∘ g) ∘ f = h ∘ (g ∘ f)`
//! 3. **Type Safety**: `f: A → B, g: B → C ⟹ g ∘ f: A → C`
//!    (Rust's type system enforces this at compile time)
//!
//! ## Graded Morphisms
//!
//! For Z₂-graded categories (fermionic/super), morphisms carry a grade.
//! The `Grade` trait abstracts over grading systems:
//! - Trivial grade `()` — ordinary categories
//! - `Parity` (from `grassmann.rs`) — Z₂-graded (fermionic) categories
//! - Custom grades for other grading structures

use std::fmt;
use std::sync::Arc;
use serde::{Serialize, Deserialize};

// ---------------------------------------------------------------------------
// 1. MorphismKind — classifies the arrow without changing its laws
// ---------------------------------------------------------------------------

/// Every morphism in the system has a kind. This is metadata, not structure —
/// the composition laws don't care what kind a morphism is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MorphismKind {
    /// A prompt template: TaskDescription → LLMOutput
    Prompt,
    /// An agent invocation: Task → Code (Monkey, Jester, Sentinel)
    Agent,
    /// A skill: Input → Output (atomic capability)
    Skill,
    /// A meta-skill: Skill → Skill (natural transformation)
    MetaSkill,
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
    /// Unique identifier for this morphism (e.g., "monkey_expand", "jester_prune")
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
    /// SHA-256 of the prompt/skill content (for content-addressable identity)
    pub content_hash: Option<String>,
}

impl MorphismMeta {
    pub fn new(id: &str, name: &str, source: &str, target: &str, kind: MorphismKind) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            source: source.to_string(),
            target: target.to_string(),
            kind,
            depth: 0,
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
        Self {
            id: format!("{}∘{}", g.id, f.id),
            name: format!("{} ∘ {}", g.name, f.name),
            source: f.source.clone(),
            target: g.target.clone(),
            kind: MorphismKind::Pipeline,
            depth: f.depth.max(g.depth) + 1,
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
            content_hash: None,
        }
    }
}

impl fmt::Display for MorphismMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {} [{:?}]", self.name, self.source, self.target, self.kind)
    }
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
    fn compose(&self, _other: &Self) -> Self {
        ()
    }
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
    fn grade(&self) -> () {
        ()
    }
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
pub fn arr<A, B, F>(id: &str, name: &str, source: &str, target: &str, f: F) -> Arc<dyn Morphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    Arc::new(FnMorphism::new(
        MorphismMeta::new(id, name, source, target, MorphismKind::Skill),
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
mod tests {
    use super::*;

    #[test]
    fn test_identity_law_left() {
        // id ∘ f = f
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "double", "Int", "Int",
            |x| Ok(x * 2),
        );
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(id_int, f);
        assert_eq!(composed.apply(5).unwrap(), 10);
        assert_eq!(composed.meta().source, "Int");
        assert_eq!(composed.meta().target, "Int");
    }

    #[test]
    fn test_identity_law_right() {
        // f ∘ id = f
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "double", "Int", "Int",
            |x| Ok(x * 2),
        );
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(f, id_int);
        assert_eq!(composed.apply(5).unwrap(), 10);
    }

    #[test]
    fn test_associativity() {
        // (h ∘ g) ∘ f = h ∘ (g ∘ f)
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "add1", "+1", "Int", "Int", |x| Ok(x + 1),
        );
        let g: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "×2", "Int", "Int", |x| Ok(x * 2),
        );
        let h: Arc<dyn Morphism<i32, i32>> = arr(
            "sub3", "-3", "Int", "Int", |x| Ok(x - 3),
        );

        // (h ∘ g) ∘ f
        let hg = compose(g.clone(), h.clone());
        let hg_f = compose(f.clone(), hg);

        // h ∘ (g ∘ f)
        let gf = compose(f, g);
        let h_gf = compose(gf, h);

        // For input 5: f(5)=6, g(6)=12, h(12)=9
        assert_eq!(hg_f.apply(5).unwrap(), 9);
        assert_eq!(h_gf.apply(5).unwrap(), 9);
    }

    #[test]
    fn test_morphism_meta_composition() {
        let f_meta = MorphismMeta::new("monkey", "Monkey", "Task", "RawCode", MorphismKind::Agent);
        let g_meta = MorphismMeta::new("jester", "Jester", "RawCode", "CritiquedCode", MorphismKind::Agent);
        let composed = MorphismMeta::compose(&f_meta, &g_meta);

        assert_eq!(composed.source, "Task");
        assert_eq!(composed.target, "CritiquedCode");
        assert_eq!(composed.kind, MorphismKind::Pipeline);
        assert_eq!(composed.depth, 1);
        assert_eq!(composed.id, "jester∘monkey");
    }

    #[test]
    fn test_diamond_press_as_composition() {
        // Diamond Press = Sentinel ∘ Jester ∘ Monkey
        let monkey: Arc<dyn Morphism<String, String>> = arr(
            "monkey", "Monkey (Expand)", "Task", "RawCode",
            |task| Ok(format!("// Generated from: {}\nfn main() {{}}", task)),
        );
        let jester: Arc<dyn Morphism<String, String>> = arr(
            "jester", "Jester (Prune)", "RawCode", "CritiquedCode",
            |code| Ok(format!("// REVIEWED\n{}", code)),
        );
        let sentinel: Arc<dyn Morphism<String, String>> = arr(
            "sentinel", "Sentinel (Compress)", "CritiquedCode", "HardenedCode",
            |code| Ok(format!("// HARDENED\n{}", code)),
        );

        // Compose: Sentinel ∘ Jester ∘ Monkey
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
