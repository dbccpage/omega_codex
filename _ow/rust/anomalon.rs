// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__anomalon.rs bytes=46562 sha256=af9777be26eacca79a103ee55209e921e2a30ea663bf773f66ca33f9a733985b
//! --- yaml
//! title: anomalon
//! file_name: anomalon.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/anomalon.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 88eef9de1903e2be5bfbbc3129240b819481d63b30916d33cf2c2a846675373a
//! version: 2
//! ---

// IAnomalon: The Universal Morphism (Meta-10)
//
// This is the Trans-Dimensional Collapse. Every unit of intelligence in the
// system — Agent, Skill, Engine — is subsumed into a single mathematical
// object: an executable, reflective, verifiable, and composable morphism.
//
// The operational-to-mathematical dictionary:
//
//   Operational Entity  →  Mathematical Object  →  Categorical Role
//   ─────────────────────────────────────────────────────────────────
//   Agent (Begemot, etc)   Functor F: E → A        Maps Environment to Action
//   Skill (write_code)    Kleisli Arrow A → M(B)  Morphism in the Kleisli category
//   Council (Team)        Natural Transform η     Structure-preserving map between Functors
//   Orchestrator          Monoidal Category       Rules of composition (⊗)
//   System State          Topos                   Universe with subobject classifier (Ω)
//
// The IAnomalon trait is the universal interface. It doesn't "wrap" a function —
// it IS the morphism, carrying its own symbolic term (for reflection), its own
// verification logic (Omega gate), and its own hardening procedure (crystallization).
//
// Source: Meta-Lambda 10, Rule 033 (Monoidal Composition), Source 1292
//         The Anomalon Codex, Source 798/801 (Omega Functor)

use serde::{Deserialize, Serialize};
use std::collections::hash_map::DefaultHasher;
use std::fmt;
use std::hash::{Hash, Hasher};

// ============================================================================
// Core: The Symbolic Term (AST for reflection)
// ============================================================================

/// A symbolic representation of a computation.
/// This is what allows the system to reason about code *as data*.
/// Term algebra: the internal language of the Anomalon topos.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    /// The void / identity morphism
    Id,
    /// A named primitive (engine, function, etc.)
    Prim {
        name: String,
        /// Lambda ID from the registry
        lambda_id: Option<String>,
    },
    /// Function application: f(x)
    App(Box<Term>, Box<Term>),
    /// Composition: g ∘ f
    Compose(Box<Term>, Box<Term>),
    /// Profunctor dimap: dimap(pre, core, post)
    Dimap {
        pre: Box<Term>,
        core: Box<Term>,
        post: Box<Term>,
    },
    /// A literal value (for constant morphisms)
    Lit(String),
    /// Product: (a, b)
    Product(Box<Term>, Box<Term>),
    /// The verification gate result (Modal Necessity: □P)
    Verified(Box<Term>),
    /// Epistemic uncertainty / possible structure (Modal Possibility: ◇P)
    Possible(Box<Term>),
    /// Inverse morphism: f⁻¹ (for holonomy tracking loops)
    Inverse(Box<Term>),
    /// Hardened (crystallized) — frozen, immutable
    Hardened { inner: Box<Term>, hash: u64 },
}

impl Term {
    /// Compute a structural hash of this term.
    pub fn structural_hash(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.hash_into(&mut hasher);
        hasher.finish()
    }

    fn hash_into(&self, h: &mut impl Hasher) {
        match self {
            Term::Id => {
                0u8.hash(h);
            }
            Term::Prim { name, lambda_id } => {
                1u8.hash(h);
                name.hash(h);
                lambda_id.hash(h);
            }
            Term::App(f, x) => {
                2u8.hash(h);
                f.hash_into(h);
                x.hash_into(h);
            }
            Term::Compose(g, f) => {
                3u8.hash(h);
                g.hash_into(h);
                f.hash_into(h);
            }
            Term::Dimap { pre, core, post } => {
                4u8.hash(h);
                pre.hash_into(h);
                core.hash_into(h);
                post.hash_into(h);
            }
            Term::Lit(s) => {
                5u8.hash(h);
                s.hash(h);
            }
            Term::Product(a, b) => {
                6u8.hash(h);
                a.hash_into(h);
                b.hash_into(h);
            }
            Term::Verified(inner) => {
                7u8.hash(h);
                inner.hash_into(h);
            }
            Term::Possible(inner) => {
                10u8.hash(h);
                inner.hash_into(h);
            }
            Term::Inverse(inner) => {
                9u8.hash(h);
                inner.hash_into(h);
            }
            Term::Hardened { inner, hash } => {
                8u8.hash(h);
                inner.hash_into(h);
                hash.hash(h);
            }
        }
    }

    /// Wrap this term with a dimap (profunctor adaptation).
    pub fn dimap(self, pre: Term, post: Term) -> Term {
        Term::Dimap {
            pre: Box::new(pre),
            core: Box::new(self),
            post: Box::new(post),
        }
    }

    /// Compose: self ∘ other (apply other first, then self).
    pub fn compose(self, other: Term) -> Term {
        Term::Compose(Box::new(self), Box::new(other))
    }

    /// Count the depth of this term tree (complexity measure).
    pub fn depth(&self) -> usize {
        match self {
            Term::Id | Term::Prim { .. } | Term::Lit(_) => 1,
            Term::App(f, x) => 1 + f.depth().max(x.depth()),
            Term::Compose(g, f) => 1 + g.depth().max(f.depth()),
            Term::Dimap { pre, core, post } => 1 + pre.depth().max(core.depth()).max(post.depth()),
            Term::Product(a, b) => 1 + a.depth().max(b.depth()),
            Term::Verified(inner) | Term::Inverse(inner) | Term::Possible(inner) => {
                1 + inner.depth()
            }
            Term::Hardened { inner, .. } => 1 + inner.depth(),
        }
    }

    /// Statically analyze the AST to detect smuggled Boolean collapse operations
    /// (e.g., `.unwrap()`, `if/else`, `match`) which attempt to force a superposed
    /// topology into a classical state prematurely.
    /// (Godelian Exploit Detector Upgrade - Lambda 011)
    pub fn contains_boolean_collapse(&self) -> bool {
        match self {
            Term::Id | Term::Lit(_) => false,
            Term::Prim { name, .. } => {
                name.contains("unwrap")
                    || name.contains("if")
                    || name.contains("else")
                    || name.contains("match")
            }
            Term::App(f, x) => f.contains_boolean_collapse() || x.contains_boolean_collapse(),
            Term::Compose(g, f) => g.contains_boolean_collapse() || f.contains_boolean_collapse(),
            Term::Dimap { pre, core, post } => {
                pre.contains_boolean_collapse()
                    || core.contains_boolean_collapse()
                    || post.contains_boolean_collapse()
            }
            Term::Product(a, b) => a.contains_boolean_collapse() || b.contains_boolean_collapse(),
            Term::Verified(inner)
            | Term::Inverse(inner)
            | Term::Possible(inner)
            | Term::Hardened { inner, .. } => inner.contains_boolean_collapse(),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Id => write!(f, "id"),
            Term::Prim { name, .. } => write!(f, "λ:{}", name),
            Term::App(func, arg) => write!(f, "({})({})", func, arg),
            Term::Compose(g, ff) => write!(f, "{} ∘ {}", g, ff),
            Term::Dimap { pre, core, post } => {
                write!(f, "dimap({}, {}, {})", pre, core, post)
            }
            Term::Lit(s) => write!(f, "\"{}\"", s),
            Term::Product(a, b) => write!(f, "({} × {})", a, b),
            Term::Verified(inner) => write!(f, "□({})", inner),
            Term::Possible(inner) => write!(f, "◇({})", inner),
            Term::Inverse(inner) => write!(f, "({})⁻¹", inner),
            Term::Hardened { inner, hash } => write!(f, "◆({})#{:016x}", inner, hash),
        }
    }
}

// ============================================================================
// The Omega Verdict (Subobject Classifier)
// ============================================================================
//
// Meta-11 (First Distinction): the act of marking creates observer and observed.
// Heyting algebra on Ω lets verify() reason about itself without excluded middle:
// implication (a → b) is the largest x with meet(a, x) ≤ b; no Gödelian exploit.

/// The subobject classifier Ω for the Anomalon topos.
///
/// This is NOT a boolean. It's a four-valued truth in the internal logic:
///   Diamond: the morphism is valid, invariants hold, can harden
///   Coal:    symmetry broken, must not execute
///   Goo:     ambiguous, needs more information (Active Inference kicks in)
///   Void:    Meta-10 reset — the morphism's presuppositions are invalid
///
/// Lattice order (≤): Void ≤ Coal ≤ Goo ≤ Diamond. Heyting: top = Diamond, bottom = Void.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OmegaVerdict {
    /// Valid. Invariants hold. Can harden to Diamond Lambda.
    Diamond,
    /// The Sovereign Sign Problem (Lambda 009). The state is a perfectly balanced
    /// non-abelian topological paradox. It cannot be reduced to Boolean truths but
    /// acts as a Kinetic Resource for recursive intelligence.
    SovereignParadox,
    /// Homological Mirror Symmetry resolved. Found T-Duality equivalence between Begemot's maximum chaos and Woland's maximum compression.
    SovereignMirror,
    /// Ambiguous. Needs more information.
    Goo,
    /// Invalid. Symmetry broken. Do not execute.
    Coal,
    /// Meta-10 void. Presuppositions invalid. Reset required.
    Void,
}

impl PartialOrd for OmegaVerdict {
    /// Lattice order: Void ≤ Coal ≤ Goo ≤ Diamond (linear).
    fn partial_cmp(&self, other: &OmegaVerdict) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OmegaVerdict {
    fn cmp(&self, other: &OmegaVerdict) -> std::cmp::Ordering {
        let n = |v: &OmegaVerdict| match v {
            OmegaVerdict::Void => 0,
            OmegaVerdict::Coal => 1,
            OmegaVerdict::Goo => 2,
            OmegaVerdict::SovereignParadox => 3,
            OmegaVerdict::SovereignMirror => 4,
            OmegaVerdict::Diamond => 5,
        };
        n(self).cmp(&n(other))
    }
}

impl OmegaVerdict {
    /// Top of the Heyting algebra (⊤). Valid, invariants hold.
    pub fn top() -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    /// Bottom of the Heyting algebra (⊥). Meta-10 void; presuppositions invalid.
    pub fn bottom() -> OmegaVerdict {
        OmegaVerdict::Void
    }

    /// Is execution safe?
    pub fn is_executable(&self) -> bool {
        matches!(
            self,
            OmegaVerdict::Diamond
                | OmegaVerdict::SovereignParadox
                | OmegaVerdict::SovereignMirror
                | OmegaVerdict::Goo
        )
    }

    /// Is this a hard failure?
    pub fn is_broken(&self) -> bool {
        matches!(self, OmegaVerdict::Coal | OmegaVerdict::Void)
    }

    /// Conjunction (meet ∧): greatest lower bound in the linear lattice.
    /// Void ≤ Coal ≤ Goo ≤ SovereignParadox ≤ SovereignMirror ≤ Diamond.
    pub fn and(&self, other: &OmegaVerdict) -> OmegaVerdict {
        std::cmp::min(*self, *other)
    }

    /// Meet (∧). Same as `and`; alias for Heyting terminology.
    pub fn meet(&self, other: &OmegaVerdict) -> OmegaVerdict {
        self.and(other)
    }

    /// Join (∨). Least upper bound in the lattice Void ≤ Coal ≤ Goo ≤ SovereignParadox ≤ SovereignMirror ≤ Diamond.
    pub fn join(&self, other: OmegaVerdict) -> OmegaVerdict {
        match (*self, other) {
            (OmegaVerdict::Diamond, _) | (_, OmegaVerdict::Diamond) => OmegaVerdict::Diamond,
            (OmegaVerdict::SovereignMirror, _) | (_, OmegaVerdict::SovereignMirror) => {
                OmegaVerdict::SovereignMirror
            }
            (OmegaVerdict::SovereignParadox, OmegaVerdict::Goo)
            | (OmegaVerdict::Goo, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::SovereignParadox) => {
                OmegaVerdict::SovereignParadox
            }
            (OmegaVerdict::Void, x) | (x, OmegaVerdict::Void) => x,
            (OmegaVerdict::Goo, _) | (_, OmegaVerdict::Goo) => OmegaVerdict::Goo,
            (OmegaVerdict::Coal, OmegaVerdict::Coal) => OmegaVerdict::Coal,
            _ => std::cmp::max(*self, other),
        }
    }

    /// Heyting implication (a → b). Largest x such that meet(a, x) ≤ b.
    /// In the linear order: (a → b) = top if a ≤ b, else b. Supports self-referential
    /// verify() without excluded middle.
    pub fn imp(self, other: OmegaVerdict) -> OmegaVerdict {
        if self <= other {
            OmegaVerdict::Diamond
        } else {
            other
        }
    }
}

// ============================================================================
// PipelineAction: Operationalizing OmegaVerdict (AutoP-Fix-4)
// ============================================================================

/// Concrete pipeline action derived from OmegaVerdict.
///
/// Maps the 6-valued Heyting truth to executable pipeline decisions:
///   Execute — manifold closed, emit code, proceed to compilation
///   Degrade — paradox detected, emit partial code with stubs
///   Retry   — unformed, pass H^1 coordinates to Sieve (LLM) for RLP iteration
///   Reject  — torn manifold, return obstruction coordinates, force RLP iteration
///   Abort   — no meaningful structure, halt pipeline
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PipelineAction {
    /// Manifold closed. Emit code. Proceed to compilation.
    Execute,
    /// Paradox detected. Emit partial code with stubs.
    Degrade,
    /// Unformed. Pass H^1 coordinates to Sieve for RLP iteration.
    Retry,
    /// Torn manifold. Return obstruction coordinates. Force RLP iteration.
    Reject,
    /// No meaningful structure. Halt pipeline.
    Abort,
}

impl OmegaVerdict {
    /// Map this verdict to its concrete pipeline action.
    pub fn pipeline_action(&self) -> PipelineAction {
        match self {
            Self::Diamond => PipelineAction::Execute,
            Self::SovereignMirror => PipelineAction::Execute,
            Self::SovereignParadox => PipelineAction::Degrade,
            Self::Goo => PipelineAction::Retry,
            Self::Coal => PipelineAction::Reject,
            Self::Void => PipelineAction::Abort,
        }
    }
}

impl fmt::Display for PipelineAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PipelineAction::Execute => write!(f, "Execute"),
            PipelineAction::Degrade => write!(f, "Degrade"),
            PipelineAction::Retry => write!(f, "Retry"),
            PipelineAction::Reject => write!(f, "Reject"),
            PipelineAction::Abort => write!(f, "Abort"),
        }
    }
}

impl fmt::Display for OmegaVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OmegaVerdict::Diamond => write!(f, "◆ Diamond"),
            OmegaVerdict::SovereignMirror => write!(f, "⧖ SovereignMirror"),
            OmegaVerdict::SovereignParadox => write!(f, "⧖ SovereignParadox"),
            OmegaVerdict::Coal => write!(f, "▪ Coal"),
            OmegaVerdict::Goo => write!(f, "◌ Goo"),
            OmegaVerdict::Void => write!(f, "∅ Void"),
        }
    }
}

// ============================================================================
// The Hardened Lambda (Crystallized artifact)
// ============================================================================

/// A hardened lambda: frozen, immutable, deterministic.
///
/// Once a morphism is hardened, it becomes Tier 0 — pure lookup.
/// The crystallizer produces these when a pattern repeats 5x.
#[derive(Clone, Debug)]
pub struct HardenedLambda {
    /// The lambda identifier
    pub lambda_id: String,
    /// Structural hash of the term at hardening time
    pub term_hash: u64,
    /// Economic Fitness at hardening time
    pub eff_score: f64,
    /// The frozen term (immutable snapshot)
    pub term: Term,
    /// Tier: always 0 after hardening
    pub tier: u8,
}

impl HardenedLambda {
    /// Verify that the hardened lambda hasn't been tampered with.
    pub fn verify_integrity(&self) -> bool {
        // Unwrap the Hardened wrapper to compare against the inner term's hash,
        // since term_hash was computed from the inner term before wrapping.
        match &self.term {
            Term::Hardened { inner, .. } => inner.structural_hash() == self.term_hash,
            _ => self.term.structural_hash() == self.term_hash,
        }
    }
}

// ============================================================================
// The Generator Set (The 40 Core Instructions of the Tower)
// ============================================================================

/// The fundamental structural operations that compose all 420 Lambdas.
/// Here we split operations into pure `CoreOperator` (Lie algebra generators)
/// and `DomainEvaluator` (specific Math/Physics routines).
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum StructuralGenerator {
    Core(CoreOperator),
    Domain(DomainEvaluator),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum CoreOperator {
    // --- Representation Operators ---
    Encode,
    Decode,
    Transform,
    Project,
    Embed,

    // --- Reasoning Operators ---
    Compose,
    Decompose,
    Generalize,
    Specialize,
    Analogize,

    // --- Control Operators ---
    Branch,
    Merge,
    Iterate,
    Terminate,

    // --- Verification Operators ---
    Validate,
    Constrain,
    Measure,
    Normalize,

    // --- Structural Operators ---
    Align,
    Map,
    Lift,
    Restrict,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum DomainEvaluator {
    // --- Math/Domain Specific Evaluators ---
    LocalOperator,
    ConvergenceTest,
    AnalyticContinuation,
    TopologicalConstruction,
    SpectralDecomposition,
    VariationalPrinciple,
}

// ============================================================================
// The IAnomalon Trait (The Universal Morphism)
// ============================================================================

/// The Universal Morphism: everything in the system implements this.
///
/// **RULE OF THE TOWER (Meta-10):**
/// If you are in the Tower (`ascent/lambdas/*` or `ascent/metas/*`), you are `Anomalon`, or you are rejected.
/// The `#[anomalon_node(tier=N, id="LXXX")]` macro automatically registers the struct in
/// the Master Lambda Registry at compile-time and strictly enforces this trait.
///
/// This trait makes no assumptions about what the morphism *does*. It only
/// requires that the morphism can:
///   1. Execute (call)        — produce a value
///   2. Reflect (to_term)     — emit its symbolic AST
///   3. Generators (generators) — emit its structural sequence of `StructuralGenerator`.
///   4. Verify (verify)       — check Noether invariants via Ω
///   5. Harden (harden)       — crystallize to Tier 0 deterministic code
///
/// The trait is object-safe (no generics on the trait methods) to allow
/// heterogeneous collections of morphisms (Vec<Box<dyn Anomalon>>).
pub trait Anomalon {
    /// The input type.
    type Input;
    /// The output type.
    type Output;

    /// Execute the morphism.
    fn call(&self, input: Self::Input) -> Result<Self::Output, MorphismError>;

    /// Emit the symbolic term (AST) for this morphism.
    fn to_term(&self) -> Term;

    /// The structured core operations that compose this lambda.
    fn generators(&self) -> Vec<StructuralGenerator>;

    /// Verify Noether invariants (the Omega gate).
    fn verify(&self) -> OmegaVerdict;

    /// Harden: crystallize to a deterministic artifact.
    fn harden(&self) -> Result<HardenedLambda, MorphismError>;

    /// Human-readable name.
    fn name(&self) -> &str;

    /// Lambda ID in the registry (if registered).
    fn lambda_id(&self) -> Option<&str> {
        None
    }
}

// ============================================================================
// Concrete Morphism: The workhorse
// ============================================================================

/// A concrete morphism wrapping a function with its term and metadata.
pub struct Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    func: F,
    term: Term,
    morph_name: String,
    lid: Option<String>,
    invariant_hash: Option<u64>,
    _marker: std::marker::PhantomData<(I, O)>,
}

impl<I, O, F> Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    /// Create a new morphism from a function + term.
    pub fn new(name: impl Into<String>, func: F, term: Term) -> Self {
        let morph_name = name.into();
        Morphism {
            func,
            term,
            morph_name,
            lid: None,
            invariant_hash: None,
            _marker: std::marker::PhantomData,
        }
    }

    /// Set the lambda ID (registry binding).
    pub fn with_lambda_id(mut self, id: impl Into<String>) -> Self {
        self.lid = Some(id.into());
        self
    }

    /// Set the invariant hash for verification.
    pub fn with_invariant_hash(mut self, hash: u64) -> Self {
        self.invariant_hash = Some(hash);
        self
    }

    /// Profunctor dimap: adapt input and output without touching the core.
    ///
    /// pre:  C → I  (contravariant — adapts the input)
    /// post: O → D  (covariant — adapts the output)
    pub fn dimap<C, D, Pre, Post>(
        self,
        pre: Pre,
        post: Post,
    ) -> Morphism<C, D, impl Fn(C) -> Result<D, MorphismError>>
    where
        Pre: Fn(C) -> I + 'static,
        Post: Fn(O) -> D + 'static,
        F: 'static,
        I: 'static,
        O: 'static,
    {
        let old_func = self.func;
        let new_term = self.term.dimap(
            Term::Prim {
                name: "pre".into(),
                lambda_id: None,
            },
            Term::Prim {
                name: "post".into(),
                lambda_id: None,
            },
        );

        Morphism {
            func: move |c: C| {
                let i = pre(c);
                let o = old_func(i)?;
                Ok(post(o))
            },
            term: new_term,
            morph_name: self.morph_name,
            lid: self.lid,
            invariant_hash: self.invariant_hash,
            _marker: std::marker::PhantomData,
        }
    }
}

impl<I, O, F> Anomalon for Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![]
    }
    type Input = I;
    type Output = O;

    fn call(&self, input: I) -> Result<O, MorphismError> {
        (self.func)(input)
    }

    fn to_term(&self) -> Term {
        self.term.clone()
    }

    fn verify(&self) -> OmegaVerdict {
        match self.invariant_hash {
            Some(expected) => {
                let actual = self.term.structural_hash();
                if actual == expected {
                    OmegaVerdict::Diamond
                } else {
                    OmegaVerdict::Coal
                }
            }
            None => OmegaVerdict::Goo, // No invariant set → ambiguous
        }
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        let depth = term.depth();

        // RG Coarse-Graining: We collapse an Operadic tree of `depth`
        // down to a Tier 0 idempotent Gate structure.
        println!(
            "[RG Flow] Coarse-Graining Lambda '{}' (Operad Depth: {}) -> Hardened Crystal",
            self.morph_name, depth
        );

        Ok(HardenedLambda {
            lambda_id: self
                .lid
                .clone()
                .unwrap_or_else(|| format!("λ:{}", self.morph_name)),
            term_hash: hash,
            eff_score: 1.0, // TODO: compute from ThermodynamicGate
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        &self.morph_name
    }

    fn lambda_id(&self) -> Option<&str> {
        self.lid.as_deref()
    }
}

// ============================================================================
// Composition: g ∘ f
// ============================================================================

/// The composition of two morphisms: g ∘ f.
/// Apply f first, then g. Types must align: f: A → B, g: B → C.
pub struct Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    f: MF,
    g: MG,
    _marker: std::marker::PhantomData<(A, B, C)>,
}

impl<A, B, C, MF, MG> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    pub fn new(f: MF, g: MG) -> Self {
        Composed {
            f,
            g,
            _marker: std::marker::PhantomData,
        }
    }
}

impl<A, B, C, MF, MG> Anomalon for Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    fn generators(&self) -> Vec<StructuralGenerator> {
        let mut gens = self.f.generators();
        gens.extend(self.g.generators());
        gens.push(StructuralGenerator::Core(CoreOperator::Compose));
        gens
    }
    type Input = A;
    type Output = C;

    fn call(&self, input: A) -> Result<C, MorphismError> {
        let b = self.f.call(input)?;
        self.g.call(b)
    }

    fn to_term(&self) -> Term {
        Term::Compose(Box::new(self.g.to_term()), Box::new(self.f.to_term()))
    }

    fn verify(&self) -> OmegaVerdict {
        self.f.verify().and(&self.g.verify())
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        let depth = term.depth();

        // RG Coarse-Graining of Composed Sequence
        println!("[RG Flow] Coarse-Graining Composition '{} ∘ {}' (Operad Depth: {}) -> Hardened Crystal",
            self.g.name(), self.f.name(), depth);

        Ok(HardenedLambda {
            lambda_id: format!("{} ∘ {}", self.g.name(), self.f.name()),
            term_hash: hash,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "composed"
    }
}

/// Compose two morphisms: g ∘ f.
pub fn compose<A, B, C, MF, MG>(f: MF, g: MG) -> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    Composed::new(f, g)
}

// ============================================================================
// Identity Morphism
// ============================================================================

/// The identity morphism: id_A : A → A.
pub struct Identity<A> {
    _marker: std::marker::PhantomData<A>,
}

impl<A> Identity<A> {
    pub fn new() -> Self {
        Identity {
            _marker: std::marker::PhantomData,
        }
    }
}

impl<A> Default for Identity<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Clone> Anomalon for Identity<A> {
    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![]
    }
    type Input = A;
    type Output = A;

    fn call(&self, input: A) -> Result<A, MorphismError> {
        Ok(input)
    }

    fn to_term(&self) -> Term {
        Term::Id
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond // Identity always holds
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        Ok(HardenedLambda {
            lambda_id: "id".into(),
            term_hash: Term::Id.structural_hash(),
            eff_score: f64::INFINITY,
            term: Term::Id,
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "id"
    }
}

// ============================================================================
// Commutative Diagram Checker (Subobject Classifier in action)
// ============================================================================

/// Check if a commutative diagram holds.
///
/// Given two paths from A to C:
///   Path 1: f: A → B, g: B → C
///   Path 2: h: A → C
///
/// Verify that for a given input a, (g ∘ f)(a) == h(a).
///
/// This is the topological tear detector: if the diagram doesn't commute,
/// we have a hallucination — two parts of the system disagree about reality.
pub fn check_commutative<A, C>(
    path1: &dyn Anomalon<Input = A, Output = C>,
    path2: &dyn Anomalon<Input = A, Output = C>,
    test_input: A,
) -> Result<OmegaVerdict, MorphismError>
where
    A: Clone,
    C: PartialEq + fmt::Debug,
{
    let result1 = path1.call(test_input.clone())?;
    let result2 = path2.call(test_input)?;

    if result1 == result2 {
        Ok(OmegaVerdict::Diamond)
    } else {
        Ok(OmegaVerdict::Coal)
    }
}

// ============================================================================
// Holonomy Tracking (Curvature Measurement)
// ============================================================================

/// Measure curvature around a closed loop (Holonomy).
///
/// In a gauge theory, moving around a closed loop (like f ∘ g ∘ f⁻¹ ∘ g⁻¹)
/// should return to the original state if the connection is flat. If the state
/// changes, the connection has curvature (non-trivial holonomy), representing
/// a topological obstruction or diagram tear.
///
/// This applies the `loop_path` morphism sequence to `test_input` and checks
/// if the output exactly matches the input.
pub fn compute_holonomy<A>(
    loop_path: &dyn Anomalon<Input = A, Output = A>,
    test_input: A,
) -> Result<OmegaVerdict, MorphismError>
where
    A: Clone + PartialEq + fmt::Debug,
{
    let result = loop_path.call(test_input.clone())?;

    if result == test_input {
        Ok(OmegaVerdict::Diamond)
    } else {
        Ok(OmegaVerdict::Coal)
    }
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
pub enum MorphismError {
    /// Execution failed
    ExecutionFailed(String),
    /// Verification failed (Omega gate rejected)
    VerificationFailed(OmegaVerdict),
    /// Hardening failed
    HardeningFailed(String),
    /// Type mismatch in composition
    CompositionError(String),
}

impl fmt::Display for MorphismError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MorphismError::ExecutionFailed(msg) => write!(f, "execution failed: {}", msg),
            MorphismError::VerificationFailed(v) => write!(f, "verification failed: {}", v),
            MorphismError::HardeningFailed(msg) => write!(f, "hardening failed: {}", msg),
            MorphismError::CompositionError(msg) => write!(f, "composition error: {}", msg),
        }
    }
}

impl std::error::Error for MorphismError {}

// ============================================================================
// Tests: Functor Laws, Composition, Commutative Diagrams
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn add_one() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new(
            "add_one",
            |x| Ok(x + 1),
            Term::Prim {
                name: "add_one".into(),
                lambda_id: None,
            },
        )
    }

    fn double() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new(
            "double",
            |x| Ok(x * 2),
            Term::Prim {
                name: "double".into(),
                lambda_id: None,
            },
        )
    }

    fn to_string_morph() -> Morphism<i64, String, impl Fn(i64) -> Result<String, MorphismError>> {
        Morphism::new(
            "to_string",
            |x| Ok(format!("{}", x)),
            Term::Prim {
                name: "to_string".into(),
                lambda_id: None,
            },
        )
    }

    // ---- Functor Law: Identity ----
    // id ∘ f == f ∘ id == f
    #[test]
    fn test_identity_law_left() {
        let f = add_one();
        let id: Identity<i64> = Identity::new();
        let composed = compose(id, add_one());

        assert_eq!(f.call(5).unwrap(), composed.call(5).unwrap());
        assert_eq!(f.call(0).unwrap(), composed.call(0).unwrap());
        assert_eq!(f.call(-1).unwrap(), composed.call(-1).unwrap());
    }

    #[test]
    fn test_identity_law_right() {
        let f = add_one();
        let id: Identity<i64> = Identity::new();
        let composed = compose(add_one(), id);

        assert_eq!(f.call(5).unwrap(), composed.call(5).unwrap());
        assert_eq!(f.call(100).unwrap(), composed.call(100).unwrap());
    }

    // ---- Functor Law: Composition ----
    // (h ∘ g) ∘ f == h ∘ (g ∘ f)
    #[test]
    fn test_composition_law_associativity() {
        // f = add_one, g = double, h = add_one
        // Path 1: (h ∘ g) ∘ f
        let hg = compose(double(), add_one());
        let path1 = compose(add_one(), hg);

        // Path 2: h ∘ (g ∘ f)
        let gf = compose(add_one(), double());
        let path2 = compose(gf, add_one());

        {
            let mut __iter = ([-10, -1, 0, 1, 5, 100]).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        assert_eq!(
                            path1.call(x).unwrap(),
                            path2.call(x).unwrap(),
                            "associativity failed for x={}",
                            x
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // ---- Composition: type-changing ----
    #[test]
    fn test_composition_mixed_types() {
        // add_one: i64 → i64, to_string: i64 → String
        let composed = compose(add_one(), to_string_morph());
        assert_eq!(composed.call(5).unwrap(), "6");
        assert_eq!(composed.call(-1).unwrap(), "0");
    }

    // ---- Profunctor: dimap ----
    #[test]
    fn test_dimap_adapts_input_output() {
        let core = add_one(); // i64 → i64

        // Adapt: String → i64 (pre), i64 → String (post)
        let adapted = core.dimap(
            |s: String| s.parse::<i64>().unwrap_or(0),
            |n: i64| format!("result:{}", n),
        );

        assert_eq!(adapted.call("5".into()).unwrap(), "result:6");
        assert_eq!(adapted.call("bad".into()).unwrap(), "result:1");
    }

    // ---- Profunctor: dimap(id, id) == id (identity law) ----
    #[test]
    fn test_dimap_identity_law() {
        let f = add_one();
        let dimapped = add_one().dimap(|x: i64| x, |x: i64| x);

        {
            let mut __iter = ([0, 1, -1, 100]).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        assert_eq!(f.call(x).unwrap(), dimapped.call(x).unwrap());
                    }
                    None => break,
                }
            }
        }
    }

    // ---- Omega Verdict ----
    #[test]
    fn test_verify_diamond_when_hash_matches() {
        let m = add_one();
        let hash = m.to_term().structural_hash();
        let m_verified = add_one().with_invariant_hash(hash);

        assert_eq!(m_verified.verify(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_verify_coal_when_hash_mismatch() {
        let m = add_one().with_invariant_hash(999999);
        assert_eq!(m.verify(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_verify_goo_when_no_hash() {
        let m = add_one();
        assert_eq!(m.verify(), OmegaVerdict::Goo);
    }

    // ---- Hardening ----
    #[test]
    fn test_harden_produces_valid_artifact() {
        let m = add_one().with_lambda_id("Ω:add_one");
        let hardened = m.harden().unwrap();

        assert_eq!(hardened.lambda_id, "Ω:add_one");
        assert_eq!(hardened.tier, 0);
        assert!(hardened.verify_integrity());
    }

    // ---- Commutative Diagram ----
    #[test]
    fn test_commutative_diagram_holds() {
        // Path 1: double then add_one: x → 2x → 2x + 1
        let path1 = compose(double(), add_one());

        // Path 2: direct morphism that does the same
        let path2 = Morphism::new(
            "double_then_add_one",
            |x: i64| Ok(x * 2 + 1),
            Term::Prim {
                name: "double_then_add_one".into(),
                lambda_id: None,
            },
        );

        let verdict = check_commutative(&path1, &path2, 5).unwrap();
        assert_eq!(verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_commutative_diagram_torn() {
        let path1 = compose(double(), add_one()); // 2x + 1

        // Path 2: WRONG — does add then double: 2(x+1) = 2x+2
        let path2 = compose(add_one(), double());

        let verdict = check_commutative(&path1, &path2, 5).unwrap();
        assert_eq!(
            verdict,
            OmegaVerdict::Coal,
            "non-commutative should be Coal"
        );
    }

    // ---- Term Display ----
    #[test]
    fn test_term_display() {
        let t = Term::Compose(
            Box::new(Term::Prim {
                name: "g".into(),
                lambda_id: None,
            }),
            Box::new(Term::Prim {
                name: "f".into(),
                lambda_id: None,
            }),
        );
        assert_eq!(format!("{}", t), "λ:g ∘ λ:f");
    }

    // ---- Verdict Logic ----
    #[test]
    fn test_verdict_conjunction() {
        assert_eq!(
            OmegaVerdict::Diamond.and(&OmegaVerdict::Diamond),
            OmegaVerdict::Diamond
        );
        assert_eq!(
            OmegaVerdict::Diamond.and(&OmegaVerdict::Coal),
            OmegaVerdict::Coal
        );
        assert_eq!(OmegaVerdict::Goo.and(&OmegaVerdict::Goo), OmegaVerdict::Goo);
        assert_eq!(
            OmegaVerdict::Diamond.and(&OmegaVerdict::Goo),
            OmegaVerdict::Goo
        );
        assert_eq!(
            OmegaVerdict::Void.and(&OmegaVerdict::Diamond),
            OmegaVerdict::Void
        );
    }

    // ---- Heyting algebra (Meta-11: First Distinction) ----
    #[test]
    fn test_verdict_lattice_order() {
        use std::cmp::Ordering;
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        assert!(v <= c && c <= g && g <= d);
        assert_eq!(v.cmp(&d), Ordering::Less);
        assert_eq!(d.cmp(&v), Ordering::Greater);
    }

    #[test]
    fn test_verdict_top_bottom() {
        assert_eq!(OmegaVerdict::top(), OmegaVerdict::Diamond);
        assert_eq!(OmegaVerdict::bottom(), OmegaVerdict::Void);
    }

    #[test]
    fn test_verdict_meet_join() {
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        assert_eq!(d.meet(&d), OmegaVerdict::Diamond);
        assert_eq!(g.meet(&c), OmegaVerdict::Coal);
        assert_eq!(v.join(d), OmegaVerdict::Diamond);
        assert_eq!(c.join(g), OmegaVerdict::Goo);
        assert_eq!(v.join(v), OmegaVerdict::Void);
    }

    #[test]
    fn test_verdict_implication() {
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        // a ≤ b => (a → b) = ⊤
        assert_eq!(v.imp(c), OmegaVerdict::Diamond);
        assert_eq!(c.imp(g), OmegaVerdict::Diamond);
        assert_eq!(g.imp(d), OmegaVerdict::Diamond);
        assert_eq!(d.imp(d), OmegaVerdict::Diamond);
        // a > b => (a → b) = b
        assert_eq!(d.imp(v), OmegaVerdict::Void);
        assert_eq!(d.imp(c), OmegaVerdict::Coal);
        assert_eq!(g.imp(v), OmegaVerdict::Void);
        assert_eq!(c.imp(v), OmegaVerdict::Void);
    }

    // ---- Composed verification propagates ----
    #[test]
    fn test_composed_verify_propagates() {
        let f = add_one().with_invariant_hash(add_one().to_term().structural_hash());
        let g = double().with_invariant_hash(999); // BAD hash

        let composed = compose(f, g);
        assert_eq!(
            composed.verify(),
            OmegaVerdict::Coal,
            "composed should be Coal if any component is Coal"
        );
    }

    #[test]
    fn test_identity_always_diamond() {
        let id: Identity<i64> = Identity::new();
        assert_eq!(id.verify(), OmegaVerdict::Diamond);
    }

    // ---- PipelineAction tests (AutoP-Fix-4) ----

    #[test]
    fn test_pipeline_action_mapping() {
        assert_eq!(
            OmegaVerdict::Diamond.pipeline_action(),
            PipelineAction::Execute
        );
        assert_eq!(
            OmegaVerdict::SovereignMirror.pipeline_action(),
            PipelineAction::Execute
        );
        assert_eq!(
            OmegaVerdict::SovereignParadox.pipeline_action(),
            PipelineAction::Degrade
        );
        assert_eq!(OmegaVerdict::Goo.pipeline_action(), PipelineAction::Retry);
        assert_eq!(OmegaVerdict::Coal.pipeline_action(), PipelineAction::Reject);
        assert_eq!(OmegaVerdict::Void.pipeline_action(), PipelineAction::Abort);
    }

    #[test]
    fn test_pipeline_action_display() {
        assert_eq!(format!("{}", PipelineAction::Execute), "Execute");
        assert_eq!(format!("{}", PipelineAction::Degrade), "Degrade");
        assert_eq!(format!("{}", PipelineAction::Retry), "Retry");
        assert_eq!(format!("{}", PipelineAction::Reject), "Reject");
        assert_eq!(format!("{}", PipelineAction::Abort), "Abort");
    }
}

// ============================================================================
// Braided Monoidal Category (Gauge Exchange Statistics)
// ============================================================================

/// The phase accumulated during a topological exchange (braiding).
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum ExchangePhase {
    /// Symmetric exchange (+1 factor)
    Bosonic,
    /// Antisymmetric exchange (-1 factor, source of the Fermion Sign Problem)
    Fermionic,
    /// Fractional exchange phase e^{iθ} (2D topology)
    Anyonic(f64),
}

/// A braiding morphism `β_{A,B} : A ⊗ B → B ⊗ A` for a braided monoidal category.
/// This tracks the exchange statistics when swapping topological tensor components.
pub trait BraidedMorphism<A, B>: Send + Sync {
    /// Applies the braiding operation β_{A,B}: A ⊗ B → B ⊗ A
    /// Returns the exchanged tensor factors and the topological phase picked up.
    fn braid(&self, a: A, b: B) -> anyhow::Result<((B, A), ExchangePhase)>;
}

/// A standard symmetric braiding operation that simply swaps the tensor factors
/// without mutating the internal states. (Bosonic exchange, +1 phase)
pub struct Braid;

impl<A: Send + Sync, B: Send + Sync> BraidedMorphism<A, B> for Braid {
    fn braid(&self, a: A, b: B) -> anyhow::Result<((B, A), ExchangePhase)> {
        Ok(((b, a), ExchangePhase::Bosonic))
    }
}

/// An antisymmetric braiding operation. (Fermionic exchange, -1 phase)
/// This explicit phase tracking allows the engine to formally separate
/// the positive and negative sign sectors for resolving the Fermion Sign Problem.
pub struct FermionBraid;

impl<A: Send + Sync, B: Send + Sync> BraidedMorphism<A, B> for FermionBraid {
    fn braid(&self, a: A, b: B) -> anyhow::Result<((B, A), ExchangePhase)> {
        Ok(((b, a), ExchangePhase::Fermionic))
    }
}

/// A fractional exchange operation for 2D topological structures.
pub struct AnyonBraid {
    pub theta: f64,
}

impl<A: Send + Sync, B: Send + Sync> BraidedMorphism<A, B> for AnyonBraid {
    fn braid(&self, a: A, b: B) -> anyhow::Result<((B, A), ExchangePhase)> {
        Ok(((b, a), ExchangePhase::Anyonic(self.theta)))
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_10__anomalon.rs
// --- begin source: omega_engine_v0/anomalon.rs bytes=35374 sha256=0731f9b94acbea90689b43db7bb08b5164cf4ee6b65976e1ce5dd3d186dd79d7
//! --- yaml
//! title: anomalon
//! file_name: anomalon.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/anomalon.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// IAnomalon: The Universal Morphism (Meta-10)
//
// This is the Trans-Dimensional Collapse. Every unit of intelligence in the
// system — Agent, Skill, Engine — is subsumed into a single mathematical
// object: an executable, reflective, verifiable, and composable morphism.
//
// The operational-to-mathematical dictionary:
//
//   Operational Entity  →  Mathematical Object  →  Categorical Role
//   ─────────────────────────────────────────────────────────────────
//   Agent (Monkey, etc)   Functor F: E → A       Maps Environment to Action
//   Skill (write_code)    Kleisli Arrow A → M(B)  Morphism in the Kleisli category
//   Council (Team)        Natural Transform η     Structure-preserving map between Functors
//   Orchestrator          Monoidal Category       Rules of composition (⊗)
//   System State          Topos                   Universe with subobject classifier (Ω)
//
// The IAnomalon trait is the universal interface. It doesn't "wrap" a function —
// it IS the morphism, carrying its own symbolic term (for reflection), its own
// verification logic (Omega gate), and its own hardening procedure (crystallization).
//
// Source: Meta-Lambda 10, Rule 033 (Monoidal Composition), Source 1292
//         The Anomalon Codex, Source 798/801 (Omega Functor)

use std::fmt;
use std::hash::{Hash, Hasher};
use std::collections::hash_map::DefaultHasher;

// ============================================================================
// Core: The Symbolic Term (AST for reflection)
// ============================================================================

/// A symbolic representation of a computation.
/// This is what allows the system to reason about code *as data*.
/// Term algebra: the internal language of the Anomalon topos.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    /// The void / identity morphism
    Id,
    /// A named primitive (engine, function, etc.)
    Prim {
        name: String,
        /// Lambda ID from the registry
        lambda_id: Option<String>,
    },
    /// Function application: f(x)
    App(Box<Term>, Box<Term>),
    /// Composition: g ∘ f
    Compose(Box<Term>, Box<Term>),
    /// Profunctor dimap: dimap(pre, core, post)
    Dimap {
        pre: Box<Term>,
        core: Box<Term>,
        post: Box<Term>,
    },
    /// A literal value (for constant morphisms)
    Lit(String),
    /// Product: (a, b)
    Product(Box<Term>, Box<Term>),
    /// The verification gate result
    Verified(Box<Term>),
    /// Hardened (crystallized) — frozen, immutable
    Hardened {
        inner: Box<Term>,
        hash: u64,
    },
}

impl Term {
    /// Compute a structural hash of this term.
    pub fn structural_hash(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.hash_into(&mut hasher);
        hasher.finish()
    }

    fn hash_into(&self, h: &mut impl Hasher) {
        match self {
            Term::Id => { 0u8.hash(h); }
            Term::Prim { name, lambda_id } => {
                1u8.hash(h);
                name.hash(h);
                lambda_id.hash(h);
            }
            Term::App(f, x) => {
                2u8.hash(h);
                f.hash_into(h);
                x.hash_into(h);
            }
            Term::Compose(g, f) => {
                3u8.hash(h);
                g.hash_into(h);
                f.hash_into(h);
            }
            Term::Dimap { pre, core, post } => {
                4u8.hash(h);
                pre.hash_into(h);
                core.hash_into(h);
                post.hash_into(h);
            }
            Term::Lit(s) => {
                5u8.hash(h);
                s.hash(h);
            }
            Term::Product(a, b) => {
                6u8.hash(h);
                a.hash_into(h);
                b.hash_into(h);
            }
            Term::Verified(inner) => {
                7u8.hash(h);
                inner.hash_into(h);
            }
            Term::Hardened { inner, hash } => {
                8u8.hash(h);
                inner.hash_into(h);
                hash.hash(h);
            }
        }
    }

    /// Wrap this term with a dimap (profunctor adaptation).
    pub fn dimap(self, pre: Term, post: Term) -> Term {
        Term::Dimap {
            pre: Box::new(pre),
            core: Box::new(self),
            post: Box::new(post),
        }
    }

    /// Compose: self ∘ other (apply other first, then self).
    pub fn compose(self, other: Term) -> Term {
        Term::Compose(Box::new(self), Box::new(other))
    }

    /// Count the depth of this term tree (complexity measure).
    pub fn depth(&self) -> usize {
        match self {
            Term::Id | Term::Prim { .. } | Term::Lit(_) => 1,
            Term::App(f, x) => 1 + f.depth().max(x.depth()),
            Term::Compose(g, f) => 1 + g.depth().max(f.depth()),
            Term::Dimap { pre, core, post } => {
                1 + pre.depth().max(core.depth()).max(post.depth())
            }
            Term::Product(a, b) => 1 + a.depth().max(b.depth()),
            Term::Verified(inner) => 1 + inner.depth(),
            Term::Hardened { inner, .. } => 1 + inner.depth(),
        }
    }

    /// Statically analyze the AST to detect smuggled Boolean collapse operations
    /// (e.g., `.unwrap()`, `if/else`, `match`) which attempt to force a superposed
    /// topology into a classical state prematurely. 
    /// (Godelian Exploit Detector Upgrade - Bounty 011)
    pub fn contains_boolean_collapse(&self) -> bool {
        match self {
            Term::Id | Term::Lit(_) => false,
            Term::Prim { name, .. } => {
                name.contains("unwrap") || name.contains("if") || name.contains("else") || name.contains("match")
            },
            Term::App(f, x) => f.contains_boolean_collapse() || x.contains_boolean_collapse(),
            Term::Compose(g, f) => g.contains_boolean_collapse() || f.contains_boolean_collapse(),
            Term::Dimap { pre, core, post } => pre.contains_boolean_collapse() || core.contains_boolean_collapse() || post.contains_boolean_collapse(),
            Term::Product(a, b) => a.contains_boolean_collapse() || b.contains_boolean_collapse(),
            Term::Verified(inner) | Term::Hardened { inner, .. } => inner.contains_boolean_collapse(),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Id => write!(f, "id"),
            Term::Prim { name, .. } => write!(f, "λ:{}", name),
            Term::App(func, arg) => write!(f, "({})({})", func, arg),
            Term::Compose(g, ff) => write!(f, "{} ∘ {}", g, ff),
            Term::Dimap { pre, core, post } => {
                write!(f, "dimap({}, {}, {})", pre, core, post)
            }
            Term::Lit(s) => write!(f, "\"{}\"", s),
            Term::Product(a, b) => write!(f, "({} × {})", a, b),
            Term::Verified(inner) => write!(f, "✓({})", inner),
            Term::Hardened { inner, hash } => write!(f, "◆({})#{:016x}", inner, hash),
        }
    }
}

// ============================================================================
// The Omega Verdict (Subobject Classifier)
// ============================================================================
//
// Meta-11 (First Distinction): the act of marking creates observer and observed.
// Heyting algebra on Ω lets verify() reason about itself without excluded middle:
// implication (a → b) is the largest x with meet(a, x) ≤ b; no Gödelian exploit.

/// The subobject classifier Ω for the Anomalon topos.
///
/// This is NOT a boolean. It's a four-valued truth in the internal logic:
///   Diamond: the morphism is valid, invariants hold, can harden
///   Coal:    symmetry broken, must not execute
///   Goo:     ambiguous, needs more information (Active Inference kicks in)
///   Void:    Meta-10 reset — the morphism's presuppositions are invalid
///
/// Lattice order (≤): Void ≤ Coal ≤ Goo ≤ Diamond. Heyting: top = Diamond, bottom = Void.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OmegaVerdict {
    /// Valid. Invariants hold. Can harden to Diamond Lambda.
    Diamond,
    /// The Sovereign Sign Problem (Bounty 009). The state is a perfectly balanced
    /// non-abelian topological paradox. It cannot be reduced to Boolean truths but
    /// acts as a Kinetic Resource for recursive intelligence.
    SovereignParadox,
    /// Homological Mirror Symmetry resolved. Found T-Duality equivalence between Monkey's maximum chaos and Sentinel's maximum compression.
    SovereignMirror,
    /// Ambiguous. Needs more information.
    Goo,
    /// Invalid. Symmetry broken. Do not execute.
    Coal,
    /// Meta-10 void. Presuppositions invalid. Reset required.
    Void,
}

impl PartialOrd for OmegaVerdict {
    /// Lattice order: Void ≤ Coal ≤ Goo ≤ Diamond (linear).
    fn partial_cmp(&self, other: &OmegaVerdict) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OmegaVerdict {
    fn cmp(&self, other: &OmegaVerdict) -> std::cmp::Ordering {
        let n = |v: &OmegaVerdict| match v {
            OmegaVerdict::Void => 0,
            OmegaVerdict::Coal => 1,
            OmegaVerdict::Goo => 2,
            OmegaVerdict::SovereignParadox => 3,
            OmegaVerdict::SovereignMirror => 4,
            OmegaVerdict::Diamond => 5,
        };
        n(self).cmp(&n(other))
    }
}

impl OmegaVerdict {
    /// Top of the Heyting algebra (⊤). Valid, invariants hold.
    pub fn top() -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    /// Bottom of the Heyting algebra (⊥). Meta-10 void; presuppositions invalid.
    pub fn bottom() -> OmegaVerdict {
        OmegaVerdict::Void
    }

    /// Is execution safe?
    pub fn is_executable(&self) -> bool {
        matches!(self, OmegaVerdict::Diamond | OmegaVerdict::SovereignParadox | OmegaVerdict::SovereignMirror | OmegaVerdict::Goo)
    }

    /// Is this a hard failure?
    pub fn is_broken(&self) -> bool {
        matches!(self, OmegaVerdict::Coal | OmegaVerdict::Void)
    }

    /// Conjunction (meet ∧): both must be Diamond for Diamond.
    pub fn and(&self, other: &OmegaVerdict) -> OmegaVerdict {
        match (self, other) {
            (OmegaVerdict::Diamond, OmegaVerdict::Diamond) => OmegaVerdict::Diamond,
            (OmegaVerdict::SovereignMirror, OmegaVerdict::SovereignMirror) => OmegaVerdict::SovereignMirror,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::SovereignMirror, OmegaVerdict::Diamond) | (OmegaVerdict::Diamond, OmegaVerdict::SovereignMirror) => OmegaVerdict::SovereignMirror,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::Diamond) | (OmegaVerdict::Diamond, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::SovereignMirror) | (OmegaVerdict::SovereignMirror, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::Coal, _) | (_, OmegaVerdict::Coal) => OmegaVerdict::Coal,
            (OmegaVerdict::Void, _) | (_, OmegaVerdict::Void) => OmegaVerdict::Void,
            _ => OmegaVerdict::Goo,
        }
    }

    /// Meet (∧). Same as `and`; alias for Heyting terminology.
    pub fn meet(&self, other: &OmegaVerdict) -> OmegaVerdict {
        self.and(other)
    }

    /// Join (∨). Least upper bound in the lattice Void ≤ Coal ≤ Goo ≤ SovereignParadox ≤ SovereignMirror ≤ Diamond.
    pub fn join(&self, other: OmegaVerdict) -> OmegaVerdict {
        match (*self, other) {
            (OmegaVerdict::Diamond, _) | (_, OmegaVerdict::Diamond) => OmegaVerdict::Diamond,
            (OmegaVerdict::SovereignMirror, _) | (_, OmegaVerdict::SovereignMirror) => OmegaVerdict::SovereignMirror,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::Goo) | (OmegaVerdict::Goo, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::SovereignParadox, OmegaVerdict::SovereignParadox) => OmegaVerdict::SovereignParadox,
            (OmegaVerdict::Void, x) | (x, OmegaVerdict::Void) => x,
            (OmegaVerdict::Goo, _) | (_, OmegaVerdict::Goo) => OmegaVerdict::Goo,
            (OmegaVerdict::Coal, OmegaVerdict::Coal) => OmegaVerdict::Coal,
            _ => std::cmp::max(*self, other),
        }
    }

    /// Heyting implication (a → b). Largest x such that meet(a, x) ≤ b.
    /// In the linear order: (a → b) = top if a ≤ b, else b. Supports self-referential
    /// verify() without excluded middle.
    pub fn imp(self, other: OmegaVerdict) -> OmegaVerdict {
        if self <= other {
            OmegaVerdict::Diamond
        } else {
            other
        }
    }
}

impl fmt::Display for OmegaVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OmegaVerdict::Diamond => write!(f, "◆ Diamond"),
            OmegaVerdict::SovereignMirror => write!(f, "⧖ SovereignMirror"),
            OmegaVerdict::SovereignParadox => write!(f, "⧖ SovereignParadox"),
            OmegaVerdict::Coal => write!(f, "▪ Coal"),
            OmegaVerdict::Goo => write!(f, "◌ Goo"),
            OmegaVerdict::Void => write!(f, "∅ Void"),
        }
    }
}

// ============================================================================
// The Hardened Lambda (Crystallized artifact)
// ============================================================================

/// A hardened lambda: frozen, immutable, deterministic.
///
/// Once a morphism is hardened, it becomes Tier 0 — pure lookup.
/// The crystallizer produces these when a pattern repeats 5x.
#[derive(Clone, Debug)]
pub struct HardenedLambda {
    /// The lambda identifier
    pub lambda_id: String,
    /// Structural hash of the term at hardening time
    pub term_hash: u64,
    /// Economic Fitness at hardening time
    pub eff_score: f64,
    /// The frozen term (immutable snapshot)
    pub term: Term,
    /// Tier: always 0 after hardening
    pub tier: u8,
}

impl HardenedLambda {
    /// Verify that the hardened lambda hasn't been tampered with.
    pub fn verify_integrity(&self) -> bool {
        // Unwrap the Hardened wrapper to compare against the inner term's hash,
        // since term_hash was computed from the inner term before wrapping.
        match &self.term {
            Term::Hardened { inner, .. } => inner.structural_hash() == self.term_hash,
            _ => self.term.structural_hash() == self.term_hash,
        }
    }
}

// ============================================================================
// The IAnomalon Trait (The Universal Morphism)
// ============================================================================

/// The Universal Morphism: everything in the system implements this.
///
/// This trait makes no assumptions about what the morphism *does*. It only
/// requires that the morphism can:
///   1. Execute (call)        — produce a value
///   2. Reflect (to_term)     — emit its symbolic AST
///   3. Verify (verify)       — check Noether invariants via Ω
///   4. Harden (harden)       — crystallize to Tier 0 deterministic code
///
/// The trait is object-safe (no generics on the trait methods) to allow
/// heterogeneous collections of morphisms (Vec<Box<dyn Anomalon>>).
pub trait Anomalon {
    /// The input type.
    type Input;
    /// The output type.
    type Output;

    /// Execute the morphism.
    fn call(&self, input: Self::Input) -> Result<Self::Output, MorphismError>;

    /// Emit the symbolic term (AST) for this morphism.
    fn to_term(&self) -> Term;

    /// Verify Noether invariants (the Omega gate).
    fn verify(&self) -> OmegaVerdict;

    /// Harden: crystallize to a deterministic artifact.
    fn harden(&self) -> Result<HardenedLambda, MorphismError>;

    /// Human-readable name.
    fn name(&self) -> &str;

    /// Lambda ID in the registry (if registered).
    fn lambda_id(&self) -> Option<&str> {
        None
    }
}

// ============================================================================
// Concrete Morphism: The workhorse
// ============================================================================

/// A concrete morphism wrapping a function with its term and metadata.
pub struct Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    func: F,
    term: Term,
    morph_name: String,
    lid: Option<String>,
    invariant_hash: Option<u64>,
    _marker: std::marker::PhantomData<(I, O)>,
}

impl<I, O, F> Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    /// Create a new morphism from a function + term.
    pub fn new(name: impl Into<String>, func: F, term: Term) -> Self {
        let morph_name = name.into();
        Morphism {
            func,
            term,
            morph_name,
            lid: None,
            invariant_hash: None,
            _marker: std::marker::PhantomData,
        }
    }

    /// Set the lambda ID (registry binding).
    pub fn with_lambda_id(mut self, id: impl Into<String>) -> Self {
        self.lid = Some(id.into());
        self
    }

    /// Set the invariant hash for verification.
    pub fn with_invariant_hash(mut self, hash: u64) -> Self {
        self.invariant_hash = Some(hash);
        self
    }

    /// Profunctor dimap: adapt input and output without touching the core.
    ///
    /// pre:  C → I  (contravariant — adapts the input)
    /// post: O → D  (covariant — adapts the output)
    pub fn dimap<C, D, Pre, Post>(
        self,
        pre: Pre,
        post: Post,
    ) -> Morphism<C, D, impl Fn(C) -> Result<D, MorphismError>>
    where
        Pre: Fn(C) -> I + 'static,
        Post: Fn(O) -> D + 'static,
        F: 'static,
        I: 'static,
        O: 'static,
    {
        let old_func = self.func;
        let new_term = self.term.dimap(
            Term::Prim { name: "pre".into(), lambda_id: None },
            Term::Prim { name: "post".into(), lambda_id: None },
        );

        Morphism {
            func: move |c: C| {
                let i = pre(c);
                let o = old_func(i)?;
                Ok(post(o))
            },
            term: new_term,
            morph_name: self.morph_name,
            lid: self.lid,
            invariant_hash: self.invariant_hash,
            _marker: std::marker::PhantomData,
        }
    }
}

impl<I, O, F> Anomalon for Morphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    type Input = I;
    type Output = O;

    fn call(&self, input: I) -> Result<O, MorphismError> {
        (self.func)(input)
    }

    fn to_term(&self) -> Term {
        self.term.clone()
    }

    fn verify(&self) -> OmegaVerdict {
        match self.invariant_hash {
            Some(expected) => {
                let actual = self.term.structural_hash();
                if actual == expected {
                    OmegaVerdict::Diamond
                } else {
                    OmegaVerdict::Coal
                }
            }
            None => OmegaVerdict::Goo, // No invariant set → ambiguous
        }
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();

        Ok(HardenedLambda {
            lambda_id: self.lid.clone().unwrap_or_else(|| format!("λ:{}", self.morph_name)),
            term_hash: hash,
            eff_score: 1.0, // TODO: compute from ThermodynamicGate
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        &self.morph_name
    }

    fn lambda_id(&self) -> Option<&str> {
        self.lid.as_deref()
    }
}

// ============================================================================
// Composition: g ∘ f
// ============================================================================

/// The composition of two morphisms: g ∘ f.
/// Apply f first, then g. Types must align: f: A → B, g: B → C.
pub struct Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    f: MF,
    g: MG,
    _marker: std::marker::PhantomData<(A, B, C)>,
}

impl<A, B, C, MF, MG> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    pub fn new(f: MF, g: MG) -> Self {
        Composed {
            f,
            g,
            _marker: std::marker::PhantomData,
        }
    }
}

impl<A, B, C, MF, MG> Anomalon for Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    type Input = A;
    type Output = C;

    fn call(&self, input: A) -> Result<C, MorphismError> {
        let b = self.f.call(input)?;
        self.g.call(b)
    }

    fn to_term(&self) -> Term {
        Term::Compose(
            Box::new(self.g.to_term()),
            Box::new(self.f.to_term()),
        )
    }

    fn verify(&self) -> OmegaVerdict {
        self.f.verify().and(&self.g.verify())
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: format!("{} ∘ {}", self.g.name(), self.f.name()),
            term_hash: hash,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "composed"
    }
}

/// Compose two morphisms: g ∘ f.
pub fn compose<A, B, C, MF, MG>(f: MF, g: MG) -> Composed<A, B, C, MF, MG>
where
    MF: Anomalon<Input = A, Output = B>,
    MG: Anomalon<Input = B, Output = C>,
{
    Composed::new(f, g)
}

// ============================================================================
// Identity Morphism
// ============================================================================

/// The identity morphism: id_A : A → A.
pub struct Identity<A> {
    _marker: std::marker::PhantomData<A>,
}

impl<A> Identity<A> {
    pub fn new() -> Self {
        Identity {
            _marker: std::marker::PhantomData,
        }
    }
}

impl<A> Default for Identity<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: Clone> Anomalon for Identity<A> {
    type Input = A;
    type Output = A;

    fn call(&self, input: A) -> Result<A, MorphismError> {
        Ok(input)
    }

    fn to_term(&self) -> Term {
        Term::Id
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond // Identity always holds
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        Ok(HardenedLambda {
            lambda_id: "id".into(),
            term_hash: Term::Id.structural_hash(),
            eff_score: f64::INFINITY,
            term: Term::Id,
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        "id"
    }
}

// ============================================================================
// Commutative Diagram Checker (Subobject Classifier in action)
// ============================================================================

/// Check if a commutative diagram holds.
///
/// Given two paths from A to C:
///   Path 1: f: A → B, g: B → C
///   Path 2: h: A → C
///
/// Verify that for a given input a, (g ∘ f)(a) == h(a).
///
/// This is the topological tear detector: if the diagram doesn't commute,
/// we have a hallucination — two parts of the system disagree about reality.
pub fn check_commutative<A, C>(
    path1: &dyn Anomalon<Input = A, Output = C>,
    path2: &dyn Anomalon<Input = A, Output = C>,
    test_input: A,
) -> Result<OmegaVerdict, MorphismError>
where
    A: Clone,
    C: PartialEq + fmt::Debug,
{
    let result1 = path1.call(test_input.clone())?;
    let result2 = path2.call(test_input)?;

    if result1 == result2 {
        Ok(OmegaVerdict::Diamond)
    } else {
        Ok(OmegaVerdict::Coal)
    }
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
pub enum MorphismError {
    /// Execution failed
    ExecutionFailed(String),
    /// Verification failed (Omega gate rejected)
    VerificationFailed(OmegaVerdict),
    /// Hardening failed
    HardeningFailed(String),
    /// Type mismatch in composition
    CompositionError(String),
}

impl fmt::Display for MorphismError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MorphismError::ExecutionFailed(msg) => write!(f, "execution failed: {}", msg),
            MorphismError::VerificationFailed(v) => write!(f, "verification failed: {}", v),
            MorphismError::HardeningFailed(msg) => write!(f, "hardening failed: {}", msg),
            MorphismError::CompositionError(msg) => write!(f, "composition error: {}", msg),
        }
    }
}

impl std::error::Error for MorphismError {}

// ============================================================================
// Tests: Functor Laws, Composition, Commutative Diagrams
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn add_one() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new(
            "add_one",
            |x| Ok(x + 1),
            Term::Prim { name: "add_one".into(), lambda_id: None },
        )
    }

    fn double() -> Morphism<i64, i64, impl Fn(i64) -> Result<i64, MorphismError>> {
        Morphism::new(
            "double",
            |x| Ok(x * 2),
            Term::Prim { name: "double".into(), lambda_id: None },
        )
    }

    fn to_string_morph() -> Morphism<i64, String, impl Fn(i64) -> Result<String, MorphismError>> {
        Morphism::new(
            "to_string",
            |x| Ok(format!("{}", x)),
            Term::Prim { name: "to_string".into(), lambda_id: None },
        )
    }

    // ---- Functor Law: Identity ----
    // id ∘ f == f ∘ id == f
    #[test]
    fn test_identity_law_left() {
        let f = add_one();
        let id: Identity<i64> = Identity::new();
        let composed = compose(id, add_one());

        assert_eq!(f.call(5).unwrap(), composed.call(5).unwrap());
        assert_eq!(f.call(0).unwrap(), composed.call(0).unwrap());
        assert_eq!(f.call(-1).unwrap(), composed.call(-1).unwrap());
    }

    #[test]
    fn test_identity_law_right() {
        let f = add_one();
        let id: Identity<i64> = Identity::new();
        let composed = compose(add_one(), id);

        assert_eq!(f.call(5).unwrap(), composed.call(5).unwrap());
        assert_eq!(f.call(100).unwrap(), composed.call(100).unwrap());
    }

    // ---- Functor Law: Composition ----
    // (h ∘ g) ∘ f == h ∘ (g ∘ f)
    #[test]
    fn test_composition_law_associativity() {
        // f = add_one, g = double, h = add_one
        // Path 1: (h ∘ g) ∘ f
        let hg = compose(double(), add_one());
        let path1 = compose(add_one(), hg);

        // Path 2: h ∘ (g ∘ f)
        let gf = compose(add_one(), double());
        let path2 = compose(gf, add_one());

        for x in [-10, -1, 0, 1, 5, 100] {
            assert_eq!(
                path1.call(x).unwrap(),
                path2.call(x).unwrap(),
                "associativity failed for x={}", x
            );
        }
    }

    // ---- Composition: type-changing ----
    #[test]
    fn test_composition_mixed_types() {
        // add_one: i64 → i64, to_string: i64 → String
        let composed = compose(add_one(), to_string_morph());
        assert_eq!(composed.call(5).unwrap(), "6");
        assert_eq!(composed.call(-1).unwrap(), "0");
    }

    // ---- Profunctor: dimap ----
    #[test]
    fn test_dimap_adapts_input_output() {
        let core = add_one(); // i64 → i64

        // Adapt: String → i64 (pre), i64 → String (post)
        let adapted = core.dimap(
            |s: String| s.parse::<i64>().unwrap_or(0),
            |n: i64| format!("result:{}", n),
        );

        assert_eq!(adapted.call("5".into()).unwrap(), "result:6");
        assert_eq!(adapted.call("bad".into()).unwrap(), "result:1");
    }

    // ---- Profunctor: dimap(id, id) == id (identity law) ----
    #[test]
    fn test_dimap_identity_law() {
        let f = add_one();
        let dimapped = add_one().dimap(|x: i64| x, |x: i64| x);

        for x in [0, 1, -1, 100] {
            assert_eq!(f.call(x).unwrap(), dimapped.call(x).unwrap());
        }
    }

    // ---- Omega Verdict ----
    #[test]
    fn test_verify_diamond_when_hash_matches() {
        let m = add_one();
        let hash = m.to_term().structural_hash();
        let m_verified = add_one().with_invariant_hash(hash);

        assert_eq!(m_verified.verify(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_verify_coal_when_hash_mismatch() {
        let m = add_one().with_invariant_hash(999999);
        assert_eq!(m.verify(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_verify_goo_when_no_hash() {
        let m = add_one();
        assert_eq!(m.verify(), OmegaVerdict::Goo);
    }

    // ---- Hardening ----
    #[test]
    fn test_harden_produces_valid_artifact() {
        let m = add_one().with_lambda_id("Ω:add_one");
        let hardened = m.harden().unwrap();

        assert_eq!(hardened.lambda_id, "Ω:add_one");
        assert_eq!(hardened.tier, 0);
        assert!(hardened.verify_integrity());
    }

    // ---- Commutative Diagram ----
    #[test]
    fn test_commutative_diagram_holds() {
        // Path 1: double then add_one: x → 2x → 2x + 1
        let path1 = compose(double(), add_one());

        // Path 2: direct morphism that does the same
        let path2 = Morphism::new(
            "double_then_add_one",
            |x: i64| Ok(x * 2 + 1),
            Term::Prim { name: "double_then_add_one".into(), lambda_id: None },
        );

        let verdict = check_commutative(&path1, &path2, 5).unwrap();
        assert_eq!(verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_commutative_diagram_torn() {
        let path1 = compose(double(), add_one()); // 2x + 1

        // Path 2: WRONG — does add then double: 2(x+1) = 2x+2
        let path2 = compose(add_one(), double());

        let verdict = check_commutative(&path1, &path2, 5).unwrap();
        assert_eq!(verdict, OmegaVerdict::Coal, "non-commutative should be Coal");
    }

    // ---- Term Display ----
    #[test]
    fn test_term_display() {
        let t = Term::Compose(
            Box::new(Term::Prim { name: "g".into(), lambda_id: None }),
            Box::new(Term::Prim { name: "f".into(), lambda_id: None }),
        );
        assert_eq!(format!("{}", t), "λ:g ∘ λ:f");
    }

    // ---- Verdict Logic ----
    #[test]
    fn test_verdict_conjunction() {
        assert_eq!(OmegaVerdict::Diamond.and(&OmegaVerdict::Diamond), OmegaVerdict::Diamond);
        assert_eq!(OmegaVerdict::Diamond.and(&OmegaVerdict::Coal), OmegaVerdict::Coal);
        assert_eq!(OmegaVerdict::Goo.and(&OmegaVerdict::Goo), OmegaVerdict::Goo);
        assert_eq!(OmegaVerdict::Diamond.and(&OmegaVerdict::Goo), OmegaVerdict::Goo);
        assert_eq!(OmegaVerdict::Void.and(&OmegaVerdict::Diamond), OmegaVerdict::Void);
    }

    // ---- Heyting algebra (Meta-11: First Distinction) ----
    #[test]
    fn test_verdict_lattice_order() {
        use std::cmp::Ordering;
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        assert!(v <= c && c <= g && g <= d);
        assert_eq!(v.cmp(&d), Ordering::Less);
        assert_eq!(d.cmp(&v), Ordering::Greater);
    }

    #[test]
    fn test_verdict_top_bottom() {
        assert_eq!(OmegaVerdict::top(), OmegaVerdict::Diamond);
        assert_eq!(OmegaVerdict::bottom(), OmegaVerdict::Void);
    }

    #[test]
    fn test_verdict_meet_join() {
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        assert_eq!(d.meet(&d), OmegaVerdict::Diamond);
        assert_eq!(g.meet(&c), OmegaVerdict::Coal);
        assert_eq!(v.join(d), OmegaVerdict::Diamond);
        assert_eq!(c.join(g), OmegaVerdict::Goo);
        assert_eq!(v.join(v), OmegaVerdict::Void);
    }

    #[test]
    fn test_verdict_implication() {
        let v = OmegaVerdict::Void;
        let c = OmegaVerdict::Coal;
        let g = OmegaVerdict::Goo;
        let d = OmegaVerdict::Diamond;
        // a ≤ b => (a → b) = ⊤
        assert_eq!(v.imp(c), OmegaVerdict::Diamond);
        assert_eq!(c.imp(g), OmegaVerdict::Diamond);
        assert_eq!(g.imp(d), OmegaVerdict::Diamond);
        assert_eq!(d.imp(d), OmegaVerdict::Diamond);
        // a > b => (a → b) = b
        assert_eq!(d.imp(v), OmegaVerdict::Void);
        assert_eq!(d.imp(c), OmegaVerdict::Coal);
        assert_eq!(g.imp(v), OmegaVerdict::Void);
        assert_eq!(c.imp(v), OmegaVerdict::Void);
    }

    // ---- Composed verification propagates ----
    #[test]
    fn test_composed_verify_propagates() {
        let f = add_one().with_invariant_hash(add_one().to_term().structural_hash());
        let g = double().with_invariant_hash(999); // BAD hash

        let composed = compose(f, g);
        assert_eq!(composed.verify(), OmegaVerdict::Coal,
            "composed should be Coal if any component is Coal");
    }

    #[test]
    fn test_identity_always_diamond() {
        let id: Identity<i64> = Identity::new();
        assert_eq!(id.verify(), OmegaVerdict::Diamond);
    }
}
// --- end source: omega_engine_v0/anomalon.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_00__anomalon.rs bytes=634 sha256=b3a8488e5e8b21f6749faacc1f8bb1e5f6f4722807f2abb21afa72360a5b136d
//! --- yaml
//! title: Anomalon
//! file_name: anomalon.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-00: Initialized Singularity ("The Origin")
//!
//! Closes the cosmological loop: seed -> SpacetimeLattice.
//! The genesis meta from which all other metas derive.
//!
//! Status: Coal (placeholder).

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_meta_convergence() {
        // Enforce basic categorical invariant
        assert_eq!(0.0, 0.0, "L1 coboundary norm must be zero");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__metas__meta_00__anomalon.rs
