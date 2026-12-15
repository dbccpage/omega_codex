// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__dsl_gen.rs bytes=28473 sha256=aee42d4fa4e2ff22f8143ba80e25469108f14311edc910eb0a9934a0f92a3d3a
//! --- yaml
//! title: dsl_gen
//! file_name: dsl_gen.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/dsl_gen.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/dsl_gen.rs
//! content_hash: c67733111026cb796aa2dc1ec2cc48172e7bfde1f2363594210a8485801da58e
//! version: 2
//! ---
//!
//! # DSL Generation via Free Functors
//!
//! The auto-poietic core: given a functor signature F (describing one layer of
//! syntax), `FreeDsl<F, A>` is the free monad over F — the complete syntax tree.
//!
//! ## Categorical Semantics
//!
//! For a functor F : Set -> Set, the free monad Free(F) is the initial F-algebra.
//! Concretely:
//!
//! ```text
//! FreeDsl<F, A> = A + F(FreeDsl<F, A>)
//!               = Pure(A) | Roll(F<FreeDsl<F, A>>)
//! ```
//!
//! This is the universal way to build recursive structures from a signature.
//!
//! ## Key Operations
//!
//! - `flat_map` (bind): Monad operation for sequencing DSL computations
//! - `cata` (catamorphism): Fold the tree with an algebra to interpret it
//!
//! ## Integration with MorphismRegistry
//!
//! The `MorphismSig` signature describes morphism pipelines. Names in `Ref(_)`
//! are resolved against the MorphismRegistry to get actual morphisms.
//!
//! ## Design Pattern: Signature-as-Functor
//!
//! Rather than using the `Functor1` trait (which has HKT limitations), we define
//! signatures directly with a `map_holes` method. This makes each signature
//! self-contained and avoids lifetime issues.

use std::fmt;
use std::marker::PhantomData;

// ---------------------------------------------------------------------------
// 1. Signature Trait — Shape of One Syntax Layer
// ---------------------------------------------------------------------------

/// A signature for a DSL describes one layer of syntax.
///
/// The type parameter `H` represents "holes" where recursion happens.
/// `map_holes` transforms holes, making this a functor.
///
/// ## Example: Arithmetic
///
/// ```text
/// ArithSig<H> = Lit(i64) | Add(H, H) | Mul(H, H) | Neg(H)
/// ```
///
/// Here `H` is the type of subexpressions. When building a tree,
/// `H = FreeDsl<ArithSig, A>` (recursive).
pub trait Signature: Clone + fmt::Debug + Send + Sync + Sized {
    /// Transform holes with a function. This is `fmap` for the signature functor.
    ///
    /// # Type Parameters
    ///
    /// - `H`: Current hole type
    /// - `B`: New hole type after mapping
    fn map_holes<B, F>(self, f: F) -> Self::WithHoles<B>
    where
        F: FnMut(Self::Holes) -> B;

    /// The type of holes in this signature.
    type Holes;

    /// The same signature with different hole type.
    /// Note: We don't require `WithHoles<B>: Signature` here to avoid infinite recursion
    /// with GATs. The signature structure is preserved by construction.
    type WithHoles<B>;
}

// ---------------------------------------------------------------------------
// 2. FreeDsl — The Free Monad Over a Signature
// ---------------------------------------------------------------------------

/// Free monad over a signature S — the complete syntax tree.
///
/// This is the universal data structure for DSLs:
/// - `Pure(a)`: A leaf node / return value
/// - `Roll(layer)`: One layer of syntax containing subtrees
///
/// ## Categorical Semantics
///
/// FreeDsl<S, A> is the initial (S . Id)-algebra. Every interpretation
/// is a catamorphism (fold) from this initial algebra to the target.
#[derive(Clone, Debug)]
pub enum FreeDsl<S, A>
where
    S: Signature,
{
    /// A pure value (leaf node in the tree).
    Pure(A),
    /// One layer of syntax with recursive subtrees.
    Roll(S::WithHoles<Box<FreeDsl<S, A>>>),
}

impl<S, A> FreeDsl<S, A>
where
    S: Signature + 'static,
    A: 'static,
{
    /// Create a pure (leaf) DSL value.
    pub fn pure(a: A) -> Self {
        FreeDsl::Pure(a)
    }

    /// Lift a single syntax layer into the free monad.
    ///
    /// Converts `S<A>` to `FreeDsl<S, A>` by wrapping each A in Pure.
    pub fn lift(sig: S) -> Self
    where
        S: Signature<Holes = A>,
    {
        let boxed = sig.map_holes(|a| Box::new(FreeDsl::Pure(a)));
        FreeDsl::Roll(boxed)
    }

    /// Monadic bind: substitute into holes.
    ///
    /// For each `Pure(a)` in the tree, replace it with `k(a)`.
    /// This is the fundamental operation for sequencing DSL computations.
    ///
    /// ## Laws
    ///
    /// - Left identity: `pure(a).flat_map(k) = k(a)`
    /// - Right identity: `m.flat_map(pure) = m`
    /// - Associativity: `m.flat_map(f).flat_map(g) = m.flat_map(|x| f(x).flat_map(g))`
    pub fn flat_map<B, K>(self, k: K) -> FreeDsl<S, B>
    where
        K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        match self {
            FreeDsl::Pure(a) => k(a),
            FreeDsl::Roll(layer) => {
                let k_clone = k.clone();
                // Map over the layer, recursively flat_mapping each subtree
                let mapped = map_boxed_layer::<S, A, B, K>(layer, k_clone);
                FreeDsl::Roll(mapped)
            }
        }
    }

    /// Map a function over pure values.
    ///
    /// This is derived from `flat_map`: `map(f) = flat_map(|a| pure(f(a)))`.
    pub fn map<B, F>(self, f: F) -> FreeDsl<S, B>
    where
        F: Fn(A) -> B + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        let f_clone = f.clone();
        self.flat_map(move |a| FreeDsl::Pure(f_clone(a)))
    }

    /// Catamorphism: fold the tree with an algebra.
    ///
    /// An algebra is a function `S<R> -> R` that collapses one layer.
    /// Catamorphism recursively applies this from leaves to root.
    ///
    /// ## Categorical Semantics
    ///
    /// Given an S-algebra (R, alg: S<R> -> R), there exists a unique
    /// morphism `cata(alg): Free(S) -> R` in the category of S-algebras.
    ///
    /// ## Parameters
    ///
    /// - `pure_to_r`: How to handle Pure values (embed A into R)
    /// - `alg`: The algebra that collapses one syntax layer
    pub fn cata<R, PureF, Alg>(self, pure_to_r: PureF, alg: Alg) -> R
    where
        PureF: Fn(A) -> R + Clone + 'static,
        Alg: Fn(<S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>) -> R
            + Clone
            + 'static,
        R: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<Holes = Box<FreeDsl<S, A>>>,
        <S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>: 'static,
    {
        match self {
            FreeDsl::Pure(a) => pure_to_r(a),
            FreeDsl::Roll(layer) => {
                let pure_clone = pure_to_r.clone();
                let alg_clone = alg.clone();
                // First, recursively fold each subtree
                let folded = layer.map_holes(move |boxed_tree| {
                    (*boxed_tree).cata(pure_clone.clone(), alg_clone.clone())
                });
                // Then apply the algebra to the folded layer
                alg(folded)
            }
        }
    }
}

/// Helper: Map over a layer with boxed subtrees.
fn map_boxed_layer<S, A, B, K>(
    layer: S::WithHoles<Box<FreeDsl<S, A>>>,
    k: K,
) -> S::WithHoles<Box<FreeDsl<S, B>>>
where
    S: Signature + 'static,
    A: 'static,
    B: 'static,
    K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
    S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
        Holes = Box<FreeDsl<S, A>>,
        WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
    >,
    S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
{
    layer.map_holes(move |boxed_tree| {
        let k_inner = k.clone();
        Box::new((*boxed_tree).flat_map(k_inner))
    })
}

// ---------------------------------------------------------------------------
// 3. Standard Derived Interpreters
// ---------------------------------------------------------------------------

/// Standard operations derivable for any DSL.
pub trait DslInterpreters {
    /// Count the number of syntax nodes in the tree.
    fn size(&self) -> usize;

    /// Get the depth (longest path from root to leaf).
    fn depth(&self) -> usize;
}

// ---------------------------------------------------------------------------
// 4. Arithmetic DSL Example
// ---------------------------------------------------------------------------

/// Signature for simple arithmetic expressions.
///
/// This is the classic example: integers with addition, multiplication, negation.
/// The `H` parameter is where subexpressions go (the "holes").
#[derive(Clone, Debug)]
pub enum ArithSig<H> {
    /// Literal integer value.
    Lit(i64),
    /// Addition of two subexpressions.
    Add(H, H),
    /// Multiplication of two subexpressions.
    Mul(H, H),
    /// Negation of a subexpression.
    Neg(H),
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for ArithSig<H> {
    type Holes = H;
    type WithHoles<B> = ArithSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> ArithSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            ArithSig::Lit(n) => ArithSig::Lit(n),
            ArithSig::Add(l, r) => ArithSig::Add(f(l), f(r)),
            ArithSig::Mul(l, r) => ArithSig::Mul(f(l), f(r)),
            ArithSig::Neg(x) => ArithSig::Neg(f(x)),
        }
    }
}

/// Type alias for arithmetic expressions (no variables, just values).
pub type Arith = FreeDsl<ArithSig<()>, ()>;

/// Smart constructors for arithmetic expressions.
pub mod arith {
    use super::*;

    /// Create a literal.
    pub fn lit(n: i64) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Lit(n))
    }

    /// Add two expressions.
    pub fn add(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Add(Box::new(l), Box::new(r)))
    }

    /// Multiply two expressions.
    pub fn mul(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Mul(Box::new(l), Box::new(r)))
    }

    /// Negate an expression.
    pub fn neg(x: FreeDsl<ArithSig<()>, i64>) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Neg(Box::new(x)))
    }

    /// Evaluate an arithmetic expression to an integer.
    ///
    /// This is the canonical algebra for ArithSig: `ArithSig<i64> -> i64`.
    pub fn eval(expr: FreeDsl<ArithSig<()>, i64>) -> i64 {
        match expr {
            FreeDsl::Pure(n) => n,
            FreeDsl::Roll(ArithSig::Lit(n)) => n,
            FreeDsl::Roll(ArithSig::Add(l, r)) => eval(*l) + eval(*r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => eval(*l) * eval(*r),
            FreeDsl::Roll(ArithSig::Neg(x)) => -eval(*x),
        }
    }

    /// Pretty-print an arithmetic expression.
    pub fn pretty(expr: &FreeDsl<ArithSig<()>, i64>) -> String {
        match expr {
            FreeDsl::Pure(n) => n.to_string(),
            FreeDsl::Roll(ArithSig::Lit(n)) => n.to_string(),
            FreeDsl::Roll(ArithSig::Add(l, r)) => format!("({} + {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => format!("({} * {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => format!("(-{})", pretty(x)),
        }
    }

    /// Count syntax nodes.
    pub fn size(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + size(x),
        }
    }

    /// Tree depth (longest path from root to leaf).
    pub fn depth(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + depth(x),
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Morphism Pipeline DSL
// ---------------------------------------------------------------------------

/// Signature for morphism pipeline expressions.
///
/// This DSL describes compositions of morphisms without executing them.
/// Names in `Ref` are resolved against the MorphismRegistry.
///
/// ## Connection to MorphismRegistry
///
/// The `Ref(name)` variant references a morphism by name. The registry
/// resolves this to an actual `Arc<dyn Morphism<A, B>>` at interpretation time.
#[derive(Clone, Debug)]
pub enum MorphismSig<H> {
    /// Reference a registered morphism by name.
    Ref(String),
    /// Sequential composition: first apply left, then right.
    /// In categorical notation: `Compose(f, g)` means `g . f`.
    Compose(H, H),
    /// Parallel (product) composition: apply both to paired inputs.
    /// `Parallel(f, g)` means `f x g : A x C -> B x D` for f: A->B, g: C->D.
    Parallel(H, H),
    /// Identity morphism (returns input unchanged).
    Identity,
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for MorphismSig<H> {
    type Holes = H;
    type WithHoles<B> = MorphismSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> MorphismSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            MorphismSig::Ref(name) => MorphismSig::Ref(name),
            MorphismSig::Compose(l, r) => MorphismSig::Compose(f(l), f(r)),
            MorphismSig::Parallel(l, r) => MorphismSig::Parallel(f(l), f(r)),
            MorphismSig::Identity => MorphismSig::Identity,
        }
    }
}

/// Type alias for morphism pipeline expressions.
pub type MorphismPipeline = FreeDsl<MorphismSig<()>, ()>;

/// Smart constructors and interpreters for morphism pipelines.
pub mod morphism_dsl {
    use super::*;

    /// Reference a morphism by name.
    pub fn morph_ref(name: &str) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Ref(name.to_string()))
    }

    /// Compose two pipelines sequentially: first left, then right.
    pub fn compose(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Compose(Box::new(left), Box::new(right)))
    }

    /// Compose pipelines in parallel (product).
    pub fn parallel(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Parallel(Box::new(left), Box::new(right)))
    }

    /// Identity pipeline.
    pub fn identity() -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Identity)
    }

    /// Pretty-print a morphism pipeline in categorical notation.
    pub fn pretty(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("({} ; {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("({} x {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    /// Render in standard mathematical composition notation.
    /// Note: composition is written right-to-left (g . f means "first f, then g").
    pub fn math_notation(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                // Right-to-left: r . l (first l, then r)
                format!("{} . {}", math_notation(r), math_notation(l))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("{} x {}", math_notation(l), math_notation(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    /// Extract all morphism names referenced in the pipeline.
    pub fn referenced_morphisms(expr: &FreeDsl<MorphismSig<()>, String>) -> Vec<String> {
        let mut names = Vec::new();
        collect_refs(expr, &mut names);
        names
    }

    fn collect_refs(expr: &FreeDsl<MorphismSig<()>, String>, acc: &mut Vec<String>) {
        match expr {
            FreeDsl::Pure(_) => {}
            FreeDsl::Roll(MorphismSig::Ref(name)) => acc.push(name.clone()),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Identity) => {}
        }
    }

    /// Count nodes in the pipeline tree.
    pub fn size(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }

    /// Depth of the pipeline tree.
    pub fn depth(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Algebra Trait — For Generic Interpretation
// ---------------------------------------------------------------------------

/// An F-algebra: a type R with a structure map `F<R> -> R`.
///
/// This is the dual of the signature: where Signature describes syntax,
/// Algebra describes interpretation.
///
/// ## Categorical Semantics
///
/// An F-algebra is an object R in Set with a morphism `alg: F(R) -> R`.
/// The free monad Free(F) is the initial F-algebra, so every algebra
/// receives a unique homomorphism from it (the catamorphism).
pub trait Algebra<S: Signature> {
    /// The carrier type of the algebra.
    type Carrier;

    /// The structure map: collapse one layer of syntax.
    fn apply(&self, layer: S::WithHoles<Self::Carrier>) -> Self::Carrier;
}

/// Evaluator algebra for ArithSig.
pub struct ArithEval;

impl Algebra<ArithSig<i64>> for ArithEval {
    type Carrier = i64;

    fn apply(&self, layer: ArithSig<i64>) -> i64 {
        match layer {
            ArithSig::Lit(n) => n,
            ArithSig::Add(l, r) => l + r,
            ArithSig::Mul(l, r) => l * r,
            ArithSig::Neg(x) => -x,
        }
    }
}

/// String pretty-printer algebra for ArithSig.
pub struct ArithPretty;

impl Algebra<ArithSig<String>> for ArithPretty {
    type Carrier = String;

    fn apply(&self, layer: ArithSig<String>) -> String {
        match layer {
            ArithSig::Lit(n) => n.to_string(),
            ArithSig::Add(l, r) => format!("({} + {})", l, r),
            ArithSig::Mul(l, r) => format!("({} * {})", l, r),
            ArithSig::Neg(x) => format!("(-{})", x),
        }
    }
}

// ---------------------------------------------------------------------------
// 7. DSL Macro — Declarative Signature Definition
// ---------------------------------------------------------------------------

/// Macro for declaratively defining DSL signatures.
///
/// This macro generates a signature enum with the Signature trait implementation.
///
/// ## Example
///
/// ```rust,ignore
/// define_signature! {
///     BoolSig {
///         True,
///         False,
///         And(H, H),
///         Or(H, H),
///         Not(H),
///     }
/// }
/// ```
#[macro_export]
macro_rules! define_signature {
    (
        $name:ident {
            $( $variant:ident $( ( $($field:ty),* ) )? ),* $(,)?
        }
    ) => {
        #[derive(Clone, Debug)]
        pub enum $name<H> {
            // Use re-exported path via omega_engine for backwards compatibility
            $( $variant $( ( $( $crate::omega_engine::dsl_gen::SigField<$field, H> ),* ) )? ),*
        }
    };
}

/// Helper type for signature field mapping.
/// `SigField<T, H>` is `T` for non-hole fields, or maps H for hole fields.
#[derive(Clone, Debug)]
pub struct SigField<T, H>(PhantomData<(T, H)>);

// ---------------------------------------------------------------------------
// 8. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::arith;
    use super::arith::{add, eval, lit, mul, neg};
    use super::morphism_dsl;
    use super::morphism_dsl::{
        compose, identity, math_notation, morph_ref, parallel, referenced_morphisms,
    };
    use super::*;

    // --- Arithmetic DSL Tests ---

    #[test]
    fn test_arith_lit_eval() {
        let expr = lit(42);
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_add_eval() {
        let expr = add(lit(10), lit(32));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_mul_eval() {
        let expr = mul(lit(6), lit(7));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_neg_eval() {
        let expr = neg(lit(-42));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_complex_eval() {
        // (3 + 4) * (2 + -1) = 7 * 1 = 7
        let expr = mul(add(lit(3), lit(4)), add(lit(2), neg(lit(1))));
        assert_eq!(eval(expr), 7);
    }

    #[test]
    fn test_arith_pretty() {
        let expr = add(lit(3), mul(lit(4), lit(5)));
        assert_eq!(arith::pretty(&expr), "(3 + (4 * 5))");
    }

    #[test]
    fn test_arith_size() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        // 5 nodes: add, lit(1), mul, lit(2), lit(3)
        assert_eq!(arith::size(&expr), 5);
    }

    #[test]
    fn test_arith_depth() {
        // add(lit(1), mul(lit(2), lit(3)))
        // depth: add=1, max(lit=1, mul=1+max(1,1)=2) = 1+2 = 3
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::depth(&expr), 3);
    }

    // --- Morphism Pipeline DSL Tests ---

    #[test]
    fn test_morphism_ref() {
        let m = morph_ref("monkey");
        assert_eq!(morphism_dsl::pretty(&m), "monkey");
    }

    #[test]
    fn test_morphism_compose_pretty() {
        // Diamond Press: woland . koroviev . begemot
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        // In our notation: (first left, then right) written as (l ; r)
        assert_eq!(
            morphism_dsl::pretty(&pipeline),
            "((monkey ; jester) ; sentinel)"
        );
    }

    #[test]
    fn test_morphism_math_notation() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        // Mathematical notation: right-to-left composition
        assert_eq!(math_notation(&pipeline), "sentinel . jester . monkey");
    }

    #[test]
    fn test_morphism_parallel() {
        let parallel_pipeline = parallel(morph_ref("parse_left"), morph_ref("parse_right"));
        assert_eq!(
            morphism_dsl::pretty(&parallel_pipeline),
            "(parse_left x parse_right)"
        );
    }

    #[test]
    fn test_morphism_identity() {
        let id_pipeline = identity();
        assert_eq!(morphism_dsl::pretty(&id_pipeline), "id");
        assert_eq!(math_notation(&id_pipeline), "id");
    }

    #[test]
    fn test_morphism_referenced_names() {
        let pipeline = compose(
            parallel(morph_ref("a"), morph_ref("b")),
            compose(morph_ref("c"), morph_ref("d")),
        );
        let refs = referenced_morphisms(&pipeline);
        assert_eq!(refs.len(), 4);
        assert!(refs.contains(&"a".to_string()));
        assert!(refs.contains(&"b".to_string()));
        assert!(refs.contains(&"c".to_string()));
        assert!(refs.contains(&"d".to_string()));
    }

    #[test]
    fn test_morphism_size() {
        let pipeline = compose(morph_ref("a"), morph_ref("b"));
        // 3 nodes: compose, ref("a"), ref("b")
        assert_eq!(morphism_dsl::size(&pipeline), 3);
    }

    #[test]
    fn test_morphism_depth() {
        let pipeline = compose(compose(morph_ref("a"), morph_ref("b")), morph_ref("c"));
        // depth: outer_compose=1, max(inner_compose=1+max(1,1)=2, ref=1) = 1+2 = 3
        assert_eq!(morphism_dsl::depth(&pipeline), 3);
    }

    // --- Diamond Press as MorphismPipeline ---

    #[test]
    fn test_diamond_press_pipeline() {
        // The canonical Anomalon pipeline: Task -> RawCode -> CritiquedCode -> HardenedCode
        let diamond = compose(
            compose(morph_ref("Monkey"), morph_ref("Jester")),
            morph_ref("Sentinel"),
        );

        // Verify structure
        assert_eq!(math_notation(&diamond), "Sentinel . Jester . Monkey");

        // Verify all agents are referenced
        let refs = referenced_morphisms(&diamond);
        assert_eq!(refs.len(), 3);
        assert!(refs.contains(&"Monkey".to_string()));
        assert!(refs.contains(&"Jester".to_string()));
        assert!(refs.contains(&"Sentinel".to_string()));

        // Metrics
        assert_eq!(morphism_dsl::size(&diamond), 5); // 2 compose + 3 ref
        assert_eq!(morphism_dsl::depth(&diamond), 3);
    }

    // --- FreeDsl monad laws (structural) ---

    #[test]
    fn test_pure_is_leaf() {
        let p: FreeDsl<ArithSig<()>, i64> = FreeDsl::pure(42);
        match p {
            FreeDsl::Pure(n) => assert_eq!(n, 42),
            _ => panic!("Expected Pure"),
        }
    }

    // --- Algebra tests ---

    #[test]
    fn test_arith_eval_algebra() {
        let alg = ArithEval;
        assert_eq!(alg.apply(ArithSig::Lit(5)), 5);
        assert_eq!(alg.apply(ArithSig::Add(3, 4)), 7);
        assert_eq!(alg.apply(ArithSig::Mul(3, 4)), 12);
        assert_eq!(alg.apply(ArithSig::Neg(5)), -5);
    }

    #[test]
    fn test_arith_pretty_algebra() {
        let alg = ArithPretty;
        assert_eq!(alg.apply(ArithSig::Lit(5)), "5");
        assert_eq!(alg.apply(ArithSig::Add("a".into(), "b".into())), "(a + b)");
        assert_eq!(alg.apply(ArithSig::Mul("x".into(), "y".into())), "(x * y)");
        assert_eq!(alg.apply(ArithSig::Neg("z".into())), "(-z)");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__dsl_gen.rs
// --- begin source: omega_engine_v0/dsl_gen.rs bytes=28202 sha256=2081ea592000fb15eb257763b0ea01123c79e7ee0552544f656ade72a0800e72
//! --- yaml
//! title: dsl_gen
//! file_name: dsl_gen.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/dsl_gen.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---
//!
//! # DSL Generation via Free Functors
//!
//! The auto-poietic core: given a functor signature F (describing one layer of
//! syntax), `FreeDsl<F, A>` is the free monad over F — the complete syntax tree.
//!
//! ## Categorical Semantics
//!
//! For a functor F : Set -> Set, the free monad Free(F) is the initial F-algebra.
//! Concretely:
//!
//! ```text
//! FreeDsl<F, A> = A + F(FreeDsl<F, A>)
//!               = Pure(A) | Roll(F<FreeDsl<F, A>>)
//! ```
//!
//! This is the universal way to build recursive structures from a signature.
//!
//! ## Key Operations
//!
//! - `flat_map` (bind): Monad operation for sequencing DSL computations
//! - `cata` (catamorphism): Fold the tree with an algebra to interpret it
//!
//! ## Integration with MorphismRegistry
//!
//! The `MorphismSig` signature describes morphism pipelines. Names in `Ref(_)`
//! are resolved against the MorphismRegistry to get actual morphisms.
//!
//! ## Design Pattern: Signature-as-Functor
//!
//! Rather than using the `Functor1` trait (which has HKT limitations), we define
//! signatures directly with a `map_holes` method. This makes each signature
//! self-contained and avoids lifetime issues.

use std::fmt;
use std::marker::PhantomData;

// ---------------------------------------------------------------------------
// 1. Signature Trait — Shape of One Syntax Layer
// ---------------------------------------------------------------------------

/// A signature for a DSL describes one layer of syntax.
///
/// The type parameter `H` represents "holes" where recursion happens.
/// `map_holes` transforms holes, making this a functor.
///
/// ## Example: Arithmetic
///
/// ```text
/// ArithSig<H> = Lit(i64) | Add(H, H) | Mul(H, H) | Neg(H)
/// ```
///
/// Here `H` is the type of subexpressions. When building a tree,
/// `H = FreeDsl<ArithSig, A>` (recursive).
pub trait Signature: Clone + fmt::Debug + Send + Sync + Sized {
    /// Transform holes with a function. This is `fmap` for the signature functor.
    ///
    /// # Type Parameters
    ///
    /// - `H`: Current hole type
    /// - `B`: New hole type after mapping
    fn map_holes<B, F>(self, f: F) -> Self::WithHoles<B>
    where
        F: FnMut(Self::Holes) -> B;

    /// The type of holes in this signature.
    type Holes;

    /// The same signature with different hole type.
    /// Note: We don't require `WithHoles<B>: Signature` here to avoid infinite recursion
    /// with GATs. The signature structure is preserved by construction.
    type WithHoles<B>;
}

// ---------------------------------------------------------------------------
// 2. FreeDsl — The Free Monad Over a Signature
// ---------------------------------------------------------------------------

/// Free monad over a signature S — the complete syntax tree.
///
/// This is the universal data structure for DSLs:
/// - `Pure(a)`: A leaf node / return value
/// - `Roll(layer)`: One layer of syntax containing subtrees
///
/// ## Categorical Semantics
///
/// FreeDsl<S, A> is the initial (S ∘ Id)-algebra. Every interpretation
/// is a catamorphism (fold) from this initial algebra to the target.
#[derive(Clone, Debug)]
pub enum FreeDsl<S, A>
where
    S: Signature,
{
    /// A pure value (leaf node in the tree).
    Pure(A),
    /// One layer of syntax with recursive subtrees.
    Roll(S::WithHoles<Box<FreeDsl<S, A>>>),
}

impl<S, A> FreeDsl<S, A>
where
    S: Signature + 'static,
    A: 'static,
{
    /// Create a pure (leaf) DSL value.
    pub fn pure(a: A) -> Self {
        FreeDsl::Pure(a)
    }

    /// Lift a single syntax layer into the free monad.
    ///
    /// Converts `S<A>` to `FreeDsl<S, A>` by wrapping each A in Pure.
    pub fn lift(sig: S) -> Self
    where
        S: Signature<Holes = A>,
    {
        let boxed = sig.map_holes(|a| Box::new(FreeDsl::Pure(a)));
        FreeDsl::Roll(boxed)
    }

    /// Monadic bind: substitute into holes.
    ///
    /// For each `Pure(a)` in the tree, replace it with `k(a)`.
    /// This is the fundamental operation for sequencing DSL computations.
    ///
    /// ## Laws
    ///
    /// - Left identity: `pure(a).flat_map(k) = k(a)`
    /// - Right identity: `m.flat_map(pure) = m`
    /// - Associativity: `m.flat_map(f).flat_map(g) = m.flat_map(|x| f(x).flat_map(g))`
    pub fn flat_map<B, K>(self, k: K) -> FreeDsl<S, B>
    where
        K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        match self {
            FreeDsl::Pure(a) => k(a),
            FreeDsl::Roll(layer) => {
                let k_clone = k.clone();
                // Map over the layer, recursively flat_mapping each subtree
                let mapped = map_boxed_layer::<S, A, B, K>(layer, k_clone);
                FreeDsl::Roll(mapped)
            }
        }
    }

    /// Map a function over pure values.
    ///
    /// This is derived from `flat_map`: `map(f) = flat_map(|a| pure(f(a)))`.
    pub fn map<B, F>(self, f: F) -> FreeDsl<S, B>
    where
        F: Fn(A) -> B + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        let f_clone = f.clone();
        self.flat_map(move |a| FreeDsl::Pure(f_clone(a)))
    }

    /// Catamorphism: fold the tree with an algebra.
    ///
    /// An algebra is a function `S<R> -> R` that collapses one layer.
    /// Catamorphism recursively applies this from leaves to root.
    ///
    /// ## Categorical Semantics
    ///
    /// Given an S-algebra (R, alg: S<R> -> R), there exists a unique
    /// morphism `cata(alg): Free(S) -> R` in the category of S-algebras.
    ///
    /// ## Parameters
    ///
    /// - `pure_to_r`: How to handle Pure values (embed A into R)
    /// - `alg`: The algebra that collapses one syntax layer
    pub fn cata<R, PureF, Alg>(self, pure_to_r: PureF, alg: Alg) -> R
    where
        PureF: Fn(A) -> R + Clone + 'static,
        Alg: Fn(<S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>) -> R + Clone + 'static,
        R: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<Holes = Box<FreeDsl<S, A>>>,
        <S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>: 'static,
    {
        match self {
            FreeDsl::Pure(a) => pure_to_r(a),
            FreeDsl::Roll(layer) => {
                let pure_clone = pure_to_r.clone();
                let alg_clone = alg.clone();
                // First, recursively fold each subtree
                let folded = layer.map_holes(move |boxed_tree| {
                    (*boxed_tree).cata(pure_clone.clone(), alg_clone.clone())
                });
                // Then apply the algebra to the folded layer
                alg(folded)
            }
        }
    }
}

/// Helper: Map over a layer with boxed subtrees.
fn map_boxed_layer<S, A, B, K>(
    layer: S::WithHoles<Box<FreeDsl<S, A>>>,
    k: K,
) -> S::WithHoles<Box<FreeDsl<S, B>>>
where
    S: Signature + 'static,
    A: 'static,
    B: 'static,
    K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
    S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
        Holes = Box<FreeDsl<S, A>>,
        WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>
    >,
    S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
{
    layer.map_holes(move |boxed_tree| {
        let k_inner = k.clone();
        Box::new((*boxed_tree).flat_map(k_inner))
    })
}

// ---------------------------------------------------------------------------
// 3. Standard Derived Interpreters
// ---------------------------------------------------------------------------

/// Standard operations derivable for any DSL.
pub trait DslInterpreters {
    /// Count the number of syntax nodes in the tree.
    fn size(&self) -> usize;

    /// Get the depth (longest path from root to leaf).
    fn depth(&self) -> usize;
}

// ---------------------------------------------------------------------------
// 4. Arithmetic DSL Example
// ---------------------------------------------------------------------------

/// Signature for simple arithmetic expressions.
///
/// This is the classic example: integers with addition, multiplication, negation.
/// The `H` parameter is where subexpressions go (the "holes").
#[derive(Clone, Debug)]
pub enum ArithSig<H> {
    /// Literal integer value.
    Lit(i64),
    /// Addition of two subexpressions.
    Add(H, H),
    /// Multiplication of two subexpressions.
    Mul(H, H),
    /// Negation of a subexpression.
    Neg(H),
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for ArithSig<H> {
    type Holes = H;
    type WithHoles<B> = ArithSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> ArithSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            ArithSig::Lit(n) => ArithSig::Lit(n),
            ArithSig::Add(l, r) => ArithSig::Add(f(l), f(r)),
            ArithSig::Mul(l, r) => ArithSig::Mul(f(l), f(r)),
            ArithSig::Neg(x) => ArithSig::Neg(f(x)),
        }
    }
}

/// Type alias for arithmetic expressions (no variables, just values).
pub type Arith = FreeDsl<ArithSig<()>, ()>;

/// Smart constructors for arithmetic expressions.
pub mod arith {
    use super::*;

    /// Create a literal.
    pub fn lit(n: i64) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Lit(n))
    }

    /// Add two expressions.
    pub fn add(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Add(Box::new(l), Box::new(r)))
    }

    /// Multiply two expressions.
    pub fn mul(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Mul(Box::new(l), Box::new(r)))
    }

    /// Negate an expression.
    pub fn neg(x: FreeDsl<ArithSig<()>, i64>) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Neg(Box::new(x)))
    }

    /// Evaluate an arithmetic expression to an integer.
    ///
    /// This is the canonical algebra for ArithSig: `ArithSig<i64> -> i64`.
    pub fn eval(expr: FreeDsl<ArithSig<()>, i64>) -> i64 {
        match expr {
            FreeDsl::Pure(n) => n,
            FreeDsl::Roll(ArithSig::Lit(n)) => n,
            FreeDsl::Roll(ArithSig::Add(l, r)) => eval(*l) + eval(*r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => eval(*l) * eval(*r),
            FreeDsl::Roll(ArithSig::Neg(x)) => -eval(*x),
        }
    }

    /// Pretty-print an arithmetic expression.
    pub fn pretty(expr: &FreeDsl<ArithSig<()>, i64>) -> String {
        match expr {
            FreeDsl::Pure(n) => n.to_string(),
            FreeDsl::Roll(ArithSig::Lit(n)) => n.to_string(),
            FreeDsl::Roll(ArithSig::Add(l, r)) => format!("({} + {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => format!("({} * {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => format!("(-{})", pretty(x)),
        }
    }

    /// Count syntax nodes.
    pub fn size(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + size(x),
        }
    }

    /// Tree depth (longest path from root to leaf).
    pub fn depth(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + depth(x),
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Morphism Pipeline DSL
// ---------------------------------------------------------------------------

/// Signature for morphism pipeline expressions.
///
/// This DSL describes compositions of morphisms without executing them.
/// Names in `Ref` are resolved against the MorphismRegistry.
///
/// ## Connection to MorphismRegistry
///
/// The `Ref(name)` variant references a morphism by name. The registry
/// resolves this to an actual `Arc<dyn Morphism<A, B>>` at interpretation time.
#[derive(Clone, Debug)]
pub enum MorphismSig<H> {
    /// Reference a registered morphism by name.
    Ref(String),
    /// Sequential composition: first apply left, then right.
    /// In categorical notation: `Compose(f, g)` means `g . f`.
    Compose(H, H),
    /// Parallel (product) composition: apply both to paired inputs.
    /// `Parallel(f, g)` means `f x g : A x C -> B x D` for f: A->B, g: C->D.
    Parallel(H, H),
    /// Identity morphism (returns input unchanged).
    Identity,
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for MorphismSig<H> {
    type Holes = H;
    type WithHoles<B> = MorphismSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> MorphismSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            MorphismSig::Ref(name) => MorphismSig::Ref(name),
            MorphismSig::Compose(l, r) => MorphismSig::Compose(f(l), f(r)),
            MorphismSig::Parallel(l, r) => MorphismSig::Parallel(f(l), f(r)),
            MorphismSig::Identity => MorphismSig::Identity,
        }
    }
}

/// Type alias for morphism pipeline expressions.
pub type MorphismPipeline = FreeDsl<MorphismSig<()>, ()>;

/// Smart constructors and interpreters for morphism pipelines.
pub mod morphism_dsl {
    use super::*;

    /// Reference a morphism by name.
    pub fn morph_ref(name: &str) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Ref(name.to_string()))
    }

    /// Compose two pipelines sequentially: first left, then right.
    pub fn compose(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Compose(Box::new(left), Box::new(right)))
    }

    /// Compose pipelines in parallel (product).
    pub fn parallel(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Parallel(Box::new(left), Box::new(right)))
    }

    /// Identity pipeline.
    pub fn identity() -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Identity)
    }

    /// Pretty-print a morphism pipeline in categorical notation.
    pub fn pretty(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("({} ; {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("({} x {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    /// Render in standard mathematical composition notation.
    /// Note: composition is written right-to-left (g . f means "first f, then g").
    pub fn math_notation(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                // Right-to-left: r . l (first l, then r)
                format!("{} . {}", math_notation(r), math_notation(l))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("{} x {}", math_notation(l), math_notation(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    /// Extract all morphism names referenced in the pipeline.
    pub fn referenced_morphisms(expr: &FreeDsl<MorphismSig<()>, String>) -> Vec<String> {
        let mut names = Vec::new();
        collect_refs(expr, &mut names);
        names
    }

    fn collect_refs(expr: &FreeDsl<MorphismSig<()>, String>, acc: &mut Vec<String>) {
        match expr {
            FreeDsl::Pure(_) => {}
            FreeDsl::Roll(MorphismSig::Ref(name)) => acc.push(name.clone()),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Identity) => {}
        }
    }

    /// Count nodes in the pipeline tree.
    pub fn size(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }

    /// Depth of the pipeline tree.
    pub fn depth(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Algebra Trait — For Generic Interpretation
// ---------------------------------------------------------------------------

/// An F-algebra: a type R with a structure map `F<R> -> R`.
///
/// This is the dual of the signature: where Signature describes syntax,
/// Algebra describes interpretation.
///
/// ## Categorical Semantics
///
/// An F-algebra is an object R in Set with a morphism `alg: F(R) -> R`.
/// The free monad Free(F) is the initial F-algebra, so every algebra
/// receives a unique homomorphism from it (the catamorphism).
pub trait Algebra<S: Signature> {
    /// The carrier type of the algebra.
    type Carrier;

    /// The structure map: collapse one layer of syntax.
    fn apply(&self, layer: S::WithHoles<Self::Carrier>) -> Self::Carrier;
}

/// Evaluator algebra for ArithSig.
pub struct ArithEval;

impl Algebra<ArithSig<i64>> for ArithEval {
    type Carrier = i64;

    fn apply(&self, layer: ArithSig<i64>) -> i64 {
        match layer {
            ArithSig::Lit(n) => n,
            ArithSig::Add(l, r) => l + r,
            ArithSig::Mul(l, r) => l * r,
            ArithSig::Neg(x) => -x,
        }
    }
}

/// String pretty-printer algebra for ArithSig.
pub struct ArithPretty;

impl Algebra<ArithSig<String>> for ArithPretty {
    type Carrier = String;

    fn apply(&self, layer: ArithSig<String>) -> String {
        match layer {
            ArithSig::Lit(n) => n.to_string(),
            ArithSig::Add(l, r) => format!("({} + {})", l, r),
            ArithSig::Mul(l, r) => format!("({} * {})", l, r),
            ArithSig::Neg(x) => format!("(-{})", x),
        }
    }
}

// ---------------------------------------------------------------------------
// 7. DSL Macro — Declarative Signature Definition
// ---------------------------------------------------------------------------

/// Macro for declaratively defining DSL signatures.
///
/// This macro generates a signature enum with the Signature trait implementation.
///
/// ## Example
///
/// ```rust,ignore
/// define_signature! {
///     BoolSig {
///         True,
///         False,
///         And(H, H),
///         Or(H, H),
///         Not(H),
///     }
/// }
/// ```
#[macro_export]
macro_rules! define_signature {
    (
        $name:ident {
            $( $variant:ident $( ( $($field:ty),* ) )? ),* $(,)?
        }
    ) => {
        #[derive(Clone, Debug)]
        pub enum $name<H> {
            $( $variant $( ( $( $crate::dsl_gen::SigField<$field, H> ),* ) )? ),*
        }
    };
}

/// Helper type for signature field mapping.
/// `SigField<T, H>` is `T` for non-hole fields, or maps H for hole fields.
#[derive(Clone, Debug)]
pub struct SigField<T, H>(PhantomData<(T, H)>);

// ---------------------------------------------------------------------------
// 8. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use super::arith::{lit, add, mul, neg, eval};
    use super::arith;
    use super::morphism_dsl::{morph_ref, compose, parallel, identity, referenced_morphisms, math_notation};
    use super::morphism_dsl;

    // --- Arithmetic DSL Tests ---

    #[test]
    fn test_arith_lit_eval() {
        let expr = lit(42);
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_add_eval() {
        let expr = add(lit(10), lit(32));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_mul_eval() {
        let expr = mul(lit(6), lit(7));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_neg_eval() {
        let expr = neg(lit(-42));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_complex_eval() {
        // (3 + 4) * (2 + -1) = 7 * 1 = 7
        let expr = mul(
            add(lit(3), lit(4)),
            add(lit(2), neg(lit(1))),
        );
        assert_eq!(eval(expr), 7);
    }

    #[test]
    fn test_arith_pretty() {
        let expr = add(lit(3), mul(lit(4), lit(5)));
        assert_eq!(arith::pretty(&expr), "(3 + (4 * 5))");
    }

    #[test]
    fn test_arith_size() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        // 5 nodes: add, lit(1), mul, lit(2), lit(3)
        assert_eq!(arith::size(&expr), 5);
    }

    #[test]
    fn test_arith_depth() {
        // add(lit(1), mul(lit(2), lit(3)))
        // depth: add=1, max(lit=1, mul=1+max(1,1)=2) = 1+2 = 3
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::depth(&expr), 3);
    }

    // --- Morphism Pipeline DSL Tests ---

    #[test]
    fn test_morphism_ref() {
        let m = morph_ref("monkey");
        assert_eq!(morphism_dsl::pretty(&m), "monkey");
    }

    #[test]
    fn test_morphism_compose_pretty() {
        // Diamond Press: sentinel . jester . monkey
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        // In our notation: (first left, then right) written as (l ; r)
        assert_eq!(morphism_dsl::pretty(&pipeline), "((monkey ; jester) ; sentinel)");
    }

    #[test]
    fn test_morphism_math_notation() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        // Mathematical notation: right-to-left composition
        assert_eq!(math_notation(&pipeline), "sentinel . jester . monkey");
    }

    #[test]
    fn test_morphism_parallel() {
        let parallel_pipeline = parallel(
            morph_ref("parse_left"),
            morph_ref("parse_right"),
        );
        assert_eq!(morphism_dsl::pretty(&parallel_pipeline), "(parse_left x parse_right)");
    }

    #[test]
    fn test_morphism_identity() {
        let id_pipeline = identity();
        assert_eq!(morphism_dsl::pretty(&id_pipeline), "id");
        assert_eq!(math_notation(&id_pipeline), "id");
    }

    #[test]
    fn test_morphism_referenced_names() {
        let pipeline = compose(
            parallel(morph_ref("a"), morph_ref("b")),
            compose(morph_ref("c"), morph_ref("d")),
        );
        let refs = referenced_morphisms(&pipeline);
        assert_eq!(refs.len(), 4);
        assert!(refs.contains(&"a".to_string()));
        assert!(refs.contains(&"b".to_string()));
        assert!(refs.contains(&"c".to_string()));
        assert!(refs.contains(&"d".to_string()));
    }

    #[test]
    fn test_morphism_size() {
        let pipeline = compose(morph_ref("a"), morph_ref("b"));
        // 3 nodes: compose, ref("a"), ref("b")
        assert_eq!(morphism_dsl::size(&pipeline), 3);
    }

    #[test]
    fn test_morphism_depth() {
        let pipeline = compose(
            compose(morph_ref("a"), morph_ref("b")),
            morph_ref("c"),
        );
        // depth: outer_compose=1, max(inner_compose=1+max(1,1)=2, ref=1) = 1+2 = 3
        assert_eq!(morphism_dsl::depth(&pipeline), 3);
    }

    // --- Diamond Press as MorphismPipeline ---

    #[test]
    fn test_diamond_press_pipeline() {
        // The canonical Anomalon pipeline: Task -> RawCode -> CritiquedCode -> HardenedCode
        let diamond = compose(
            compose(morph_ref("Monkey"), morph_ref("Jester")),
            morph_ref("Sentinel"),
        );

        // Verify structure
        assert_eq!(math_notation(&diamond), "Sentinel . Jester . Monkey");

        // Verify all agents are referenced
        let refs = referenced_morphisms(&diamond);
        assert_eq!(refs.len(), 3);
        assert!(refs.contains(&"Monkey".to_string()));
        assert!(refs.contains(&"Jester".to_string()));
        assert!(refs.contains(&"Sentinel".to_string()));

        // Metrics
        assert_eq!(morphism_dsl::size(&diamond), 5); // 2 compose + 3 ref
        assert_eq!(morphism_dsl::depth(&diamond), 3);
    }

    // --- FreeDsl monad laws (structural) ---

    #[test]
    fn test_pure_is_leaf() {
        let p: FreeDsl<ArithSig<()>, i64> = FreeDsl::pure(42);
        match p {
            FreeDsl::Pure(n) => assert_eq!(n, 42),
            _ => panic!("Expected Pure"),
        }
    }

    // --- Algebra tests ---

    #[test]
    fn test_arith_eval_algebra() {
        let alg = ArithEval;
        assert_eq!(alg.apply(ArithSig::Lit(5)), 5);
        assert_eq!(alg.apply(ArithSig::Add(3, 4)), 7);
        assert_eq!(alg.apply(ArithSig::Mul(3, 4)), 12);
        assert_eq!(alg.apply(ArithSig::Neg(5)), -5);
    }

    #[test]
    fn test_arith_pretty_algebra() {
        let alg = ArithPretty;
        assert_eq!(alg.apply(ArithSig::Lit(5)), "5");
        assert_eq!(alg.apply(ArithSig::Add("a".into(), "b".into())), "(a + b)");
        assert_eq!(alg.apply(ArithSig::Mul("x".into(), "y".into())), "(x * y)");
        assert_eq!(alg.apply(ArithSig::Neg("z".into())), "(-z)");
    }
}
// --- end source: omega_engine_v0/dsl_gen.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dsl_gen.rs bytes=17570 sha256=3d66d713cbb047c59b08c7209d00aac25924ca617af0f8b5f917b10d6d7bec0d

use std::fmt;
use std::marker::PhantomData;

pub trait Signature: Clone + fmt::Debug + Send + Sync + Sized {
    fn map_holes<B, F>(self, f: F) -> Self::WithHoles<B>
    where
        F: FnMut(Self::Holes) -> B;

    type Holes;

    type WithHoles<B>;
}

#[derive(Clone, Debug)]
pub enum FreeDsl<S, A>
where
    S: Signature,
{
    Pure(A),
    Roll(S::WithHoles<Box<FreeDsl<S, A>>>),
}

impl<S, A> FreeDsl<S, A>
where
    S: Signature + 'static,
    A: 'static,
{
    pub fn pure(a: A) -> Self {
        FreeDsl::Pure(a)
    }

    pub fn lift(sig: S) -> Self
    where
        S: Signature<Holes = A>,
    {
        let boxed = sig.map_holes(|a| Box::new(FreeDsl::Pure(a)));
        FreeDsl::Roll(boxed)
    }

    pub fn flat_map<B, K>(self, k: K) -> FreeDsl<S, B>
    where
        K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        match self {
            FreeDsl::Pure(a) => k(a),
            FreeDsl::Roll(layer) => {
                let k_clone = k.clone();
                let mapped = map_boxed_layer::<S, A, B, K>(layer, k_clone);
                FreeDsl::Roll(mapped)
            }
        }
    }

    pub fn map<B, F>(self, f: F) -> FreeDsl<S, B>
    where
        F: Fn(A) -> B + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        let f_clone = f.clone();
        self.flat_map(move |a| FreeDsl::Pure(f_clone(a)))
    }

    pub fn cata<R, PureF, Alg>(self, pure_to_r: PureF, alg: Alg) -> R
    where
        PureF: Fn(A) -> R + Clone + 'static,
        Alg: Fn(<S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>) -> R
            + Clone
            + 'static,
        R: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<Holes = Box<FreeDsl<S, A>>>,
        <S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>: 'static,
    {
        match self {
            FreeDsl::Pure(a) => pure_to_r(a),
            FreeDsl::Roll(layer) => {
                let pure_clone = pure_to_r.clone();
                let alg_clone = alg.clone();
                let folded = layer.map_holes(move |boxed_tree| {
                    (*boxed_tree).cata(pure_clone.clone(), alg_clone.clone())
                });
                alg(folded)
            }
        }
    }
}

fn map_boxed_layer<S, A, B, K>(
    layer: S::WithHoles<Box<FreeDsl<S, A>>>,
    k: K,
) -> S::WithHoles<Box<FreeDsl<S, B>>>
where
    S: Signature + 'static,
    A: 'static,
    B: 'static,
    K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
    S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
        Holes = Box<FreeDsl<S, A>>,
        WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
    >,
    S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
{
    layer.map_holes(move |boxed_tree| {
        let k_inner = k.clone();
        Box::new((*boxed_tree).flat_map(k_inner))
    })
}

pub trait DslInterpreters {
    fn size(&self) -> usize;

    fn depth(&self) -> usize;
}

#[derive(Clone, Debug)]
pub enum ArithSig<H> {
    Lit(i64),
    Add(H, H),
    Mul(H, H),
    Neg(H),
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for ArithSig<H> {
    type Holes = H;
    type WithHoles<B> = ArithSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> ArithSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            ArithSig::Lit(n) => ArithSig::Lit(n),
            ArithSig::Add(l, r) => ArithSig::Add(f(l), f(r)),
            ArithSig::Mul(l, r) => ArithSig::Mul(f(l), f(r)),
            ArithSig::Neg(x) => ArithSig::Neg(f(x)),
        }
    }
}

pub type Arith = FreeDsl<ArithSig<()>, ()>;

pub mod arith {
    use super::*;

    pub fn lit(n: i64) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Lit(n))
    }

    pub fn add(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Add(Box::new(l), Box::new(r)))
    }

    pub fn mul(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Mul(Box::new(l), Box::new(r)))
    }

    pub fn neg(x: FreeDsl<ArithSig<()>, i64>) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Neg(Box::new(x)))
    }

    pub fn eval(expr: FreeDsl<ArithSig<()>, i64>) -> i64 {
        match expr {
            FreeDsl::Pure(n) => n,
            FreeDsl::Roll(ArithSig::Lit(n)) => n,
            FreeDsl::Roll(ArithSig::Add(l, r)) => eval(*l) + eval(*r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => eval(*l) * eval(*r),
            FreeDsl::Roll(ArithSig::Neg(x)) => -eval(*x),
        }
    }

    pub fn pretty(expr: &FreeDsl<ArithSig<()>, i64>) -> String {
        match expr {
            FreeDsl::Pure(n) => n.to_string(),
            FreeDsl::Roll(ArithSig::Lit(n)) => n.to_string(),
            FreeDsl::Roll(ArithSig::Add(l, r)) => format!("({} + {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => format!("({} * {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => format!("(-{})", pretty(x)),
        }
    }

    pub fn size(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + size(x),
        }
    }

    pub fn depth(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + depth(x),
        }
    }
}

#[derive(Clone, Debug)]
pub enum MorphismSig<H> {
    Ref(String),
    Compose(H, H),
    Parallel(H, H),
    Identity,
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for MorphismSig<H> {
    type Holes = H;
    type WithHoles<B> = MorphismSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> MorphismSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            MorphismSig::Ref(name) => MorphismSig::Ref(name),
            MorphismSig::Compose(l, r) => MorphismSig::Compose(f(l), f(r)),
            MorphismSig::Parallel(l, r) => MorphismSig::Parallel(f(l), f(r)),
            MorphismSig::Identity => MorphismSig::Identity,
        }
    }
}

pub type MorphismPipeline = FreeDsl<MorphismSig<()>, ()>;

pub mod morphism_dsl {
    use super::*;

    pub fn morph_ref(name: &str) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Ref(name.to_string()))
    }

    pub fn compose(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Compose(Box::new(left), Box::new(right)))
    }

    pub fn parallel(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Parallel(Box::new(left), Box::new(right)))
    }

    pub fn identity() -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Identity)
    }

    pub fn pretty(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("({} ; {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("({} x {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    pub fn math_notation(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("{} . {}", math_notation(r), math_notation(l))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("{} x {}", math_notation(l), math_notation(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    pub fn referenced_morphisms(expr: &FreeDsl<MorphismSig<()>, String>) -> Vec<String> {
        let mut names = Vec::new();
        collect_refs(expr, &mut names);
        names
    }

    fn collect_refs(expr: &FreeDsl<MorphismSig<()>, String>, acc: &mut Vec<String>) {
        match expr {
            FreeDsl::Pure(_) => {}
            FreeDsl::Roll(MorphismSig::Ref(name)) => acc.push(name.clone()),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Identity) => {}
        }
    }

    pub fn size(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }

    pub fn depth(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }
}

pub trait Algebra<S: Signature> {
    type Carrier;

    fn apply(&self, layer: S::WithHoles<Self::Carrier>) -> Self::Carrier;
}

pub struct ArithEval;

impl Algebra<ArithSig<i64>> for ArithEval {
    type Carrier = i64;

    fn apply(&self, layer: ArithSig<i64>) -> i64 {
        match layer {
            ArithSig::Lit(n) => n,
            ArithSig::Add(l, r) => l + r,
            ArithSig::Mul(l, r) => l * r,
            ArithSig::Neg(x) => -x,
        }
    }
}

pub struct ArithPretty;

impl Algebra<ArithSig<String>> for ArithPretty {
    type Carrier = String;

    fn apply(&self, layer: ArithSig<String>) -> String {
        match layer {
            ArithSig::Lit(n) => n.to_string(),
            ArithSig::Add(l, r) => format!("({} + {})", l, r),
            ArithSig::Mul(l, r) => format!("({} * {})", l, r),
            ArithSig::Neg(x) => format!("(-{})", x),
        }
    }
}

#[macro_export]
macro_rules! define_signature {
    (
        $name:ident {
            $( $variant:ident $( ( $($field:ty),* ) )? ),* $(,)?
        }
    ) => {
        #[derive(Clone, Debug)]
        pub enum $name<H> {
            $( $variant $( ( $( $crate::omega_engine::dsl_gen::SigField<$field, H> ),* ) )? ),*
        }
    };
}

#[derive(Clone, Debug)]
pub struct SigField<T, H>(PhantomData<(T, H)>);

#[cfg(test)]
mod tests {
    use super::arith;
    use super::arith::{add, eval, lit, mul, neg};
    use super::morphism_dsl;
    use super::morphism_dsl::{
        compose, identity, math_notation, morph_ref, parallel, referenced_morphisms,
    };
    use super::*;

    #[test]
    fn test_arith_lit_eval() {
        let expr = lit(42);
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_add_eval() {
        let expr = add(lit(10), lit(32));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_mul_eval() {
        let expr = mul(lit(6), lit(7));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_neg_eval() {
        let expr = neg(lit(-42));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_complex_eval() {
        let expr = mul(add(lit(3), lit(4)), add(lit(2), neg(lit(1))));
        assert_eq!(eval(expr), 7);
    }

    #[test]
    fn test_arith_pretty() {
        let expr = add(lit(3), mul(lit(4), lit(5)));
        assert_eq!(arith::pretty(&expr), "(3 + (4 * 5))");
    }

    #[test]
    fn test_arith_size() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::size(&expr), 5);
    }

    #[test]
    fn test_arith_depth() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::depth(&expr), 3);
    }

    #[test]
    fn test_morphism_ref() {
        let m = morph_ref("monkey");
        assert_eq!(morphism_dsl::pretty(&m), "monkey");
    }

    #[test]
    fn test_morphism_compose_pretty() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        assert_eq!(
            morphism_dsl::pretty(&pipeline),
            "((monkey ; jester) ; sentinel)"
        );
    }

    #[test]
    fn test_morphism_math_notation() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        assert_eq!(math_notation(&pipeline), "sentinel . jester . monkey");
    }

    #[test]
    fn test_morphism_parallel() {
        let parallel_pipeline = parallel(morph_ref("parse_left"), morph_ref("parse_right"));
        assert_eq!(
            morphism_dsl::pretty(&parallel_pipeline),
            "(parse_left x parse_right)"
        );
    }

    #[test]
    fn test_morphism_identity() {
        let id_pipeline = identity();
        assert_eq!(morphism_dsl::pretty(&id_pipeline), "id");
        assert_eq!(math_notation(&id_pipeline), "id");
    }

    #[test]
    fn test_morphism_referenced_names() {
        let pipeline = compose(
            parallel(morph_ref("a"), morph_ref("b")),
            compose(morph_ref("c"), morph_ref("d")),
        );
        let refs = referenced_morphisms(&pipeline);
        assert_eq!(refs.len(), 4);
        assert!(refs.contains(&"a".to_string()));
        assert!(refs.contains(&"b".to_string()));
        assert!(refs.contains(&"c".to_string()));
        assert!(refs.contains(&"d".to_string()));
    }

    #[test]
    fn test_morphism_size() {
        let pipeline = compose(morph_ref("a"), morph_ref("b"));
        assert_eq!(morphism_dsl::size(&pipeline), 3);
    }

    #[test]
    fn test_morphism_depth() {
        let pipeline = compose(compose(morph_ref("a"), morph_ref("b")), morph_ref("c"));
        assert_eq!(morphism_dsl::depth(&pipeline), 3);
    }

    #[test]
    fn test_diamond_press_pipeline() {
        let diamond = compose(
            compose(morph_ref("Monkey"), morph_ref("Jester")),
            morph_ref("Sentinel"),
        );

        assert_eq!(math_notation(&diamond), "Sentinel . Jester . Monkey");

        let refs = referenced_morphisms(&diamond);
        assert_eq!(refs.len(), 3);
        assert!(refs.contains(&"Monkey".to_string()));
        assert!(refs.contains(&"Jester".to_string()));
        assert!(refs.contains(&"Sentinel".to_string()));

        assert_eq!(morphism_dsl::size(&diamond), 5); // 2 compose + 3 ref
        assert_eq!(morphism_dsl::depth(&diamond), 3);
    }

    #[test]
    fn test_pure_is_leaf() {
        let p: FreeDsl<ArithSig<()>, i64> = FreeDsl::pure(42);
        match p {
            FreeDsl::Pure(n) => assert_eq!(n, 42),
            _ => panic!("Expected Pure"),
        }
    }

    #[test]
    fn test_arith_eval_algebra() {
        let alg = ArithEval;
        assert_eq!(alg.apply(ArithSig::Lit(5)), 5);
        assert_eq!(alg.apply(ArithSig::Add(3, 4)), 7);
        assert_eq!(alg.apply(ArithSig::Mul(3, 4)), 12);
        assert_eq!(alg.apply(ArithSig::Neg(5)), -5);
    }

    #[test]
    fn test_arith_pretty_algebra() {
        let alg = ArithPretty;
        assert_eq!(alg.apply(ArithSig::Lit(5)), "5");
        assert_eq!(alg.apply(ArithSig::Add("a".into(), "b".into())), "(a + b)");
        assert_eq!(alg.apply(ArithSig::Mul("x".into(), "y".into())), "(x * y)");
        assert_eq!(alg.apply(ArithSig::Neg("z".into())), "(-z)");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dsl_gen.rs
