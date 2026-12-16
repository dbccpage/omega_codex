// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fermionic.rs bytes=17960 sha256=06c8ce44b2295d4aa248629f260ac1263b402129309dc5fad80995b6d17486fc
//! --- yaml
//! title: fermionic
//! file_name: fermionic.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fermionic.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 7e127603d4d15cc9e3ce73948704b9f898eab8882b7d7b858cdfc6ea010e5257
//! version: 1
//! ---
//! # Fermionic Category — Z₂-Graded Monoidal Category
//!
//! A fermionic (super) category extends ordinary categories with:
//!
//! - **Objects** carrying Z₂ parity (even = bosonic, odd = fermionic)
//! - **Morphisms** carrying Z₂ parity
//! - **Koszul sign rule** for tensor products:
//!   `(f ⊗ g)(x ⊗ y) = (-1)^{|g||x|} f(x) ⊗ g(y)`
//!
//! This extends the existing `Morphism` trait from `morphism.rs` to track
//! parity through composition, enabling exact sign tracking for fermionic
//! computations without numerical sign accumulation errors.

use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

use crate::ascent::lambdas::l097::linear::Parity;
use crate::ascent::lambdas::l161::structcat::{
    Grade, GradedMorphism, Morphism, MorphismKind, MorphismMeta,
};

// ---------------------------------------------------------------------------
// 0. Parity implements Grade (canonical grading for fermionic categories)
// ---------------------------------------------------------------------------

/// Parity implements the Grade trait for Z₂-graded (fermionic) morphisms.
///
/// Composition follows the Koszul rule: Odd ∘ Odd = Even.
/// This is equivalent to XOR in Z₂.
impl Grade for Parity {
    fn compose(&self, other: &Self) -> Self {
        // Parity already has a Mul impl that does XOR
        *self * *other
    }
}

// ---------------------------------------------------------------------------
// 1. Graded Objects
// ---------------------------------------------------------------------------

/// A Z₂-graded object in a fermionic category.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GradedObject {
    pub name: String,
    pub parity: Parity,
}

impl GradedObject {
    pub fn even(name: &str) -> Self {
        Self {
            name: name.to_string(),
            parity: Parity::Even,
        }
    }

    pub fn odd(name: &str) -> Self {
        Self {
            name: name.to_string(),
            parity: Parity::Odd,
        }
    }

    /// Tensor product of graded objects: parity composes via XOR.
    pub fn tensor(&self, other: &Self) -> Self {
        Self {
            name: format!("{} ⊗ {}", self.name, other.name),
            parity: self.parity * other.parity,
        }
    }
}

/// A value that intrinsically carries its topological parity.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GradedValue<T> {
    pub value: T,
    pub parity: Parity,
}

impl<T> GradedValue<T> {
    pub fn even(value: T) -> Self {
        Self {
            value,
            parity: Parity::Even,
        }
    }

    pub fn odd(value: T) -> Self {
        Self {
            value,
            parity: Parity::Odd,
        }
    }
}

impl fmt::Display for GradedObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[{}]", self.name, self.parity)
    }
}

// ---------------------------------------------------------------------------
// 2. Fermionic Morphism Metadata
// ---------------------------------------------------------------------------

/// Metadata for a morphism in a Z₂-graded category.
/// Extends `MorphismMeta` with parity information.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicMeta {
    pub base: MorphismMeta,
    pub parity: Parity,
    pub source_parity: Parity,
    pub target_parity: Parity,
}

impl FermionicMeta {
    pub fn new(
        base: MorphismMeta,
        parity: Parity,
        source_parity: Parity,
        target_parity: Parity,
    ) -> Self {
        Self {
            base,
            parity,
            source_parity,
            target_parity,
        }
    }

    /// Compose metadata: g ∘ f.
    /// Parity of composition = |f| + |g| (mod 2).
    pub fn compose(f: &Self, g: &Self) -> Self {
        Self {
            base: MorphismMeta::compose(&f.base, &g.base),
            parity: f.parity * g.parity,
            source_parity: f.source_parity,
            target_parity: g.target_parity,
        }
    }

    /// Create an even (parity-preserving) morphism.
    pub fn even(base: MorphismMeta) -> Self {
        Self {
            base,
            parity: Parity::Even,
            source_parity: Parity::Even,
            target_parity: Parity::Even,
        }
    }

    /// Create an odd (parity-flipping) morphism.
    pub fn odd(base: MorphismMeta) -> Self {
        Self {
            base,
            parity: Parity::Odd,
            source_parity: Parity::Even,
            target_parity: Parity::Odd,
        }
    }
}

impl fmt::Display for FermionicMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} [parity={}]", self.base, self.parity)
    }
}

// ---------------------------------------------------------------------------
// 3. FermionicMorphism trait
// ---------------------------------------------------------------------------

/// A morphism in a Z₂-graded category that tracks parity.
pub trait FermionicMorphism<A, B>: Send + Sync {
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<B>>;
    fn fermionic_meta(&self) -> &FermionicMeta;

    fn parity(&self) -> Parity {
        self.fermionic_meta().parity
    }
}

// ---------------------------------------------------------------------------
// 4. Concrete implementations
// ---------------------------------------------------------------------------

/// A closure-based fermionic morphism.
pub struct FnFermionicMorphism<A, B> {
    meta: FermionicMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnFermionicMorphism<A, B> {
    pub fn new<F>(meta: FermionicMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self {
            meta,
            f: Arc::new(f),
        }
    }
}

impl<A: Send + Sync, B: Send + Sync> FermionicMorphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<B>> {
        if input.parity != self.meta.source_parity {
            anyhow::bail!(
                "Topological source boundary anomaly: expected parity {} but got {}",
                self.meta.source_parity,
                input.parity
            );
        }
        let out_val = (self.f)(input.value)?;
        Ok(GradedValue {
            value: out_val,
            parity: self.meta.target_parity,
        })
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

/// Also implement the base Morphism trait for interop. (Forgetful Functor)
impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        let graded_input = GradedValue {
            value: input,
            parity: self.meta.source_parity,
        };
        let graded_output = FermionicMorphism::apply(self, graded_input)?;
        Ok(graded_output.value)
    }
    fn meta(&self) -> &MorphismMeta {
        &self.meta.base
    }
}

/// Implement the unified GradedMorphism trait for fermionic morphisms.
/// This connects to the canonical Grade infrastructure in morphism.rs.
impl<A: Send + Sync, B: Send + Sync> GradedMorphism<A, B, Parity> for FnFermionicMorphism<A, B> {
    fn grade(&self) -> Parity {
        self.meta.parity
    }
}

// ---------------------------------------------------------------------------
// 5. Graded composition
// ---------------------------------------------------------------------------

/// Composed fermionic morphism: g ∘ f with parity tracking.
pub struct ComposedFermionicMorphism<A, B, C> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
}

impl<A, B, C> ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(f: Arc<dyn FermionicMorphism<A, B>>, g: Arc<dyn FermionicMorphism<B, C>>) -> Self {
        assert_eq!(
            f.fermionic_meta().target_parity,
            g.fermionic_meta().source_parity,
            "Boundary obstruction: cannot glue morphisms with differing boundaries |{}| != |{}|",
            f.fermionic_meta().target_parity,
            g.fermionic_meta().source_parity
        );
        let meta = FermionicMeta::compose(f.fermionic_meta(), g.fermionic_meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> FermionicMorphism<A, C> for ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<C>> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 6. Tensor product with Koszul sign rule
// ---------------------------------------------------------------------------

/// Result of a tensor product application, carrying the Koszul sign.
#[derive(Debug, Clone)]
pub struct KoszulResult<B1, B2> {
    pub left: B1,
    pub right: B2,
    pub sign: i8,
}

/// Tensor product of two fermionic morphisms with Koszul sign rule.
///
/// For `f: A₁ → B₁` and `g: A₂ → B₂`, the tensor `f ⊗ g`
/// acts on `(a₁, a₂)` producing `(f(a₁), g(a₂))` with a Koszul
/// sign from reordering: `(-1)^{|g|·|a₁|}`.
pub struct TensorProduct<A1, B1, A2, B2> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A1, B1>>,
    g: Arc<dyn FermionicMorphism<A2, B2>>,
}

impl<A1, B1, A2, B2> TensorProduct<A1, B1, A2, B2>
where
    A1: Send + Sync + 'static,
    B1: Send + Sync + 'static,
    A2: Send + Sync + 'static,
    B2: Send + Sync + 'static,
{
    pub fn new(
        f: Arc<dyn FermionicMorphism<A1, B1>>,
        g: Arc<dyn FermionicMorphism<A2, B2>>,
    ) -> Self {
        let f_meta = f.fermionic_meta();
        let g_meta = g.fermionic_meta();

        let base = MorphismMeta::new(
            &format!("{}_⊗_{}", f_meta.base.id, g_meta.base.id),
            &format!("{} ⊗ {}", f_meta.base.name, g_meta.base.name),
            &format!("{} ⊗ {}", f_meta.base.source, g_meta.base.source),
            &format!("{} ⊗ {}", f_meta.base.target, g_meta.base.target),
            MorphismKind::Pipeline,
            vec![],
        );

        let meta = FermionicMeta::new(
            base,
            f_meta.parity * g_meta.parity,
            f_meta.source_parity * g_meta.source_parity,
            f_meta.target_parity * g_meta.target_parity,
        );

        Self { meta, f, g }
    }

    /// Apply with Koszul sign tracking.
    ///
    /// The sign depends on the parity of g and the parity of the input a₁:
    /// `sign = (-1)^{|g|·|input_parity|}`.
    pub fn apply_koszul(
        &self,
        a1: GradedValue<A1>,
        a2: GradedValue<A2>,
    ) -> anyhow::Result<KoszulResult<GradedValue<B1>, GradedValue<B2>>> {
        let input_parity = a1.parity;
        let b1 = self.f.apply(a1)?;
        let b2 = self.g.apply(a2)?;

        let sign = if self.g.parity() == Parity::Odd && input_parity == Parity::Odd {
            -1
        } else {
            1
        };

        Ok(KoszulResult {
            left: b1,
            right: b2,
            sign,
        })
    }

    pub fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 7. Convenience constructors
// ---------------------------------------------------------------------------

/// Compose two fermionic morphisms: g ∘ f.
pub fn compose_fermionic<A, B, C>(
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
) -> Arc<dyn FermionicMorphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedFermionicMorphism::new(f, g))
}

/// Lift a pure function into an even fermionic morphism.
pub fn fermionic_arr<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::even(base), f))
}

/// Lift a function into an odd (fermionic) morphism.
pub fn fermionic_arr_odd<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::odd(base), f))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graded_object_tensor() {
        let fermion = GradedObject::odd("ψ");
        let boson = GradedObject::even("φ");

        // fermion ⊗ fermion = even (boson)
        assert_eq!(fermion.tensor(&fermion).parity, Parity::Even);
        // fermion ⊗ boson = odd (fermion)
        assert_eq!(fermion.tensor(&boson).parity, Parity::Odd);
        // boson ⊗ boson = even
        assert_eq!(boson.tensor(&boson).parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_composition_parity() {
        let f_base = MorphismMeta::new("f", "f", "A", "B", MorphismKind::Compute, vec![]);
        let g_base = MorphismMeta::new("g", "g", "B", "C", MorphismKind::Compute, vec![]);

        let f = FermionicMeta::odd(f_base);
        let g = FermionicMeta::odd(g_base);
        let composed = FermionicMeta::compose(&f, &g);

        // odd ∘ odd = even
        assert_eq!(composed.parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_morphism_apply() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            fermionic_arr("double", "double", "Int", "Int", |x: i32| Ok(x * 2));

        let res = f.apply(GradedValue::even(5)).unwrap();
        assert_eq!(res.value, 10);
        assert_eq!(res.parity, Parity::Even);
        assert_eq!(f.parity(), Parity::Even);
    }

    #[test]
    fn test_fermionic_composition() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            fermionic_arr_odd("negate", "negate", "Int", "Int", |x: i32| Ok(-x));

        let g_base = MorphismMeta::new("add1", "add1", "Int", "Int", MorphismKind::Compute, vec![]);
        let g_meta = FermionicMeta::new(g_base, Parity::Odd, Parity::Odd, Parity::Even);
        let g: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(g_meta, |x: i32| Ok(x + 1)));

        let gf = compose_fermionic(f, g);
        let res = gf.apply(GradedValue::even(5)).unwrap();
        assert_eq!(res.value, -4); // add1(negate(5)) = -5 + 1 = -4
        assert_eq!(res.parity, Parity::Even); // target parity of g is Even
        assert_eq!(gf.parity(), Parity::Even); // meta parity is odd ∘ odd = even
    }

    #[test]
    fn test_koszul_sign() {
        let f_base = MorphismMeta::new("id", "id", "Int", "Int", MorphismKind::Compute, vec![]);
        let f_meta = FermionicMeta::new(f_base, Parity::Even, Parity::Odd, Parity::Odd);
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(f_meta, |x: i32| Ok(x)));

        let g_base = MorphismMeta::new(
            "odd_id",
            "odd_id",
            "Int",
            "Int",
            MorphismKind::Compute,
            vec![],
        );
        let g_meta = FermionicMeta::new(g_base, Parity::Odd, Parity::Even, Parity::Odd);
        let g: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(g_meta, |x: i32| Ok(x)));

        let tensor = TensorProduct::new(f, g.clone());

        // Input has odd parity, g is odd → Koszul sign = -1.
        let result = tensor
            .apply_koszul(GradedValue::odd(1), GradedValue::even(2))
            .unwrap();
        assert_eq!(result.sign, -1);

        // Input has even parity → Koszul sign = +1.
        let f2_base = MorphismMeta::new("id2", "id2", "Int", "Int", MorphismKind::Compute, vec![]);
        let f2_meta = FermionicMeta::new(f2_base, Parity::Even, Parity::Even, Parity::Even);
        let f2: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(f2_meta, |x: i32| Ok(x)));
        let tensor2 = TensorProduct::new(f2, g.clone());

        let result2 = tensor2
            .apply_koszul(GradedValue::even(1), GradedValue::even(2))
            .unwrap();
        assert_eq!(result2.sign, 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__fermionic.rs
// --- begin source: omega_engine_v0/fermionic.rs bytes=14567 sha256=3b3ac08383f5f7651cc611fca2707c1be851ed66bd6ee25e355eb20812d146a5
//! --- yaml
//! title: fermionic
//! file_name: fermionic.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fermionic.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Fermionic Category — Z₂-Graded Monoidal Category
//!
//! A fermionic (super) category extends ordinary categories with:
//!
//! - **Objects** carrying Z₂ parity (even = bosonic, odd = fermionic)
//! - **Morphisms** carrying Z₂ parity
//! - **Koszul sign rule** for tensor products:
//!   `(f ⊗ g)(x ⊗ y) = (-1)^{|g||x|} f(x) ⊗ g(y)`
//!
//! This extends the existing `Morphism` trait from `morphism.rs` to track
//! parity through composition, enabling exact sign tracking for fermionic
//! computations without numerical sign accumulation errors.

use std::sync::Arc;
use std::fmt;
use serde::{Serialize, Deserialize};

use super::grassmann::Parity;
use super::morphism::{Morphism, MorphismMeta, MorphismKind, Grade, GradedMorphism};

// ---------------------------------------------------------------------------
// 0. Parity implements Grade (canonical grading for fermionic categories)
// ---------------------------------------------------------------------------

/// Parity implements the Grade trait for Z₂-graded (fermionic) morphisms.
///
/// Composition follows the Koszul rule: Odd ∘ Odd = Even.
/// This is equivalent to XOR in Z₂.
impl Grade for Parity {
    fn compose(&self, other: &Self) -> Self {
        // Parity already has a Mul impl that does XOR
        *self * *other
    }
}

// ---------------------------------------------------------------------------
// 1. Graded Objects
// ---------------------------------------------------------------------------

/// A Z₂-graded object in a fermionic category.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GradedObject {
    pub name: String,
    pub parity: Parity,
}

impl GradedObject {
    pub fn even(name: &str) -> Self {
        Self { name: name.to_string(), parity: Parity::Even }
    }

    pub fn odd(name: &str) -> Self {
        Self { name: name.to_string(), parity: Parity::Odd }
    }

    /// Tensor product of graded objects: parity composes via XOR.
    pub fn tensor(&self, other: &Self) -> Self {
        Self {
            name: format!("{} ⊗ {}", self.name, other.name),
            parity: self.parity * other.parity,
        }
    }
}

impl fmt::Display for GradedObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[{}]", self.name, self.parity)
    }
}

// ---------------------------------------------------------------------------
// 2. Fermionic Morphism Metadata
// ---------------------------------------------------------------------------

/// Metadata for a morphism in a Z₂-graded category.
/// Extends `MorphismMeta` with parity information.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicMeta {
    pub base: MorphismMeta,
    pub parity: Parity,
    pub source_parity: Parity,
    pub target_parity: Parity,
}

impl FermionicMeta {
    pub fn new(
        base: MorphismMeta,
        parity: Parity,
        source_parity: Parity,
        target_parity: Parity,
    ) -> Self {
        Self { base, parity, source_parity, target_parity }
    }

    /// Compose metadata: g ∘ f.
    /// Parity of composition = |f| + |g| (mod 2).
    pub fn compose(f: &Self, g: &Self) -> Self {
        Self {
            base: MorphismMeta::compose(&f.base, &g.base),
            parity: f.parity * g.parity,
            source_parity: f.source_parity,
            target_parity: g.target_parity,
        }
    }

    /// Create an even (parity-preserving) morphism.
    pub fn even(base: MorphismMeta) -> Self {
        Self { base, parity: Parity::Even, source_parity: Parity::Even, target_parity: Parity::Even }
    }

    /// Create an odd (parity-flipping) morphism.
    pub fn odd(base: MorphismMeta) -> Self {
        Self { base, parity: Parity::Odd, source_parity: Parity::Even, target_parity: Parity::Odd }
    }
}

impl fmt::Display for FermionicMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} [parity={}]", self.base, self.parity)
    }
}

// ---------------------------------------------------------------------------
// 3. FermionicMorphism trait
// ---------------------------------------------------------------------------

/// A morphism in a Z₂-graded category that tracks parity.
pub trait FermionicMorphism<A, B>: Send + Sync {
    fn apply(&self, input: A) -> anyhow::Result<B>;
    fn fermionic_meta(&self) -> &FermionicMeta;

    fn parity(&self) -> Parity {
        self.fermionic_meta().parity
    }
}

// ---------------------------------------------------------------------------
// 4. Concrete implementations
// ---------------------------------------------------------------------------

/// A closure-based fermionic morphism.
pub struct FnFermionicMorphism<A, B> {
    meta: FermionicMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnFermionicMorphism<A, B> {
    pub fn new<F>(meta: FermionicMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self { meta, f: Arc::new(f) }
    }
}

impl<A: Send + Sync, B: Send + Sync> FermionicMorphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        (self.f)(input)
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

/// Also implement the base Morphism trait for interop.
impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        FermionicMorphism::apply(self, input)
    }
    fn meta(&self) -> &MorphismMeta {
        &self.meta.base
    }
}

/// Implement the unified GradedMorphism trait for fermionic morphisms.
/// This connects to the canonical Grade infrastructure in morphism.rs.
impl<A: Send + Sync, B: Send + Sync> GradedMorphism<A, B, Parity> for FnFermionicMorphism<A, B> {
    fn grade(&self) -> Parity {
        self.meta.parity
    }
}

// ---------------------------------------------------------------------------
// 5. Graded composition
// ---------------------------------------------------------------------------

/// Composed fermionic morphism: g ∘ f with parity tracking.
pub struct ComposedFermionicMorphism<A, B, C> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
}

impl<A, B, C> ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(
        f: Arc<dyn FermionicMorphism<A, B>>,
        g: Arc<dyn FermionicMorphism<B, C>>,
    ) -> Self {
        let meta = FermionicMeta::compose(f.fermionic_meta(), g.fermionic_meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> FermionicMorphism<A, C> for ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: A) -> anyhow::Result<C> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 6. Tensor product with Koszul sign rule
// ---------------------------------------------------------------------------

/// Result of a tensor product application, carrying the Koszul sign.
#[derive(Debug, Clone)]
pub struct KoszulResult<B1, B2> {
    pub left: B1,
    pub right: B2,
    pub sign: i8,
}

/// Tensor product of two fermionic morphisms with Koszul sign rule.
///
/// For `f: A₁ → B₁` and `g: A₂ → B₂`, the tensor `f ⊗ g`
/// acts on `(a₁, a₂)` producing `(f(a₁), g(a₂))` with a Koszul
/// sign from reordering: `(-1)^{|g|·|a₁|}`.
pub struct TensorProduct<A1, B1, A2, B2> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A1, B1>>,
    g: Arc<dyn FermionicMorphism<A2, B2>>,
}

impl<A1, B1, A2, B2> TensorProduct<A1, B1, A2, B2>
where
    A1: Send + Sync + 'static,
    B1: Send + Sync + 'static,
    A2: Send + Sync + 'static,
    B2: Send + Sync + 'static,
{
    pub fn new(
        f: Arc<dyn FermionicMorphism<A1, B1>>,
        g: Arc<dyn FermionicMorphism<A2, B2>>,
    ) -> Self {
        let f_meta = f.fermionic_meta();
        let g_meta = g.fermionic_meta();

        let base = MorphismMeta::new(
            &format!("{}_⊗_{}", f_meta.base.id, g_meta.base.id),
            &format!("{} ⊗ {}", f_meta.base.name, g_meta.base.name),
            &format!("{} ⊗ {}", f_meta.base.source, g_meta.base.source),
            &format!("{} ⊗ {}", f_meta.base.target, g_meta.base.target),
            MorphismKind::Pipeline,
        );

        let meta = FermionicMeta::new(
            base,
            f_meta.parity * g_meta.parity,
            f_meta.source_parity * g_meta.source_parity,
            f_meta.target_parity * g_meta.target_parity,
        );

        Self { meta, f, g }
    }

    /// Apply with Koszul sign tracking.
    ///
    /// The sign depends on the parity of g and the parity of the input a₁:
    /// `sign = (-1)^{|g|·|input_parity|}`.
    pub fn apply_koszul(
        &self,
        a1: A1,
        a2: A2,
        input_parity: Parity,
    ) -> anyhow::Result<KoszulResult<B1, B2>> {
        let b1 = self.f.apply(a1)?;
        let b2 = self.g.apply(a2)?;

        let sign = if self.g.parity() == Parity::Odd && input_parity == Parity::Odd {
            -1
        } else {
            1
        };

        Ok(KoszulResult { left: b1, right: b2, sign })
    }

    pub fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 7. Convenience constructors
// ---------------------------------------------------------------------------

/// Compose two fermionic morphisms: g ∘ f.
pub fn compose_fermionic<A, B, C>(
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
) -> Arc<dyn FermionicMorphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedFermionicMorphism::new(f, g))
}

/// Lift a pure function into an even fermionic morphism.
pub fn fermionic_arr<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Skill);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::even(base), f))
}

/// Lift a function into an odd (fermionic) morphism.
pub fn fermionic_arr_odd<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Skill);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::odd(base), f))
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graded_object_tensor() {
        let fermion = GradedObject::odd("ψ");
        let boson = GradedObject::even("φ");

        // fermion ⊗ fermion = even (boson)
        assert_eq!(fermion.tensor(&fermion).parity, Parity::Even);
        // fermion ⊗ boson = odd (fermion)
        assert_eq!(fermion.tensor(&boson).parity, Parity::Odd);
        // boson ⊗ boson = even
        assert_eq!(boson.tensor(&boson).parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_composition_parity() {
        let f_base = MorphismMeta::new("f", "f", "A", "B", MorphismKind::Skill);
        let g_base = MorphismMeta::new("g", "g", "B", "C", MorphismKind::Skill);

        let f = FermionicMeta::odd(f_base);
        let g = FermionicMeta::odd(g_base);
        let composed = FermionicMeta::compose(&f, &g);

        // odd ∘ odd = even
        assert_eq!(composed.parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_morphism_apply() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> = fermionic_arr(
            "double", "double", "Int", "Int",
            |x: i32| Ok(x * 2),
        );

        assert_eq!(f.apply(5).unwrap(), 10);
        assert_eq!(f.parity(), Parity::Even);
    }

    #[test]
    fn test_fermionic_composition() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> = fermionic_arr_odd(
            "negate", "negate", "Int", "Int",
            |x: i32| Ok(-x),
        );
        let g: Arc<dyn FermionicMorphism<i32, i32>> = fermionic_arr_odd(
            "add1", "add1", "Int", "Int",
            |x: i32| Ok(x + 1),
        );

        let gf = compose_fermionic(f, g);
        assert_eq!(gf.apply(5).unwrap(), -4); // add1(negate(5)) = -5 + 1 = -4
        assert_eq!(gf.parity(), Parity::Even); // odd ∘ odd = even
    }

    #[test]
    fn test_koszul_sign() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> = fermionic_arr(
            "id", "id", "Int", "Int", |x: i32| Ok(x),
        );
        let g: Arc<dyn FermionicMorphism<i32, i32>> = fermionic_arr_odd(
            "odd_id", "odd_id", "Int", "Int", |x: i32| Ok(x),
        );

        let tensor = TensorProduct::new(f, g);

        // Input has odd parity, g is odd → Koszul sign = -1.
        let result = tensor.apply_koszul(1, 2, Parity::Odd).unwrap();
        assert_eq!(result.sign, -1);

        // Input has even parity → Koszul sign = +1.
        let result = tensor.apply_koszul(1, 2, Parity::Even).unwrap();
        assert_eq!(result.sign, 1);
    }
}
// --- end source: omega_engine_v0/fermionic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fermionic.rs bytes=13170 sha256=c65d4828f797f7b01aa03414ab1f6bb246fbae7e7059c2319db289313ef3cee6

use serde::{Deserialize, Serialize};
use std::fmt;
use std::sync::Arc;

use crate::ascent::lambdas::l097::linear::Parity;
use crate::ascent::lambdas::l161::structcat::{
    Grade, GradedMorphism, Morphism, MorphismKind, MorphismMeta,
};

impl Grade for Parity {
    fn compose(&self, other: &Self) -> Self {
        *self * *other
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GradedObject {
    pub name: String,
    pub parity: Parity,
}

impl GradedObject {
    pub fn even(name: &str) -> Self {
        Self {
            name: name.to_string(),
            parity: Parity::Even,
        }
    }

    pub fn odd(name: &str) -> Self {
        Self {
            name: name.to_string(),
            parity: Parity::Odd,
        }
    }

    pub fn tensor(&self, other: &Self) -> Self {
        Self {
            name: format!("{} ⊗ {}", self.name, other.name),
            parity: self.parity * other.parity,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GradedValue<T> {
    pub value: T,
    pub parity: Parity,
}

impl<T> GradedValue<T> {
    pub fn even(value: T) -> Self {
        Self {
            value,
            parity: Parity::Even,
        }
    }

    pub fn odd(value: T) -> Self {
        Self {
            value,
            parity: Parity::Odd,
        }
    }
}

impl fmt::Display for GradedObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[{}]", self.name, self.parity)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicMeta {
    pub base: MorphismMeta,
    pub parity: Parity,
    pub source_parity: Parity,
    pub target_parity: Parity,
}

impl FermionicMeta {
    pub fn new(
        base: MorphismMeta,
        parity: Parity,
        source_parity: Parity,
        target_parity: Parity,
    ) -> Self {
        Self {
            base,
            parity,
            source_parity,
            target_parity,
        }
    }

    pub fn compose(f: &Self, g: &Self) -> Self {
        Self {
            base: MorphismMeta::compose(&f.base, &g.base),
            parity: f.parity * g.parity,
            source_parity: f.source_parity,
            target_parity: g.target_parity,
        }
    }

    pub fn even(base: MorphismMeta) -> Self {
        Self {
            base,
            parity: Parity::Even,
            source_parity: Parity::Even,
            target_parity: Parity::Even,
        }
    }

    pub fn odd(base: MorphismMeta) -> Self {
        Self {
            base,
            parity: Parity::Odd,
            source_parity: Parity::Even,
            target_parity: Parity::Odd,
        }
    }
}

impl fmt::Display for FermionicMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} [parity={}]", self.base, self.parity)
    }
}

pub trait FermionicMorphism<A, B>: Send + Sync {
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<B>>;
    fn fermionic_meta(&self) -> &FermionicMeta;

    fn parity(&self) -> Parity {
        self.fermionic_meta().parity
    }
}

pub struct FnFermionicMorphism<A, B> {
    meta: FermionicMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnFermionicMorphism<A, B> {
    pub fn new<F>(meta: FermionicMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self {
            meta,
            f: Arc::new(f),
        }
    }
}

impl<A: Send + Sync, B: Send + Sync> FermionicMorphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<B>> {
        if input.parity != self.meta.source_parity {
            anyhow::bail!(
                "Topological source boundary anomaly: expected parity {} but got {}",
                self.meta.source_parity,
                input.parity
            );
        }
        let out_val = (self.f)(input.value)?;
        Ok(GradedValue {
            value: out_val,
            parity: self.meta.target_parity,
        })
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnFermionicMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        let graded_input = GradedValue {
            value: input,
            parity: self.meta.source_parity,
        };
        let graded_output = FermionicMorphism::apply(self, graded_input)?;
        Ok(graded_output.value)
    }
    fn meta(&self) -> &MorphismMeta {
        &self.meta.base
    }
}

impl<A: Send + Sync, B: Send + Sync> GradedMorphism<A, B, Parity> for FnFermionicMorphism<A, B> {
    fn grade(&self) -> Parity {
        self.meta.parity
    }
}

pub struct ComposedFermionicMorphism<A, B, C> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
}

impl<A, B, C> ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(f: Arc<dyn FermionicMorphism<A, B>>, g: Arc<dyn FermionicMorphism<B, C>>) -> Self {
        assert_eq!(
            f.fermionic_meta().target_parity,
            g.fermionic_meta().source_parity,
            "Boundary obstruction: cannot glue morphisms with differing boundaries |{}| != |{}|",
            f.fermionic_meta().target_parity,
            g.fermionic_meta().source_parity
        );
        let meta = FermionicMeta::compose(f.fermionic_meta(), g.fermionic_meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> FermionicMorphism<A, C> for ComposedFermionicMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: GradedValue<A>) -> anyhow::Result<GradedValue<C>> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }
    fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

#[derive(Debug, Clone)]
pub struct KoszulResult<B1, B2> {
    pub left: B1,
    pub right: B2,
    pub sign: i8,
}

pub struct TensorProduct<A1, B1, A2, B2> {
    meta: FermionicMeta,
    f: Arc<dyn FermionicMorphism<A1, B1>>,
    g: Arc<dyn FermionicMorphism<A2, B2>>,
}

impl<A1, B1, A2, B2> TensorProduct<A1, B1, A2, B2>
where
    A1: Send + Sync + 'static,
    B1: Send + Sync + 'static,
    A2: Send + Sync + 'static,
    B2: Send + Sync + 'static,
{
    pub fn new(
        f: Arc<dyn FermionicMorphism<A1, B1>>,
        g: Arc<dyn FermionicMorphism<A2, B2>>,
    ) -> Self {
        let f_meta = f.fermionic_meta();
        let g_meta = g.fermionic_meta();

        let base = MorphismMeta::new(
            &format!("{}_⊗_{}", f_meta.base.id, g_meta.base.id),
            &format!("{} ⊗ {}", f_meta.base.name, g_meta.base.name),
            &format!("{} ⊗ {}", f_meta.base.source, g_meta.base.source),
            &format!("{} ⊗ {}", f_meta.base.target, g_meta.base.target),
            MorphismKind::Pipeline,
            vec![],
        );

        let meta = FermionicMeta::new(
            base,
            f_meta.parity * g_meta.parity,
            f_meta.source_parity * g_meta.source_parity,
            f_meta.target_parity * g_meta.target_parity,
        );

        Self { meta, f, g }
    }

    pub fn apply_koszul(
        &self,
        a1: GradedValue<A1>,
        a2: GradedValue<A2>,
    ) -> anyhow::Result<KoszulResult<GradedValue<B1>, GradedValue<B2>>> {
        let input_parity = a1.parity;
        let b1 = self.f.apply(a1)?;
        let b2 = self.g.apply(a2)?;

        let sign = if self.g.parity() == Parity::Odd && input_parity == Parity::Odd {
            -1
        } else {
            1
        };

        Ok(KoszulResult {
            left: b1,
            right: b2,
            sign,
        })
    }

    pub fn fermionic_meta(&self) -> &FermionicMeta {
        &self.meta
    }
}

pub fn compose_fermionic<A, B, C>(
    f: Arc<dyn FermionicMorphism<A, B>>,
    g: Arc<dyn FermionicMorphism<B, C>>,
) -> Arc<dyn FermionicMorphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedFermionicMorphism::new(f, g))
}

pub fn fermionic_arr<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::even(base), f))
}

pub fn fermionic_arr_odd<A, B, F>(
    id: &str,
    name: &str,
    source: &str,
    target: &str,
    f: F,
) -> Arc<dyn FermionicMorphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    let base = MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]);
    Arc::new(FnFermionicMorphism::new(FermionicMeta::odd(base), f))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graded_object_tensor() {
        let fermion = GradedObject::odd("ψ");
        let boson = GradedObject::even("φ");

        assert_eq!(fermion.tensor(&fermion).parity, Parity::Even);
        assert_eq!(fermion.tensor(&boson).parity, Parity::Odd);
        assert_eq!(boson.tensor(&boson).parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_composition_parity() {
        let f_base = MorphismMeta::new("f", "f", "A", "B", MorphismKind::Compute, vec![]);
        let g_base = MorphismMeta::new("g", "g", "B", "C", MorphismKind::Compute, vec![]);

        let f = FermionicMeta::odd(f_base);
        let g = FermionicMeta::odd(g_base);
        let composed = FermionicMeta::compose(&f, &g);

        assert_eq!(composed.parity, Parity::Even);
    }

    #[test]
    fn test_fermionic_morphism_apply() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            fermionic_arr("double", "double", "Int", "Int", |x: i32| Ok(x * 2));

        let res = f.apply(GradedValue::even(5)).unwrap();
        assert_eq!(res.value, 10);
        assert_eq!(res.parity, Parity::Even);
        assert_eq!(f.parity(), Parity::Even);
    }

    #[test]
    fn test_fermionic_composition() {
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            fermionic_arr_odd("negate", "negate", "Int", "Int", |x: i32| Ok(-x));

        let g_base = MorphismMeta::new("add1", "add1", "Int", "Int", MorphismKind::Compute, vec![]);
        let g_meta = FermionicMeta::new(g_base, Parity::Odd, Parity::Odd, Parity::Even);
        let g: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(g_meta, |x: i32| Ok(x + 1)));

        let gf = compose_fermionic(f, g);
        let res = gf.apply(GradedValue::even(5)).unwrap();
        assert_eq!(res.value, -4); // add1(negate(5)) = -5 + 1 = -4
        assert_eq!(res.parity, Parity::Even); // target parity of g is Even
        assert_eq!(gf.parity(), Parity::Even); // meta parity is odd ∘ odd = even
    }

    #[test]
    fn test_koszul_sign() {
        let f_base = MorphismMeta::new("id", "id", "Int", "Int", MorphismKind::Compute, vec![]);
        let f_meta = FermionicMeta::new(f_base, Parity::Even, Parity::Odd, Parity::Odd);
        let f: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(f_meta, |x: i32| Ok(x)));

        let g_base = MorphismMeta::new(
            "odd_id",
            "odd_id",
            "Int",
            "Int",
            MorphismKind::Compute,
            vec![],
        );
        let g_meta = FermionicMeta::new(g_base, Parity::Odd, Parity::Even, Parity::Odd);
        let g: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(g_meta, |x: i32| Ok(x)));

        let tensor = TensorProduct::new(f, g.clone());

        let result = tensor
            .apply_koszul(GradedValue::odd(1), GradedValue::even(2))
            .unwrap();
        assert_eq!(result.sign, -1);

        let f2_base = MorphismMeta::new("id2", "id2", "Int", "Int", MorphismKind::Compute, vec![]);
        let f2_meta = FermionicMeta::new(f2_base, Parity::Even, Parity::Even, Parity::Even);
        let f2: Arc<dyn FermionicMorphism<i32, i32>> =
            Arc::new(FnFermionicMorphism::new(f2_meta, |x: i32| Ok(x)));
        let tensor2 = TensorProduct::new(f2, g.clone());

        let result2 = tensor2
            .apply_koszul(GradedValue::even(1), GradedValue::even(2))
            .unwrap();
        assert_eq!(result2.sign, 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fermionic.rs
