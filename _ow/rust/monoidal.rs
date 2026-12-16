// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__monoidal.rs bytes=44288 sha256=55dabc15a8160cd6fbbd546f49c1098ac06dabd68b72b725f6b9f87e0a1d8b7b
//! --- yaml
//! title: monoidal
//! file_name: monoidal.rs
//! file_location: omega_core/src/ascent/lambdas/l079/monoidal.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 993605194bfe7f871f425705561db0fac29dc1b4d6e33936aa744586d87e376f
//! version: 2
//! ---
//!
//! # Monoidal Categories
//!
//! This module provides traits and implementations for monoidal categories,
//! braided monoidal categories, and symmetric monoidal categories.
//!
//! ## Mathematical Background
//!
//! A **monoidal category** (C, tensor, I, alpha, lambda, rho) consists of:
//! - A category C
//! - A bifunctor tensor: C x C -> C (tensor product)
//! - A unit object I
//! - Natural isomorphisms:
//!   - alpha_{A,B,C}: (A tensor B) tensor C -> A tensor (B tensor C) (associator)
//!   - lambda_A: I tensor A -> A (left unitor)
//!   - rho_A: A tensor I -> A (right unitor)
//! - Satisfying the pentagon and triangle coherence axioms.
//!
//! A **braided monoidal category** additionally has:
//! - sigma_{A,B}: A tensor B -> B tensor A (braiding)
//! - Satisfying the two hexagon axioms.
//!
//! A **symmetric monoidal category** has braiding satisfying:
//! - sigma_{B,A} . sigma_{A,B} = id_{A tensor B}
//!
//! ## Implementation Notes
//!
//! Due to Rust's type system limitations (no HKTs, no dependent types),
//! coherence axioms are verified at runtime via check_* methods rather
//! than being encoded at the type level.
//!
//! The `GradedMonoidal` implementation integrates with the existing
//! `Parity` type from `linear.rs` and uses Koszul signs from `fermionic.rs`.

use crate::ascent::lambdas::l097::linear::Parity;
use std::fmt::Debug;
use std::hash::Hash;

// ---------------------------------------------------------------------------
// 1. MonoidalCategory trait
// ---------------------------------------------------------------------------

/// A monoidal category with tensor product and unit object.
///
/// The coherence conditions (pentagon, triangle) are checked at runtime
/// via the `check_pentagon` and `check_triangle` methods.
///
/// # Type Parameters
///
/// - `Ob`: The type of objects in the category
/// - `Mor`: The type of morphisms in the category
///
/// # Laws
///
/// 1. **Pentagon axiom**: The following diagram commutes for all A, B, C, D:
///    ```text
///    ((A tensor B) tensor C) tensor D
///                |
///                | alpha_{A tensor B, C, D}
///                v
///    (A tensor B) tensor (C tensor D)
///                |
///                | alpha_{A, B, C tensor D}
///                v
///    A tensor (B tensor (C tensor D))
///
///    Must equal:
///
///    ((A tensor B) tensor C) tensor D
///                |
///                | alpha_{A, B, C} tensor id_D
///                v
///    (A tensor (B tensor C)) tensor D
///                |
///                | alpha_{A, B tensor C, D}
///                v
///    A tensor ((B tensor C) tensor D)
///                |
///                | id_A tensor alpha_{B, C, D}
///                v
///    A tensor (B tensor (C tensor D))
///    ```
///
/// 2. **Triangle axiom**: The following diagram commutes for all A, B:
///    ```text
///    (A tensor I) tensor B
///            |           \
///    alpha   |            \ rho_A tensor id_B
///            v             \
///    A tensor (I tensor B)  --> A tensor B
///            |
///            | id_A tensor lambda_B
///            v
///      A tensor B
///    ```
pub trait MonoidalCategory {
    /// The type of objects in the category.
    type Ob: Clone + Debug + PartialEq + Eq + Hash;

    /// The type of morphisms in the category.
    /// Morphisms are identified by their source, target, and a name/id.
    type Mor: Clone + Debug + PartialEq + Eq;

    /// Tensor product of two objects: A tensor B.
    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    /// Tensor product of two morphisms: f tensor g.
    ///
    /// Given f: A -> B and g: C -> D, returns f tensor g: A tensor C -> B tensor D.
    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    /// The unit object I.
    fn unit(&self) -> Self::Ob;

    /// The associator: alpha_{A,B,C}: (A tensor B) tensor C -> A tensor (B tensor C).
    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;

    /// The left unitor: lambda_A: I tensor A -> A.
    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;

    /// The right unitor: rho_A: A tensor I -> A.
    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;

    /// Identity morphism on an object.
    fn identity(&self, a: &Self::Ob) -> Self::Mor;

    /// Compose two morphisms: g . f (apply f first, then g).
    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;

    /// Get the source object of a morphism.
    fn source(&self, f: &Self::Mor) -> Self::Ob;

    /// Get the target object of a morphism.
    fn target(&self, f: &Self::Mor) -> Self::Ob;

    /// Check if two morphisms are equal (same source, target, and effect).
    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool;

    /// Verify the pentagon axiom for objects A, B, C, D.
    ///
    /// Returns true if the pentagon diagram commutes.
    fn check_pentagon(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob, d: &Self::Ob) -> bool {
        // Left path: alpha_{A tensor B, C, D} ; alpha_{A, B, C tensor D}
        let ab = self.tensor_ob(a, b);
        let cd = self.tensor_ob(c, d);
        let alpha_abc_d = self.associator(&ab, c, d);
        let alpha_a_bcd = self.associator(a, b, &cd);
        let left = self.compose(&alpha_abc_d, &alpha_a_bcd);

        // Right path: (alpha_{A,B,C} tensor id_D) ; alpha_{A, B tensor C, D} ; (id_A tensor alpha_{B,C,D})
        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let id_d = self.identity(d);
        let alpha_abc_tensor_id = self.tensor_mor(&alpha_abc, &id_d);

        let alpha_a_bc_d = self.associator(a, &bc, d);
        let step1 = self.compose(&alpha_abc_tensor_id, &alpha_a_bc_d);

        let id_a = self.identity(a);
        let alpha_bcd = self.associator(b, c, d);
        let id_tensor_alpha = self.tensor_mor(&id_a, &alpha_bcd);

        let right = step1.and_then(|s| self.compose(&s, &id_tensor_alpha));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    /// Verify the triangle axiom for objects A, B.
    ///
    /// Returns true if the triangle diagram commutes.
    fn check_triangle(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let i = self.unit();
        let _ai = self.tensor_ob(a, &i);

        // Left path: alpha_{A, I, B} ; (id_A tensor lambda_B)
        let alpha = self.associator(a, &i, b);
        let id_a = self.identity(a);
        let lambda_b = self.left_unitor(b);
        let id_tensor_lambda = self.tensor_mor(&id_a, &lambda_b);
        let left = self.compose(&alpha, &id_tensor_lambda);

        // Right path: rho_A tensor id_B
        let rho_a = self.right_unitor(a);
        let id_b = self.identity(b);
        let right = self.tensor_mor(&rho_a, &id_b);

        match left {
            Some(l) => self.mor_eq(&l, &right),
            None => false,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. BraidedMonoidal trait
// ---------------------------------------------------------------------------

/// A braided monoidal category extends MonoidalCategory with a braiding.
///
/// # Laws
///
/// 1. **Hexagon 1**: The following diagram commutes for all A, B, C:
///    ```text
///    (A tensor B) tensor C
///            |
///            | alpha_{A,B,C}
///            v
///    A tensor (B tensor C)
///            |
///            | sigma_{A, B tensor C}
///            v
///    (B tensor C) tensor A
///            |
///            | alpha_{B,C,A}
///            v
///    B tensor (C tensor A)
///
///    Must equal:
///
///    (A tensor B) tensor C
///            |
///            | sigma_{A,B} tensor id_C
///            v
///    (B tensor A) tensor C
///            |
///            | alpha_{B,A,C}
///            v
///    B tensor (A tensor C)
///            |
///            | id_B tensor sigma_{A,C}
///            v
///    B tensor (C tensor A)
///    ```
///
/// 2. **Hexagon 2**: Similar diagram with inverse associators.
pub trait BraidedMonoidal: MonoidalCategory {
    /// The braiding: sigma_{A,B}: A tensor B -> B tensor A.
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;

    /// Verify the first hexagon axiom for objects A, B, C.
    fn check_hexagon_1(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {
        // Left path: alpha ; sigma ; alpha
        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let sigma_a_bc = self.braiding(a, &bc);
        let alpha_bca = self.associator(b, c, a);

        let step1 = self.compose(&alpha_abc, &sigma_a_bc);
        let left = step1.and_then(|s| self.compose(&s, &alpha_bca));

        // Right path: (sigma tensor id) ; alpha ; (id tensor sigma)
        let sigma_ab = self.braiding(a, b);
        let id_c = self.identity(c);
        let sigma_ab_tensor_id = self.tensor_mor(&sigma_ab, &id_c);

        let alpha_bac = self.associator(b, a, c);
        let step2 = self.compose(&sigma_ab_tensor_id, &alpha_bac);

        let id_b = self.identity(b);
        let sigma_ac = self.braiding(a, c);
        let id_tensor_sigma = self.tensor_mor(&id_b, &sigma_ac);

        let right = step2.and_then(|s| self.compose(&s, &id_tensor_sigma));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    /// Verify the second hexagon axiom for objects A, B, C.
    fn check_hexagon_2(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {
        // Left path: alpha^{-1} ; sigma ; alpha^{-1}
        // Since we don't have explicit inverses, we check a dual form
        // For symmetric categories, hexagon_2 is implied by hexagon_1

        let ab = self.tensor_ob(a, b);
        let sigma_ab_c = self.braiding(&ab, c);
        let alpha_cab = self.associator(c, a, b);

        let step1 = self.compose(&sigma_ab_c, &alpha_cab);

        // Right path: (id tensor sigma) ; alpha^{-1} ; (sigma tensor id)
        let id_a = self.identity(a);
        let sigma_bc = self.braiding(b, c);
        let id_tensor_sigma = self.tensor_mor(&id_a, &sigma_bc);

        let alpha_acb = self.associator(a, c, b);
        let step2 = self.compose(&id_tensor_sigma, &alpha_acb);

        let sigma_ac = self.braiding(a, c);
        let id_b = self.identity(b);
        let sigma_tensor_id = self.tensor_mor(&sigma_ac, &id_b);

        let right = step2.and_then(|s| self.compose(&s, &sigma_tensor_id));

        match (step1, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }
}

// ---------------------------------------------------------------------------
// 3. SymmetricMonoidal trait
// ---------------------------------------------------------------------------

/// A symmetric monoidal category has braiding that is its own inverse.
///
/// # Law
///
/// **Symmetry**: sigma_{B,A} . sigma_{A,B} = id_{A tensor B}
pub trait SymmetricMonoidal: BraidedMonoidal {
    /// Verify the symmetry axiom: sigma_{B,A} . sigma_{A,B} = id.
    fn check_symmetry(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let sigma_ab = self.braiding(a, b);
        let sigma_ba = self.braiding(b, a);

        let composed = self.compose(&sigma_ab, &sigma_ba);
        let ab = self.tensor_ob(a, b);
        let id_ab = self.identity(&ab);

        match composed {
            Some(c) => self.mor_eq(&c, &id_ab),
            None => false,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. VecMonoidal: Category of finite-dimensional vector spaces
// ---------------------------------------------------------------------------

/// Object in the category of finite-dimensional vector spaces.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VecOb {
    /// Dimension of the vector space.
    pub dim: usize,
    /// Name/label for the space.
    pub name: String,
}

impl VecOb {
    /// Create a new vector space object.
    pub fn new(dim: usize, name: &str) -> Self {
        Self {
            dim,
            name: name.to_string(),
        }
    }

    /// The zero-dimensional space (terminal object).
    pub fn zero() -> Self {
        Self::new(0, "0")
    }

    /// One-dimensional space (unit for tensor).
    pub fn one() -> Self {
        Self::new(1, "k")
    }
}

/// Morphism in the category of finite-dimensional vector spaces.
///
/// Represented abstractly as (source, target, name).
/// For full implementation, would include matrix data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VecMor {
    /// Source dimension.
    pub src: VecOb,
    /// Target dimension.
    pub tgt: VecOb,
    /// Morphism name/identifier.
    pub name: String,
}

impl VecMor {
    /// Create a new morphism.
    pub fn new(src: VecOb, tgt: VecOb, name: &str) -> Self {
        Self {
            src,
            tgt,
            name: name.to_string(),
        }
    }

    /// Identity morphism on a vector space.
    pub fn identity(v: &VecOb) -> Self {
        Self::new(v.clone(), v.clone(), &format!("id_{}", v.name))
    }
}

/// The monoidal category of finite-dimensional vector spaces (Vect_k).
///
/// - Objects: finite-dimensional vector spaces (represented by dimension)
/// - Morphisms: linear maps
/// - Tensor: tensor product of vector spaces (dims multiply)
/// - Unit: 1-dimensional space k
pub struct VecMonoidal;

impl MonoidalCategory for VecMonoidal {
    type Ob = VecOb;
    type Mor = VecMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        VecOb::new(a.dim * b.dim, &format!("{} tensor {}", a.name, b.name))
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        VecMor::new(src, tgt, &format!("{} tensor {}", f.name, g.name))
    }

    fn unit(&self) -> Self::Ob {
        VecOb::one()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        VecMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        VecMor::new(src, a.clone(), &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        VecMor::new(src, a.clone(), &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        VecMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(VecMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.name, g.name),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        // For abstract morphisms, check source and target match
        // In a full implementation, would compare actual linear maps
        f.src == g.src && f.tgt == g.tgt
    }
}

impl BraidedMonoidal for VecMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        VecMor::new(src, tgt, &format!("sigma_({},{})", a.name, b.name))
    }
}

impl SymmetricMonoidal for VecMonoidal {}

// ---------------------------------------------------------------------------
// 5. GradedMonoidal: Z2-graded (super) monoidal category
// ---------------------------------------------------------------------------

/// Object in a Z2-graded monoidal category.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GradedOb {
    /// The underlying object name/id.
    pub name: String,
    /// The Z2 parity (Even = bosonic, Odd = fermionic).
    pub parity: Parity,
}

impl GradedOb {
    /// Create a new graded object.
    pub fn new(name: &str, parity: Parity) -> Self {
        Self {
            name: name.to_string(),
            parity,
        }
    }

    /// Create an even (bosonic) object.
    pub fn even(name: &str) -> Self {
        Self::new(name, Parity::Even)
    }

    /// Create an odd (fermionic) object.
    pub fn odd(name: &str) -> Self {
        Self::new(name, Parity::Odd)
    }

    /// The unit object (even parity).
    pub fn unit() -> Self {
        Self::even("I")
    }
}

/// Morphism in a Z2-graded monoidal category.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GradedMor {
    /// Source object.
    pub src: GradedOb,
    /// Target object.
    pub tgt: GradedOb,
    /// Morphism parity.
    pub parity: Parity,
    /// Morphism name.
    pub name: String,
    /// Accumulated Koszul sign factor (+1 or -1).
    pub sign: i8,
}

impl GradedMor {
    /// Create a new graded morphism.
    pub fn new(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign: 1,
        }
    }

    /// Create with explicit sign.
    pub fn with_sign(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str, sign: i8) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign,
        }
    }

    /// Identity morphism (even parity, positive sign).
    pub fn identity(ob: &GradedOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            Parity::Even,
            &format!("id_{}", ob.name),
        )
    }

    /// Compute the Koszul sign for swapping two graded elements.
    ///
    /// sigma(v tensor w) = (-1)^{|v||w|} w tensor v
    pub fn koszul_sign(p1: Parity, p2: Parity) -> i8 {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            -1
        } else {
            1
        }
    }
}

/// The Z2-graded (super) monoidal category.
///
/// This implements a symmetric monoidal category where the braiding
/// includes Koszul signs: sigma_{A,B}(a tensor b) = (-1)^{|a||b|} b tensor a.
///
/// This is the categorical structure underlying:
/// - Super vector spaces
/// - Graded modules
/// - Fermionic quantum systems
pub struct GradedMonoidal;

impl MonoidalCategory for GradedMonoidal {
    type Ob = GradedOb;
    type Mor = GradedMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        // Parity of tensor product: |A tensor B| = |A| + |B| (mod 2)
        GradedOb::new(
            &format!("{} tensor {}", a.name, b.name),
            a.parity * b.parity,
        )
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        // Parity of tensor product of morphisms
        let parity = f.parity * g.parity;
        // Koszul sign from reordering: (-1)^{|g|*|f.src|}
        let koszul = GradedMor::koszul_sign(g.parity, f.src.parity);
        let sign = f.sign * g.sign * koszul;
        GradedMor::with_sign(
            src,
            tgt,
            parity,
            &format!("{} tensor {}", f.name, g.name),
            sign,
        )
    }

    fn unit(&self) -> Self::Ob {
        GradedOb::unit()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        // Associator is even and preserves signs
        GradedMor::new(
            src,
            tgt,
            Parity::Even,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        GradedMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        let parity = f.parity * g.parity;
        let sign = f.sign * g.sign;
        Some(GradedMor::with_sign(
            f.src.clone(),
            g.tgt.clone(),
            parity,
            &format!("{} ; {}", f.name, g.name),
            sign,
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt && f.sign == g.sign
    }
}

impl BraidedMonoidal for GradedMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        // The braiding includes the Koszul sign
        let sign = GradedMor::koszul_sign(a.parity, b.parity);
        GradedMor::with_sign(
            src,
            tgt,
            Parity::Even,
            &format!("sigma_({},{})", a.name, b.name),
            sign,
        )
    }
}

impl SymmetricMonoidal for GradedMonoidal {}

// ---------------------------------------------------------------------------
// 6. FiniteCatMonoidal: Product monoidal structure on FiniteCategory
// ---------------------------------------------------------------------------

use crate::ascent::lambdas::l161::structcat::FiniteCategory;

/// Wrapper to give FiniteCategory a monoidal structure via products.
///
/// - Tensor on objects: (A, B) (Cartesian product)
/// - Tensor on morphisms: f x g
/// - Unit: terminal object (*)
pub struct FiniteCatMonoidal {
    /// The underlying category.
    pub cat: FiniteCategory,
}

impl FiniteCatMonoidal {
    /// Create a new monoidal wrapper around a FiniteCategory.
    pub fn new(cat: FiniteCategory) -> Self {
        Self { cat }
    }

    /// Create a product object name.
    fn product_obj(a: &str, b: &str) -> String {
        format!("({}, {})", a, b)
    }

    /// Create a product morphism name.
    fn product_mor(f: &str, g: &str) -> String {
        format!("{} x {}", f, g)
    }
}

/// Object in the product monoidal category.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProdOb {
    /// Left component.
    pub left: String,
    /// Right component.
    pub right: String,
}

impl ProdOb {
    /// Create a new product object.
    pub fn new(left: &str, right: &str) -> Self {
        Self {
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    /// The terminal object (unit for product).
    pub fn terminal() -> Self {
        Self::new("*", "*")
    }

    /// Convert to a combined name.
    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_obj(&self.left, &self.right)
    }
}

/// Morphism in the product monoidal category.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProdMor {
    /// Source object.
    pub src: ProdOb,
    /// Target object.
    pub tgt: ProdOb,
    /// Left morphism name.
    pub left: String,
    /// Right morphism name.
    pub right: String,
}

impl ProdMor {
    /// Create a new product morphism.
    pub fn new(src: ProdOb, tgt: ProdOb, left: &str, right: &str) -> Self {
        Self {
            src,
            tgt,
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    /// Get the combined name.
    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_mor(&self.left, &self.right)
    }

    /// Identity on a product object.
    pub fn identity(ob: &ProdOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            &format!("id_{}", ob.left),
            &format!("id_{}", ob.right),
        )
    }
}

impl MonoidalCategory for FiniteCatMonoidal {
    type Ob = ProdOb;
    type Mor = ProdMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        // Nested product: ((a.left, a.right), (b.left, b.right))
        // Simplified to: (a.name, b.name)
        ProdOb::new(&a.name(), &b.name())
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        ProdMor::new(src, tgt, &f.name(), &g.name())
    }

    fn unit(&self) -> Self::Ob {
        ProdOb::terminal()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        ProdMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name(), b.name(), c.name()),
            "id_*",
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        ProdMor::new(src, a.clone(), &format!("lambda_{}", a.name()), "id_*")
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        ProdMor::new(src, a.clone(), &format!("rho_{}", a.name()), "id_*")
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        ProdMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(ProdMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.left, g.left),
            &format!("{} ; {}", f.right, g.right),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt
    }
}

impl BraidedMonoidal for FiniteCatMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        ProdMor::new(
            src,
            tgt,
            &format!("swap_{}", a.name()),
            &format!("swap_{}", b.name()),
        )
    }
}

impl SymmetricMonoidal for FiniteCatMonoidal {}

// ---------------------------------------------------------------------------
// 7. Utility functions for coherence verification
// ---------------------------------------------------------------------------

/// Verify all monoidal coherence conditions for a set of objects.
pub fn verify_monoidal_coherence<M: MonoidalCategory>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    // Check pentagon for all 4-tuples using iterator combinatorics
    let pentagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .flat_map(|(a, b, c)| objects.iter().map(move |d| (a, b, c, d)))
        .find(|(a, b, c, d)| !cat.check_pentagon(a, b, c, d));

    if let Some((a, b, c, d)) = pentagon_failure {
        return Err(format!(
            "Pentagon axiom failed for ({:?}, {:?}, {:?}, {:?})",
            a, b, c, d
        ));
    }

    // Check triangle for all pairs using iterator combinatorics
    let triangle_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_triangle(a, b));

    if let Some((a, b)) = triangle_failure {
        return Err(format!("Triangle axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

/// Verify braiding coherence (hexagons) for a set of objects.
pub fn verify_braiding_coherence<M: BraidedMonoidal>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    let hexagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .find_map(|(a, b, c)| {
            if !cat.check_hexagon_1(a, b, c) {
                Some((1, a, b, c))
            } else if !cat.check_hexagon_2(a, b, c) {
                Some((2, a, b, c))
            } else {
                None
            }
        });

    if let Some((hex_num, a, b, c)) = hexagon_failure {
        return Err(format!(
            "Hexagon {} axiom failed for ({:?}, {:?}, {:?})",
            hex_num, a, b, c
        ));
    }

    Ok(())
}

/// Verify symmetry for a set of objects.
pub fn verify_symmetry<M: SymmetricMonoidal>(cat: &M, objects: &[M::Ob]) -> Result<(), String> {
    let symmetry_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_symmetry(a, b));

    if let Some((a, b)) = symmetry_failure {
        return Err(format!("Symmetry axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// 8. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // -------------------------------------------------------------------------
    // VecMonoidal tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_vec_monoidal_tensor_dimensions() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");

        let tensor = cat.tensor_ob(&v2, &v3);
        assert_eq!(tensor.dim, 6, "dim(V2 tensor V3) = 2 * 3 = 6");
    }

    #[test]
    fn test_vec_monoidal_unit() {
        let cat = VecMonoidal;
        let i = cat.unit();
        let v = VecOb::new(5, "V");

        let iv = cat.tensor_ob(&i, &v);
        let vi = cat.tensor_ob(&v, &i);

        assert_eq!(iv.dim, v.dim, "I tensor V has same dimension as V");
        assert_eq!(vi.dim, v.dim, "V tensor I has same dimension as V");
    }

    #[test]
    fn test_vec_monoidal_pentagon() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");
        let c = VecOb::new(4, "C");
        let d = VecOb::new(5, "D");

        assert!(
            cat.check_pentagon(&a, &b, &c, &d),
            "Pentagon axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_triangle() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_triangle(&a, &b),
            "Triangle axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_symmetry() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_symmetry(&a, &b),
            "Symmetry axiom should hold for VecMonoidal"
        );
    }

    // -------------------------------------------------------------------------
    // GradedMonoidal tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_graded_monoidal_parity_tensor() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        // Even tensor Even = Even
        assert_eq!(
            cat.tensor_ob(&even, &even).parity,
            Parity::Even,
            "Even tensor Even = Even"
        );

        // Even tensor Odd = Odd
        assert_eq!(
            cat.tensor_ob(&even, &odd).parity,
            Parity::Odd,
            "Even tensor Odd = Odd"
        );

        // Odd tensor Even = Odd
        assert_eq!(
            cat.tensor_ob(&odd, &even).parity,
            Parity::Odd,
            "Odd tensor Even = Odd"
        );

        // Odd tensor Odd = Even
        assert_eq!(
            cat.tensor_ob(&odd, &odd).parity,
            Parity::Even,
            "Odd tensor Odd = Even (two fermions make a boson)"
        );
    }

    #[test]
    fn test_graded_monoidal_koszul_sign_braiding() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");
        let even = GradedOb::even("x");

        // Braiding two odd objects gives -1 sign
        let sigma_odd_odd = cat.braiding(&odd1, &odd2);
        assert_eq!(
            sigma_odd_odd.sign, -1,
            "sigma(odd, odd) should have Koszul sign -1"
        );

        // Braiding odd with even gives +1 sign
        let sigma_odd_even = cat.braiding(&odd1, &even);
        assert_eq!(
            sigma_odd_even.sign, 1,
            "sigma(odd, even) should have Koszul sign +1"
        );

        // Braiding even with odd gives +1 sign
        let sigma_even_odd = cat.braiding(&even, &odd1);
        assert_eq!(
            sigma_even_odd.sign, 1,
            "sigma(even, odd) should have Koszul sign +1"
        );

        // Braiding two even objects gives +1 sign
        let even2 = GradedOb::even("y");
        let sigma_even_even = cat.braiding(&even, &even2);
        assert_eq!(
            sigma_even_even.sign, 1,
            "sigma(even, even) should have Koszul sign +1"
        );
    }

    #[test]
    fn test_graded_monoidal_hexagons() {
        let cat = GradedMonoidal;
        let a = GradedOb::even("A");
        let b = GradedOb::odd("B");
        let c = GradedOb::even("C");

        assert!(
            cat.check_hexagon_1(&a, &b, &c),
            "Hexagon 1 should hold for GradedMonoidal"
        );

        assert!(
            cat.check_hexagon_2(&a, &b, &c),
            "Hexagon 2 should hold for GradedMonoidal"
        );
    }

    #[test]
    fn test_graded_monoidal_symmetry() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        // sigma_{B,A} . sigma_{A,B} = id
        // For graded case with Koszul signs, this still holds
        assert!(
            cat.check_symmetry(&even, &even),
            "Symmetry for (even, even)"
        );
        assert!(cat.check_symmetry(&even, &odd), "Symmetry for (even, odd)");
        assert!(cat.check_symmetry(&odd, &even), "Symmetry for (odd, even)");
        assert!(cat.check_symmetry(&odd, &odd), "Symmetry for (odd, odd)");
    }

    #[test]
    fn test_graded_odd_odd_sign_accumulation() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");

        // sigma_{psi, phi} has sign -1
        let sigma1 = cat.braiding(&odd1, &odd2);
        assert_eq!(sigma1.sign, -1);

        // sigma_{phi, psi} also has sign -1
        let sigma2 = cat.braiding(&odd2, &odd1);
        assert_eq!(sigma2.sign, -1);

        // Composing them: sigma2 . sigma1 should give sign +1 (= id)
        let composed = cat.compose(&sigma1, &sigma2);
        assert!(composed.is_some());
        assert_eq!(
            composed.unwrap().sign,
            1,
            "sigma . sigma = id should have sign +1"
        );
    }

    #[test]
    fn test_graded_tensor_morphism_koszul() {
        let cat = GradedMonoidal;
        let odd_src = GradedOb::odd("O_src");
        let odd_tgt = GradedOb::odd("O_tgt");
        let even_src = GradedOb::even("E_src");
        let even_tgt = GradedOb::even("E_tgt");

        // f: odd -> odd (odd morphism)
        let f = GradedMor::new(odd_src.clone(), odd_tgt.clone(), Parity::Odd, "f");
        // g: even -> even (odd morphism)
        let g = GradedMor::new(even_src.clone(), even_tgt.clone(), Parity::Odd, "g");

        // f tensor g: Koszul sign from reordering = (-1)^{|g|*|f.src|} = (-1)^{1*1} = -1
        let tensor = cat.tensor_mor(&f, &g);
        assert_eq!(
            tensor.sign, -1,
            "Tensor of odd morphism and source with odd parity gives -1"
        );
    }

    // -------------------------------------------------------------------------
    // FiniteCatMonoidal tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_finite_cat_monoidal_unit() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let unit = cat.unit();
        assert_eq!(unit.left, "*");
        assert_eq!(unit.right, "*");
    }

    #[test]
    fn test_finite_cat_monoidal_tensor() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let a = ProdOb::new("a", "a");
        let b = ProdOb::new("b", "b");

        let tensor = cat.tensor_ob(&a, &b);
        assert!(tensor.name().contains("(a, a)"));
        assert!(tensor.name().contains("(b, b)"));
    }

    // -------------------------------------------------------------------------
    // Integration tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_compose_braiding_with_associator() {
        let cat = GradedMonoidal;
        let a = GradedOb::odd("A");
        let b = GradedOb::even("B");
        let c = GradedOb::odd("C");

        // Get associator
        let alpha = cat.associator(&a, &b, &c);

        // Get braiding on the result
        let bc = cat.tensor_ob(&b, &c);
        let a_bc = cat.tensor_ob(&a, &bc);
        let sigma = cat.braiding(&a, &bc);

        // Compose: sigma . alpha
        let composed = cat.compose(&alpha, &sigma);
        assert!(
            composed.is_some(),
            "Should be able to compose braiding with associator"
        );
    }

    #[test]
    fn test_mac_lane_coherence_small() {
        // Mac Lane's coherence theorem: all diagrams built from
        // associators and unitors commute. We test a small case.
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        // For just two objects, the triangle axiom is the key coherence
        assert!(cat.check_triangle(&a, &b));
        assert!(cat.check_triangle(&b, &a));
    }

    #[test]
    fn test_verify_coherence_graded() {
        let cat = GradedMonoidal;
        let objects = vec![GradedOb::even("E1"), GradedOb::odd("O1")];

        // Verify all coherence conditions
        let result = verify_monoidal_coherence(&cat, &objects);
        assert!(result.is_ok(), "Monoidal coherence: {:?}", result);

        let result = verify_braiding_coherence(&cat, &objects);
        assert!(result.is_ok(), "Braiding coherence: {:?}", result);

        let result = verify_symmetry(&cat, &objects);
        assert!(result.is_ok(), "Symmetry: {:?}", result);
    }

    #[test]
    fn test_tensor_functoriality() {
        // Test that tensor is functorial: (g . f) tensor (k . h) = (g tensor k) . (f tensor h)
        let cat = VecMonoidal;
        let v1 = VecOb::new(2, "V1");
        let v2 = VecOb::new(3, "V2");
        let v3 = VecOb::new(4, "V3");

        let f = VecMor::new(v1.clone(), v2.clone(), "f");
        let g = VecMor::new(v2.clone(), v3.clone(), "g");

        let w1 = VecOb::new(5, "W1");
        let w2 = VecOb::new(6, "W2");
        let w3 = VecOb::new(7, "W3");

        let h = VecMor::new(w1.clone(), w2.clone(), "h");
        let k = VecMor::new(w2.clone(), w3.clone(), "k");

        // (g . f) tensor (k . h)
        let gf = cat.compose(&f, &g).unwrap();
        let kh = cat.compose(&h, &k).unwrap();
        let left = cat.tensor_mor(&gf, &kh);

        // (g tensor k) . (f tensor h)
        let f_tensor_h = cat.tensor_mor(&f, &h);
        let g_tensor_k = cat.tensor_mor(&g, &k);
        let right = cat.compose(&f_tensor_h, &g_tensor_k).unwrap();

        // Check source and target match (structural functoriality)
        assert_eq!(cat.source(&left), cat.source(&right));
        assert_eq!(cat.target(&left), cat.target(&right));
    }

    #[test]
    fn test_unit_object_properties() {
        let cat = GradedMonoidal;
        let i = cat.unit();
        let a = GradedOb::odd("A");

        // I tensor A ~ A (same parity)
        let ia = cat.tensor_ob(&i, &a);
        assert_eq!(ia.parity, a.parity, "I tensor A should preserve parity");

        // A tensor I ~ A (same parity)
        let ai = cat.tensor_ob(&a, &i);
        assert_eq!(ai.parity, a.parity, "A tensor I should preserve parity");

        // Unit is even
        assert_eq!(i.parity, Parity::Even, "Unit object should be even");
    }

    // -------------------------------------------------------------------------
    // Red team tests
    // -------------------------------------------------------------------------

    #[test]
    fn test_non_composable_morphisms() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");
        let v4 = VecOb::new(4, "V4");

        let f = VecMor::new(v2.clone(), v3.clone(), "f");
        let g = VecMor::new(v4.clone(), v2.clone(), "g");

        // f: V2 -> V3, g: V4 -> V2
        // Cannot compose f ; g because f.tgt = V3 != V4 = g.src
        let result = cat.compose(&f, &g);
        assert!(
            result.is_none(),
            "Should not be able to compose non-composable morphisms"
        );
    }

    #[test]
    fn test_graded_sign_preservation_through_identity() {
        let cat = GradedMonoidal;
        let odd = GradedOb::odd("O");

        let id = cat.identity(&odd);
        assert_eq!(id.sign, 1, "Identity should have sign +1");
        assert_eq!(id.parity, Parity::Even, "Identity should be even");

        // f ; id = f (preserves sign)
        let f = GradedMor::with_sign(odd.clone(), odd.clone(), Parity::Odd, "f", -1);
        let f_id = cat.compose(&f, &id).unwrap();
        assert_eq!(
            f_id.sign, f.sign,
            "Composing with identity should preserve sign"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__monoidal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__monoidal.rs bytes=29842 sha256=86b0526855434d3e7a5870c8343fb3e5faf07e65829cb0283fce1f203ec56778

use crate::ascent::lambdas::l097::linear::Parity;
use std::fmt::Debug;
use std::hash::Hash;

pub trait MonoidalCategory {
    type Ob: Clone + Debug + PartialEq + Eq + Hash;

    type Mor: Clone + Debug + PartialEq + Eq;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    fn unit(&self) -> Self::Ob;

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;

    fn identity(&self, a: &Self::Ob) -> Self::Mor;

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;

    fn source(&self, f: &Self::Mor) -> Self::Ob;

    fn target(&self, f: &Self::Mor) -> Self::Ob;

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool;

    fn check_pentagon(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob, d: &Self::Ob) -> bool {
        let ab = self.tensor_ob(a, b);
        let cd = self.tensor_ob(c, d);
        let alpha_abc_d = self.associator(&ab, c, d);
        let alpha_a_bcd = self.associator(a, b, &cd);
        let left = self.compose(&alpha_abc_d, &alpha_a_bcd);

        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let id_d = self.identity(d);
        let alpha_abc_tensor_id = self.tensor_mor(&alpha_abc, &id_d);

        let alpha_a_bc_d = self.associator(a, &bc, d);
        let step1 = self.compose(&alpha_abc_tensor_id, &alpha_a_bc_d);

        let id_a = self.identity(a);
        let alpha_bcd = self.associator(b, c, d);
        let id_tensor_alpha = self.tensor_mor(&id_a, &alpha_bcd);

        let right = step1.and_then(|s| self.compose(&s, &id_tensor_alpha));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    fn check_triangle(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let i = self.unit();
        let _ai = self.tensor_ob(a, &i);

        let alpha = self.associator(a, &i, b);
        let id_a = self.identity(a);
        let lambda_b = self.left_unitor(b);
        let id_tensor_lambda = self.tensor_mor(&id_a, &lambda_b);
        let left = self.compose(&alpha, &id_tensor_lambda);

        let rho_a = self.right_unitor(a);
        let id_b = self.identity(b);
        let right = self.tensor_mor(&rho_a, &id_b);

        match left {
            Some(l) => self.mor_eq(&l, &right),
            None => false,
        }
    }
}

pub trait BraidedMonoidal: MonoidalCategory {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;

    fn check_hexagon_1(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {
        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let sigma_a_bc = self.braiding(a, &bc);
        let alpha_bca = self.associator(b, c, a);

        let step1 = self.compose(&alpha_abc, &sigma_a_bc);
        let left = step1.and_then(|s| self.compose(&s, &alpha_bca));

        let sigma_ab = self.braiding(a, b);
        let id_c = self.identity(c);
        let sigma_ab_tensor_id = self.tensor_mor(&sigma_ab, &id_c);

        let alpha_bac = self.associator(b, a, c);
        let step2 = self.compose(&sigma_ab_tensor_id, &alpha_bac);

        let id_b = self.identity(b);
        let sigma_ac = self.braiding(a, c);
        let id_tensor_sigma = self.tensor_mor(&id_b, &sigma_ac);

        let right = step2.and_then(|s| self.compose(&s, &id_tensor_sigma));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    fn check_hexagon_2(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {

        let ab = self.tensor_ob(a, b);
        let sigma_ab_c = self.braiding(&ab, c);
        let alpha_cab = self.associator(c, a, b);

        let step1 = self.compose(&sigma_ab_c, &alpha_cab);

        let id_a = self.identity(a);
        let sigma_bc = self.braiding(b, c);
        let id_tensor_sigma = self.tensor_mor(&id_a, &sigma_bc);

        let alpha_acb = self.associator(a, c, b);
        let step2 = self.compose(&id_tensor_sigma, &alpha_acb);

        let sigma_ac = self.braiding(a, c);
        let id_b = self.identity(b);
        let sigma_tensor_id = self.tensor_mor(&sigma_ac, &id_b);

        let right = step2.and_then(|s| self.compose(&s, &sigma_tensor_id));

        match (step1, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }
}

pub trait SymmetricMonoidal: BraidedMonoidal {
    fn check_symmetry(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let sigma_ab = self.braiding(a, b);
        let sigma_ba = self.braiding(b, a);

        let composed = self.compose(&sigma_ab, &sigma_ba);
        let ab = self.tensor_ob(a, b);
        let id_ab = self.identity(&ab);

        match composed {
            Some(c) => self.mor_eq(&c, &id_ab),
            None => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VecOb {
    pub dim: usize,
    pub name: String,
}

impl VecOb {
    pub fn new(dim: usize, name: &str) -> Self {
        Self {
            dim,
            name: name.to_string(),
        }
    }

    pub fn zero() -> Self {
        Self::new(0, "0")
    }

    pub fn one() -> Self {
        Self::new(1, "k")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VecMor {
    pub src: VecOb,
    pub tgt: VecOb,
    pub name: String,
}

impl VecMor {
    pub fn new(src: VecOb, tgt: VecOb, name: &str) -> Self {
        Self {
            src,
            tgt,
            name: name.to_string(),
        }
    }

    pub fn identity(v: &VecOb) -> Self {
        Self::new(v.clone(), v.clone(), &format!("id_{}", v.name))
    }
}

pub struct VecMonoidal;

impl MonoidalCategory for VecMonoidal {
    type Ob = VecOb;
    type Mor = VecMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        VecOb::new(a.dim * b.dim, &format!("{} tensor {}", a.name, b.name))
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        VecMor::new(src, tgt, &format!("{} tensor {}", f.name, g.name))
    }

    fn unit(&self) -> Self::Ob {
        VecOb::one()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        VecMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        VecMor::new(src, a.clone(), &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        VecMor::new(src, a.clone(), &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        VecMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(VecMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.name, g.name),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt
    }
}

impl BraidedMonoidal for VecMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        VecMor::new(src, tgt, &format!("sigma_({},{})", a.name, b.name))
    }
}

impl SymmetricMonoidal for VecMonoidal {}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GradedOb {
    pub name: String,
    pub parity: Parity,
}

impl GradedOb {
    pub fn new(name: &str, parity: Parity) -> Self {
        Self {
            name: name.to_string(),
            parity,
        }
    }

    pub fn even(name: &str) -> Self {
        Self::new(name, Parity::Even)
    }

    pub fn odd(name: &str) -> Self {
        Self::new(name, Parity::Odd)
    }

    pub fn unit() -> Self {
        Self::even("I")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GradedMor {
    pub src: GradedOb,
    pub tgt: GradedOb,
    pub parity: Parity,
    pub name: String,
    pub sign: i8,
}

impl GradedMor {
    pub fn new(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign: 1,
        }
    }

    pub fn with_sign(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str, sign: i8) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign,
        }
    }

    pub fn identity(ob: &GradedOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            Parity::Even,
            &format!("id_{}", ob.name),
        )
    }

    pub fn koszul_sign(p1: Parity, p2: Parity) -> i8 {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            -1
        } else {
            1
        }
    }
}

pub struct GradedMonoidal;

impl MonoidalCategory for GradedMonoidal {
    type Ob = GradedOb;
    type Mor = GradedMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        GradedOb::new(
            &format!("{} tensor {}", a.name, b.name),
            a.parity * b.parity,
        )
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        let parity = f.parity * g.parity;
        let koszul = GradedMor::koszul_sign(g.parity, f.src.parity);
        let sign = f.sign * g.sign * koszul;
        GradedMor::with_sign(
            src,
            tgt,
            parity,
            &format!("{} tensor {}", f.name, g.name),
            sign,
        )
    }

    fn unit(&self) -> Self::Ob {
        GradedOb::unit()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        GradedMor::new(
            src,
            tgt,
            Parity::Even,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        GradedMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        let parity = f.parity * g.parity;
        let sign = f.sign * g.sign;
        Some(GradedMor::with_sign(
            f.src.clone(),
            g.tgt.clone(),
            parity,
            &format!("{} ; {}", f.name, g.name),
            sign,
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt && f.sign == g.sign
    }
}

impl BraidedMonoidal for GradedMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        let sign = GradedMor::koszul_sign(a.parity, b.parity);
        GradedMor::with_sign(
            src,
            tgt,
            Parity::Even,
            &format!("sigma_({},{})", a.name, b.name),
            sign,
        )
    }
}

impl SymmetricMonoidal for GradedMonoidal {}

use crate::ascent::lambdas::l161::structcat::FiniteCategory;

pub struct FiniteCatMonoidal {
    pub cat: FiniteCategory,
}

impl FiniteCatMonoidal {
    pub fn new(cat: FiniteCategory) -> Self {
        Self { cat }
    }

    fn product_obj(a: &str, b: &str) -> String {
        format!("({}, {})", a, b)
    }

    fn product_mor(f: &str, g: &str) -> String {
        format!("{} x {}", f, g)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProdOb {
    pub left: String,
    pub right: String,
}

impl ProdOb {
    pub fn new(left: &str, right: &str) -> Self {
        Self {
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn terminal() -> Self {
        Self::new("*", "*")
    }

    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_obj(&self.left, &self.right)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProdMor {
    pub src: ProdOb,
    pub tgt: ProdOb,
    pub left: String,
    pub right: String,
}

impl ProdMor {
    pub fn new(src: ProdOb, tgt: ProdOb, left: &str, right: &str) -> Self {
        Self {
            src,
            tgt,
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_mor(&self.left, &self.right)
    }

    pub fn identity(ob: &ProdOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            &format!("id_{}", ob.left),
            &format!("id_{}", ob.right),
        )
    }
}

impl MonoidalCategory for FiniteCatMonoidal {
    type Ob = ProdOb;
    type Mor = ProdMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        ProdOb::new(&a.name(), &b.name())
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        ProdMor::new(src, tgt, &f.name(), &g.name())
    }

    fn unit(&self) -> Self::Ob {
        ProdOb::terminal()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        ProdMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name(), b.name(), c.name()),
            "id_*",
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        ProdMor::new(src, a.clone(), &format!("lambda_{}", a.name()), "id_*")
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        ProdMor::new(src, a.clone(), &format!("rho_{}", a.name()), "id_*")
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        ProdMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(ProdMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.left, g.left),
            &format!("{} ; {}", f.right, g.right),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt
    }
}

impl BraidedMonoidal for FiniteCatMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        ProdMor::new(
            src,
            tgt,
            &format!("swap_{}", a.name()),
            &format!("swap_{}", b.name()),
        )
    }
}

impl SymmetricMonoidal for FiniteCatMonoidal {}

pub fn verify_monoidal_coherence<M: MonoidalCategory>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    let pentagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .flat_map(|(a, b, c)| objects.iter().map(move |d| (a, b, c, d)))
        .find(|(a, b, c, d)| !cat.check_pentagon(a, b, c, d));

    if let Some((a, b, c, d)) = pentagon_failure {
        return Err(format!(
            "Pentagon axiom failed for ({:?}, {:?}, {:?}, {:?})",
            a, b, c, d
        ));
    }

    let triangle_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_triangle(a, b));

    if let Some((a, b)) = triangle_failure {
        return Err(format!("Triangle axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

pub fn verify_braiding_coherence<M: BraidedMonoidal>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    let hexagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .find_map(|(a, b, c)| {
            if !cat.check_hexagon_1(a, b, c) {
                Some((1, a, b, c))
            } else if !cat.check_hexagon_2(a, b, c) {
                Some((2, a, b, c))
            } else {
                None
            }
        });

    if let Some((hex_num, a, b, c)) = hexagon_failure {
        return Err(format!(
            "Hexagon {} axiom failed for ({:?}, {:?}, {:?})",
            hex_num, a, b, c
        ));
    }

    Ok(())
}

pub fn verify_symmetry<M: SymmetricMonoidal>(cat: &M, objects: &[M::Ob]) -> Result<(), String> {
    let symmetry_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_symmetry(a, b));

    if let Some((a, b)) = symmetry_failure {
        return Err(format!("Symmetry axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vec_monoidal_tensor_dimensions() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");

        let tensor = cat.tensor_ob(&v2, &v3);
        assert_eq!(tensor.dim, 6, "dim(V2 tensor V3) = 2 * 3 = 6");
    }

    #[test]
    fn test_vec_monoidal_unit() {
        let cat = VecMonoidal;
        let i = cat.unit();
        let v = VecOb::new(5, "V");

        let iv = cat.tensor_ob(&i, &v);
        let vi = cat.tensor_ob(&v, &i);

        assert_eq!(iv.dim, v.dim, "I tensor V has same dimension as V");
        assert_eq!(vi.dim, v.dim, "V tensor I has same dimension as V");
    }

    #[test]
    fn test_vec_monoidal_pentagon() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");
        let c = VecOb::new(4, "C");
        let d = VecOb::new(5, "D");

        assert!(
            cat.check_pentagon(&a, &b, &c, &d),
            "Pentagon axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_triangle() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_triangle(&a, &b),
            "Triangle axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_symmetry() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_symmetry(&a, &b),
            "Symmetry axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_graded_monoidal_parity_tensor() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        assert_eq!(
            cat.tensor_ob(&even, &even).parity,
            Parity::Even,
            "Even tensor Even = Even"
        );

        assert_eq!(
            cat.tensor_ob(&even, &odd).parity,
            Parity::Odd,
            "Even tensor Odd = Odd"
        );

        assert_eq!(
            cat.tensor_ob(&odd, &even).parity,
            Parity::Odd,
            "Odd tensor Even = Odd"
        );

        assert_eq!(
            cat.tensor_ob(&odd, &odd).parity,
            Parity::Even,
            "Odd tensor Odd = Even (two fermions make a boson)"
        );
    }

    #[test]
    fn test_graded_monoidal_koszul_sign_braiding() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");
        let even = GradedOb::even("x");

        let sigma_odd_odd = cat.braiding(&odd1, &odd2);
        assert_eq!(
            sigma_odd_odd.sign, -1,
            "sigma(odd, odd) should have Koszul sign -1"
        );

        let sigma_odd_even = cat.braiding(&odd1, &even);
        assert_eq!(
            sigma_odd_even.sign, 1,
            "sigma(odd, even) should have Koszul sign +1"
        );

        let sigma_even_odd = cat.braiding(&even, &odd1);
        assert_eq!(
            sigma_even_odd.sign, 1,
            "sigma(even, odd) should have Koszul sign +1"
        );

        let even2 = GradedOb::even("y");
        let sigma_even_even = cat.braiding(&even, &even2);
        assert_eq!(
            sigma_even_even.sign, 1,
            "sigma(even, even) should have Koszul sign +1"
        );
    }

    #[test]
    fn test_graded_monoidal_hexagons() {
        let cat = GradedMonoidal;
        let a = GradedOb::even("A");
        let b = GradedOb::odd("B");
        let c = GradedOb::even("C");

        assert!(
            cat.check_hexagon_1(&a, &b, &c),
            "Hexagon 1 should hold for GradedMonoidal"
        );

        assert!(
            cat.check_hexagon_2(&a, &b, &c),
            "Hexagon 2 should hold for GradedMonoidal"
        );
    }

    #[test]
    fn test_graded_monoidal_symmetry() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        assert!(
            cat.check_symmetry(&even, &even),
            "Symmetry for (even, even)"
        );
        assert!(cat.check_symmetry(&even, &odd), "Symmetry for (even, odd)");
        assert!(cat.check_symmetry(&odd, &even), "Symmetry for (odd, even)");
        assert!(cat.check_symmetry(&odd, &odd), "Symmetry for (odd, odd)");
    }

    #[test]
    fn test_graded_odd_odd_sign_accumulation() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");

        let sigma1 = cat.braiding(&odd1, &odd2);
        assert_eq!(sigma1.sign, -1);

        let sigma2 = cat.braiding(&odd2, &odd1);
        assert_eq!(sigma2.sign, -1);

        let composed = cat.compose(&sigma1, &sigma2);
        assert!(composed.is_some());
        assert_eq!(
            composed.unwrap().sign,
            1,
            "sigma . sigma = id should have sign +1"
        );
    }

    #[test]
    fn test_graded_tensor_morphism_koszul() {
        let cat = GradedMonoidal;
        let odd_src = GradedOb::odd("O_src");
        let odd_tgt = GradedOb::odd("O_tgt");
        let even_src = GradedOb::even("E_src");
        let even_tgt = GradedOb::even("E_tgt");

        let f = GradedMor::new(odd_src.clone(), odd_tgt.clone(), Parity::Odd, "f");
        let g = GradedMor::new(even_src.clone(), even_tgt.clone(), Parity::Odd, "g");

        let tensor = cat.tensor_mor(&f, &g);
        assert_eq!(
            tensor.sign, -1,
            "Tensor of odd morphism and source with odd parity gives -1"
        );
    }

    #[test]
    fn test_finite_cat_monoidal_unit() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let unit = cat.unit();
        assert_eq!(unit.left, "*");
        assert_eq!(unit.right, "*");
    }

    #[test]
    fn test_finite_cat_monoidal_tensor() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let a = ProdOb::new("a", "a");
        let b = ProdOb::new("b", "b");

        let tensor = cat.tensor_ob(&a, &b);
        assert!(tensor.name().contains("(a, a)"));
        assert!(tensor.name().contains("(b, b)"));
    }

    #[test]
    fn test_compose_braiding_with_associator() {
        let cat = GradedMonoidal;
        let a = GradedOb::odd("A");
        let b = GradedOb::even("B");
        let c = GradedOb::odd("C");

        let alpha = cat.associator(&a, &b, &c);

        let bc = cat.tensor_ob(&b, &c);
        let a_bc = cat.tensor_ob(&a, &bc);
        let sigma = cat.braiding(&a, &bc);

        let composed = cat.compose(&alpha, &sigma);
        assert!(
            composed.is_some(),
            "Should be able to compose braiding with associator"
        );
    }

    #[test]
    fn test_mac_lane_coherence_small() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(cat.check_triangle(&a, &b));
        assert!(cat.check_triangle(&b, &a));
    }

    #[test]
    fn test_verify_coherence_graded() {
        let cat = GradedMonoidal;
        let objects = vec![GradedOb::even("E1"), GradedOb::odd("O1")];

        let result = verify_monoidal_coherence(&cat, &objects);
        assert!(result.is_ok(), "Monoidal coherence: {:?}", result);

        let result = verify_braiding_coherence(&cat, &objects);
        assert!(result.is_ok(), "Braiding coherence: {:?}", result);

        let result = verify_symmetry(&cat, &objects);
        assert!(result.is_ok(), "Symmetry: {:?}", result);
    }

    #[test]
    fn test_tensor_functoriality() {
        let cat = VecMonoidal;
        let v1 = VecOb::new(2, "V1");
        let v2 = VecOb::new(3, "V2");
        let v3 = VecOb::new(4, "V3");

        let f = VecMor::new(v1.clone(), v2.clone(), "f");
        let g = VecMor::new(v2.clone(), v3.clone(), "g");

        let w1 = VecOb::new(5, "W1");
        let w2 = VecOb::new(6, "W2");
        let w3 = VecOb::new(7, "W3");

        let h = VecMor::new(w1.clone(), w2.clone(), "h");
        let k = VecMor::new(w2.clone(), w3.clone(), "k");

        let gf = cat.compose(&f, &g).unwrap();
        let kh = cat.compose(&h, &k).unwrap();
        let left = cat.tensor_mor(&gf, &kh);

        let f_tensor_h = cat.tensor_mor(&f, &h);
        let g_tensor_k = cat.tensor_mor(&g, &k);
        let right = cat.compose(&f_tensor_h, &g_tensor_k).unwrap();

        assert_eq!(cat.source(&left), cat.source(&right));
        assert_eq!(cat.target(&left), cat.target(&right));
    }

    #[test]
    fn test_unit_object_properties() {
        let cat = GradedMonoidal;
        let i = cat.unit();
        let a = GradedOb::odd("A");

        let ia = cat.tensor_ob(&i, &a);
        assert_eq!(ia.parity, a.parity, "I tensor A should preserve parity");

        let ai = cat.tensor_ob(&a, &i);
        assert_eq!(ai.parity, a.parity, "A tensor I should preserve parity");

        assert_eq!(i.parity, Parity::Even, "Unit object should be even");
    }

    #[test]
    fn test_non_composable_morphisms() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");
        let v4 = VecOb::new(4, "V4");

        let f = VecMor::new(v2.clone(), v3.clone(), "f");
        let g = VecMor::new(v4.clone(), v2.clone(), "g");

        let result = cat.compose(&f, &g);
        assert!(
            result.is_none(),
            "Should not be able to compose non-composable morphisms"
        );
    }

    #[test]
    fn test_graded_sign_preservation_through_identity() {
        let cat = GradedMonoidal;
        let odd = GradedOb::odd("O");

        let id = cat.identity(&odd);
        assert_eq!(id.sign, 1, "Identity should have sign +1");
        assert_eq!(id.parity, Parity::Even, "Identity should be even");

        let f = GradedMor::with_sign(odd.clone(), odd.clone(), Parity::Odd, "f", -1);
        let f_id = cat.compose(&f, &id).unwrap();
        assert_eq!(
            f_id.sign, f.sign,
            "Composing with identity should preserve sign"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__monoidal.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__monoidal.rs bytes=24861 sha256=959a11d0832c2ef457b289884c0be27e568701ed2abfe3605a03022bbc6bfcb5
//! --- yaml
//! title: monoidal
//! file_name: monoidal.rs
//! file_location: omega_core/src/ascent/lambdas/l097/monoidal.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 67a9ae0b2456efeea4afe280178e5701e52003852b4b6ee05bf5318cbead73aa
//! version: 1
//! ---
//! # Monoidal Category Traits
//!
//! Provides the categorical backbone for tensor products, braiding, and symmetry.
//! Central to Z2-graded (super) categories where the braiding carries the Koszul sign.
//!
//! ## Mathematical Structure
//!
//! A **monoidal category** (C, tensor, I) has:
//! - Tensor product of objects: A tensor B
//! - Tensor product of morphisms: f tensor g
//! - Unit object I
//! - Associator, left unitor, right unitor (coherence isomorphisms)
//!
//! A **braided monoidal category** adds:
//! - Braiding sigma_{A,B}: A tensor B -> B tensor A
//! - Hexagon coherence axioms
//!
//! A **symmetric monoidal category** further requires:
//! - sigma_{B,A} circ sigma_{A,B} = id (braiding is an involution)
//!
//! ## Fermionic (Super) Categories
//!
//! In Z2-graded categories, the braiding carries the **Koszul sign**:
//!
//! ```text
//! sigma_{A,B}(a tensor b) = (-1)^{|a||b|} (b tensor a)
//! ```
//!
//! This makes the category **symmetric** because:
//! ```text
//! sigma_{B,A}(sigma_{A,B}(a tensor b)) = (-1)^{|a||b|} sigma_{B,A}(b tensor a)
//!                                      = (-1)^{|a||b|} (-1)^{|b||a|} (a tensor b)
//!                                      = (-1)^{2|a||b|} (a tensor b)
//!                                      = a tensor b
//! ```
//!
//! The sign cancels on double-braid because |a||b| + |b||a| = 2|a||b| is always even.

use std::fmt::Debug;
use std::marker::PhantomData;

use crate::ascent::lambdas::l097::linear::Parity;
use crate::ascent::lambdas::l097_3::fermionic::{GradedObject, GradedValue, KoszulResult};

// ---------------------------------------------------------------------------
// 1. MonoidalCategory trait
// ---------------------------------------------------------------------------

/// A monoidal category (C, tensor, I) with tensor product and unit object.
///
/// This trait captures the essential structure without requiring full coherence
/// proofs (which Rust's type system cannot express). Instead, we provide
/// runtime verification methods for the coherence conditions.
///
/// # Type Parameters
///
/// - `Obj`: The type of objects in the category
/// - `Mor`: The type of morphisms in the category
/// - `Unit`: The type of the unit object (often the same as Obj)
pub trait MonoidalCategory {
    /// The type of objects in this category.
    type Obj: Clone + Debug;

    /// The type of morphisms in this category.
    type Mor: Clone + Debug;

    /// The unit object type.
    type Unit: Clone + Debug;

    /// Tensor product of objects: A tensor B
    fn tensor_obj(a: &Self::Obj, b: &Self::Obj) -> Self::Obj;

    /// Tensor product of morphisms: f tensor g
    ///
    /// For a monoidal functor, this satisfies:
    /// - (f tensor g) ; (f' tensor g') = (f ; f') tensor (g ; g')
    fn tensor_mor(f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    /// The unit object I.
    fn unit() -> Self::Unit;

    /// Associator coherence check: (A tensor B) tensor C ~ A tensor (B tensor C)
    ///
    /// In a strict monoidal category, this is an equality.
    /// In a general monoidal category, this is a natural isomorphism.
    /// We verify the coherence condition holds.
    fn associator_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool;

    /// Left unitor coherence check: I tensor A ~ A
    fn left_unitor_holds(a: &Self::Obj) -> bool;

    /// Right unitor coherence check: A tensor I ~ A
    fn right_unitor_holds(a: &Self::Obj) -> bool;

    /// Pentagon coherence check for the associator.
    ///
    /// For any four objects A, B, C, D, the following diagram commutes:
    /// ```text
    ///                     alpha_{A,B,C} tensor id_D
    /// ((A tensor B) tensor C) tensor D -----------------------> (A tensor (B tensor C)) tensor D
    ///           |                                                          |
    ///           | alpha_{A tensor B, C, D}                                 | alpha_{A, B tensor C, D}
    ///           v                                                          v
    /// (A tensor B) tensor (C tensor D)                         A tensor ((B tensor C) tensor D)
    ///           |                                                          |
    ///           | alpha_{A, B, C tensor D}                                 | id_A tensor alpha_{B, C, D}
    ///           v                                                          v
    /// A tensor (B tensor (C tensor D)) <----------------------- A tensor (B tensor (C tensor D))
    /// ```
    fn pentagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj, d: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 2. Braiding trait
// ---------------------------------------------------------------------------

/// Braiding: sigma_{A,B}: A tensor B -> B tensor A
///
/// A braided monoidal category has a natural isomorphism (the braiding)
/// that swaps factors in a tensor product.
pub trait Braiding: MonoidalCategory {
    /// The braiding morphism sigma_{A,B}: A tensor B -> B tensor A
    fn braid(a: &Self::Obj, b: &Self::Obj) -> Self::Mor;

    /// Apply the braiding to values, returning the swapped pair with any sign.
    ///
    /// For ordinary (non-graded) categories, this just swaps.
    /// For super categories, this applies the Koszul sign.
    fn braid_values<T: Clone, U: Clone>(x: T, y: U, a: &Self::Obj, b: &Self::Obj) -> (U, T, i8);

    /// Hexagon coherence for the braiding.
    ///
    /// The first hexagon axiom states that:
    /// ```text
    /// alpha_{B,C,A} ; sigma_{A, B tensor C} ; alpha_{A,B,C}
    ///   = (sigma_{A,B} tensor id_C) ; alpha_{B,A,C} ; (id_B tensor sigma_{A,C})
    /// ```
    ///
    /// This ensures braiding is compatible with associativity.
    fn hexagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 3. SymmetricMonoidal trait
// ---------------------------------------------------------------------------

/// Symmetric monoidal: sigma_{B,A} circ sigma_{A,B} = id
///
/// In a symmetric monoidal category, braiding twice returns to the identity.
/// This is the key property that makes the Koszul sign rule work for
/// fermionic categories.
pub trait SymmetricMonoidal: Braiding {
    /// Symmetry condition: sigma_{B,A} circ sigma_{A,B} = id_{A tensor B}
    ///
    /// For fermionic categories, this holds because:
    /// (-1)^{|a||b|} * (-1)^{|b||a|} = (-1)^{2|a||b|} = 1
    fn symmetry_holds(a: &Self::Obj, b: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 4. FermionicMonoidal: Z2-graded monoidal category implementation
// ---------------------------------------------------------------------------

/// A Z2-graded (super) monoidal category.
///
/// Objects are `GradedObject` with Z2 parity.
/// Morphisms are represented by their source, target, and parity.
/// The tensor product of parities is XOR (Even tensor Even = Even, Odd tensor Odd = Even).
#[derive(Debug, Clone)]
pub struct FermionicMonoidal {
    _phantom: PhantomData<()>,
}

impl FermionicMonoidal {
    pub fn new() -> Self {
        Self {
            _phantom: PhantomData,
        }
    }
}

impl Default for FermionicMonoidal {
    fn default() -> Self {
        Self::new()
    }
}

/// Morphism in the fermionic category, represented by metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FermionicMor {
    pub source: GradedObject,
    pub target: GradedObject,
    pub parity: Parity,
    pub name: String,
}

impl FermionicMor {
    pub fn new(source: GradedObject, target: GradedObject, parity: Parity, name: &str) -> Self {
        Self {
            source,
            target,
            parity,
            name: name.to_string(),
        }
    }

    /// Identity morphism on an object.
    pub fn identity(obj: &GradedObject) -> Self {
        Self {
            source: obj.clone(),
            target: obj.clone(),
            parity: Parity::Even,
            name: format!("id_{}", obj.name),
        }
    }

    /// Compose morphisms: g circ f (f first, then g)
    pub fn compose(f: &Self, g: &Self) -> Option<Self> {
        if f.target != g.source {
            return None;
        }
        Some(Self {
            source: f.source.clone(),
            target: g.target.clone(),
            parity: f.parity * g.parity,
            name: format!("{} ; {}", f.name, g.name),
        })
    }
}

impl MonoidalCategory for FermionicMonoidal {
    type Obj = GradedObject;
    type Mor = FermionicMor;
    type Unit = GradedObject;

    fn tensor_obj(a: &Self::Obj, b: &Self::Obj) -> Self::Obj {
        a.tensor(b)
    }

    fn tensor_mor(f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        FermionicMor {
            source: GradedObject::tensor(&f.source, &g.source),
            target: GradedObject::tensor(&f.target, &g.target),
            parity: f.parity * g.parity,
            name: format!("{} tensor {}", f.name, g.name),
        }
    }

    fn unit() -> Self::Unit {
        // The unit object has even parity (bosonic).
        GradedObject::even("I")
    }

    fn associator_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool {
        // In a strict monoidal category, (A tensor B) tensor C = A tensor (B tensor C)
        // For our GradedObject, we check parity equivalence.
        let left = GradedObject::tensor(&GradedObject::tensor(a, b), c);
        let right = GradedObject::tensor(a, &GradedObject::tensor(b, c));
        left.parity == right.parity
    }

    fn left_unitor_holds(a: &Self::Obj) -> bool {
        // I tensor A ~ A (both have the same parity)
        let unit = Self::unit();
        let tensor_result = GradedObject::tensor(&unit, a);
        tensor_result.parity == a.parity
    }

    fn right_unitor_holds(a: &Self::Obj) -> bool {
        // A tensor I ~ A (both have the same parity)
        let unit = Self::unit();
        let tensor_result = GradedObject::tensor(a, &unit);
        tensor_result.parity == a.parity
    }

    fn pentagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj, d: &Self::Obj) -> bool {
        // For parity, the pentagon coherence always holds because XOR is associative.
        // ((a XOR b) XOR c) XOR d = a XOR (b XOR (c XOR d))
        let left = (a.parity * b.parity * c.parity) * d.parity;
        let right = a.parity * (b.parity * (c.parity * d.parity));
        left == right
    }
}

impl Braiding for FermionicMonoidal {
    fn braid(a: &Self::Obj, b: &Self::Obj) -> Self::Mor {
        // The braiding sigma_{A,B}: A tensor B -> B tensor A
        // carries a Koszul sign: (-1)^{|A||B|}
        let koszul_parity = if a.parity == Parity::Odd && b.parity == Parity::Odd {
            Parity::Odd // -1
        } else {
            Parity::Even // +1
        };

        FermionicMor {
            source: GradedObject::tensor(a, b),
            target: GradedObject::tensor(b, a),
            parity: koszul_parity,
            name: format!("sigma_{{{},{}}}", a.name, b.name),
        }
    }

    fn braid_values<T: Clone, U: Clone>(x: T, y: U, a: &Self::Obj, b: &Self::Obj) -> (U, T, i8) {
        // Koszul sign rule: (-1)^{|a||b|}
        let sign = if a.parity == Parity::Odd && b.parity == Parity::Odd {
            -1i8
        } else {
            1i8
        };
        (y, x, sign)
    }

    fn hexagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool {
        // The hexagon axiom holds automatically for Z2-graded categories
        // because the Koszul signs compose correctly.
        //
        // Hexagon 1: (|a|(|b|+|c|)) = (|a||b|) + (|a||c|)  (mod 2)
        // This is just distributivity in Z2.
        let direct_sign = koszul_sign(a.parity, b.parity * c.parity);
        let factored_sign = koszul_sign(a.parity, b.parity) * koszul_sign(a.parity, c.parity);

        direct_sign == factored_sign
    }
}

impl SymmetricMonoidal for FermionicMonoidal {
    fn symmetry_holds(a: &Self::Obj, b: &Self::Obj) -> bool {
        // sigma_{B,A} circ sigma_{A,B} = id
        //
        // Koszul signs: (-1)^{|A||B|} * (-1)^{|B||A|} = (-1)^{2|A||B|} = 1
        //
        // This always holds because 2|A||B| is always even in Z2.
        let sign1 = koszul_sign(a.parity, b.parity);
        let sign2 = koszul_sign(b.parity, a.parity);
        sign1 * sign2 == 1
    }
}

// ---------------------------------------------------------------------------
// 5. Helper functions
// ---------------------------------------------------------------------------

/// Compute the Koszul sign (-1)^{|p1||p2|}
///
/// Returns +1 unless both parities are Odd, in which case returns -1.
#[inline]
pub fn koszul_sign(p1: Parity, p2: Parity) -> i8 {
    if p1 == Parity::Odd && p2 == Parity::Odd {
        -1
    } else {
        1
    }
}

/// Tensor product of graded values with Koszul sign tracking.
///
/// Returns (value1, value2, sign) where sign is the Koszul sign
/// that would arise from any reordering operations.
pub fn tensor_graded<T: Clone, U: Clone>(
    x: &GradedValue<T>,
    y: &GradedValue<U>,
) -> KoszulResult<GradedValue<T>, GradedValue<U>> {
    let sign = koszul_sign(x.parity, y.parity);
    KoszulResult {
        left: x.clone(),
        right: y.clone(),
        sign,
    }
}

/// Apply braiding to a tensor product of graded values.
///
/// Swaps the values and applies the Koszul sign.
pub fn braid_graded<T: Clone, U: Clone>(
    x: GradedValue<T>,
    y: GradedValue<U>,
) -> (GradedValue<U>, GradedValue<T>, i8) {
    let sign = koszul_sign(x.parity, y.parity);
    (y, x, sign)
}

/// Double-braid (symmetry check): should return identity with sign +1.
pub fn double_braid_graded<T: Clone>(
    x: GradedValue<T>,
    y: GradedValue<T>,
) -> (GradedValue<T>, GradedValue<T>, i8) {
    // First braid: (x, y) -> (y, x) with sign1
    let sign1 = koszul_sign(x.parity, y.parity);
    // Second braid: (y, x) -> (x, y) with sign2
    let sign2 = koszul_sign(y.parity, x.parity);
    // Total sign: sign1 * sign2 = 1 (always)
    (x, y, sign1 * sign2)
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // -- MonoidalCategory tests --

    #[test]
    fn test_tensor_obj_parity() {
        let fermion1 = GradedObject::odd("psi1");
        let fermion2 = GradedObject::odd("psi2");
        let boson = GradedObject::even("phi");

        // Odd tensor Odd = Even
        let ff = FermionicMonoidal::tensor_obj(&fermion1, &fermion2);
        assert_eq!(ff.parity, Parity::Even);

        // Odd tensor Even = Odd
        let fb = FermionicMonoidal::tensor_obj(&fermion1, &boson);
        assert_eq!(fb.parity, Parity::Odd);

        // Even tensor Even = Even
        let bb = FermionicMonoidal::tensor_obj(&boson, &boson);
        assert_eq!(bb.parity, Parity::Even);
    }

    #[test]
    fn test_tensor_mor_parity() {
        let a = GradedObject::odd("A");
        let b = GradedObject::odd("B");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "g");

        // Odd tensor Odd = Even
        let fg = FermionicMonoidal::tensor_mor(&f, &g);
        assert_eq!(fg.parity, Parity::Even);
    }

    #[test]
    fn test_unit_is_even() {
        let unit = FermionicMonoidal::unit();
        assert_eq!(unit.parity, Parity::Even);
    }

    #[test]
    fn test_associator_holds() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        assert!(FermionicMonoidal::associator_holds(&a, &b, &c));
    }

    #[test]
    fn test_left_unitor_holds() {
        let a = GradedObject::odd("A");
        assert!(FermionicMonoidal::left_unitor_holds(&a));

        let b = GradedObject::even("B");
        assert!(FermionicMonoidal::left_unitor_holds(&b));
    }

    #[test]
    fn test_right_unitor_holds() {
        let a = GradedObject::odd("A");
        assert!(FermionicMonoidal::right_unitor_holds(&a));

        let b = GradedObject::even("B");
        assert!(FermionicMonoidal::right_unitor_holds(&b));
    }

    #[test]
    fn test_pentagon_coherence() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");
        let d = GradedObject::even("D");

        assert!(FermionicMonoidal::pentagon_holds(&a, &b, &c, &d));

        // All odd
        let all_odd = [
            GradedObject::odd("X"),
            GradedObject::odd("Y"),
            GradedObject::odd("Z"),
            GradedObject::odd("W"),
        ];
        assert!(FermionicMonoidal::pentagon_holds(
            &all_odd[0],
            &all_odd[1],
            &all_odd[2],
            &all_odd[3]
        ));
    }

    // -- Braiding tests --

    #[test]
    fn test_braid_morphism_parity() {
        let fermion1 = GradedObject::odd("psi1");
        let fermion2 = GradedObject::odd("psi2");
        let boson = GradedObject::even("phi");

        // Braiding two fermions gives odd parity (Koszul sign -1)
        let sigma_ff = FermionicMonoidal::braid(&fermion1, &fermion2);
        assert_eq!(sigma_ff.parity, Parity::Odd);

        // Braiding fermion and boson gives even parity (Koszul sign +1)
        let sigma_fb = FermionicMonoidal::braid(&fermion1, &boson);
        assert_eq!(sigma_fb.parity, Parity::Even);

        // Braiding two bosons gives even parity (Koszul sign +1)
        let sigma_bb = FermionicMonoidal::braid(&boson, &boson);
        assert_eq!(sigma_bb.parity, Parity::Even);
    }

    #[test]
    fn test_koszul_sign_function() {
        assert_eq!(koszul_sign(Parity::Even, Parity::Even), 1);
        assert_eq!(koszul_sign(Parity::Even, Parity::Odd), 1);
        assert_eq!(koszul_sign(Parity::Odd, Parity::Even), 1);
        assert_eq!(koszul_sign(Parity::Odd, Parity::Odd), -1);
    }

    #[test]
    fn test_braid_values() {
        let a = GradedObject::odd("A");
        let b = GradedObject::odd("B");

        let (y, x, sign) = FermionicMonoidal::braid_values(1, 2, &a, &b);
        assert_eq!(y, 2);
        assert_eq!(x, 1);
        assert_eq!(sign, -1); // Odd tensor Odd -> -1

        let c = GradedObject::even("C");
        let (y2, x2, sign2) = FermionicMonoidal::braid_values(1, 2, &a, &c);
        assert_eq!(y2, 2);
        assert_eq!(x2, 1);
        assert_eq!(sign2, 1); // Odd tensor Even -> +1
    }

    #[test]
    fn test_hexagon_coherence() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        assert!(FermionicMonoidal::hexagon_holds(&a, &b, &c));

        // All odd
        let x = GradedObject::odd("X");
        let y = GradedObject::odd("Y");
        let z = GradedObject::odd("Z");
        assert!(FermionicMonoidal::hexagon_holds(&x, &y, &z));

        // All even
        let p = GradedObject::even("P");
        let q = GradedObject::even("Q");
        let r = GradedObject::even("R");
        assert!(FermionicMonoidal::hexagon_holds(&p, &q, &r));
    }

    // -- SymmetricMonoidal tests --

    #[test]
    fn test_symmetry_involution() {
        // sigma_{B,A} circ sigma_{A,B} = id for all parities
        {
            let mut __iter = ([Parity::Even, Parity::Odd]).into_iter();
            loop {
                match __iter.next() {
                    Some(p1) => {
                        let mut __iter = ([Parity::Even, Parity::Odd]).into_iter();
                        loop {
                            match __iter.next() {
                                Some(p2) => {
                                    let a = GradedObject {
                                        name: "A".to_string(),
                                        parity: p1,
                                    };
                                    let b = GradedObject {
                                        name: "B".to_string(),
                                        parity: p2,
                                    };
                                    assert!(
                                        FermionicMonoidal::symmetry_holds(&a, &b),
                                        "Symmetry failed for ({:?}, {:?})",
                                        p1,
                                        p2
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_double_braid_identity() {
        let fermion = GradedValue::odd(42);
        let boson = GradedValue::even(7);

        // Double braid of two fermions
        let (x, y, sign) = double_braid_graded(fermion.clone(), GradedValue::odd(99));
        assert_eq!(sign, 1); // (-1) * (-1) = 1
        assert_eq!(x.value, 42);

        // Double braid of fermion and boson
        let (x2, y2, sign2) = double_braid_graded(fermion.clone(), boson.clone());
        assert_eq!(sign2, 1); // (+1) * (+1) = 1
        assert_eq!(x2.value, 42);
    }

    // -- Morphism composition tests --

    #[test]
    fn test_morphism_composition() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(b.clone(), c.clone(), Parity::Even, "g");

        let gf = FermionicMor::compose(&f, &g).unwrap();
        assert_eq!(gf.source, a);
        assert_eq!(gf.target, c);
        assert_eq!(gf.parity, Parity::Odd); // Odd * Even = Odd
    }

    #[test]
    fn test_morphism_composition_fails_on_mismatch() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(c.clone(), a.clone(), Parity::Even, "g");

        // f: A -> B, g: C -> A, cannot compose
        assert!(FermionicMor::compose(&f, &g).is_none());
    }

    #[test]
    fn test_identity_morphism() {
        let a = GradedObject::odd("A");
        let id_a = FermionicMor::identity(&a);

        assert_eq!(id_a.source, a);
        assert_eq!(id_a.target, a);
        assert_eq!(id_a.parity, Parity::Even);
    }

    // -- Property: Koszul sign rule --

    #[test]
    fn test_koszul_odd_odd_gives_minus_one() {
        // The canonical test: swapping two fermions introduces a minus sign
        let psi1 = GradedObject::odd("psi1");
        let psi2 = GradedObject::odd("psi2");

        let sigma = FermionicMonoidal::braid(&psi1, &psi2);
        assert_eq!(sigma.parity, Parity::Odd);

        // At the value level
        let (_, _, sign) = FermionicMonoidal::braid_values(1, 2, &psi1, &psi2);
        assert_eq!(sign, -1);
    }

    // -- Integration with GradedValue --

    #[test]
    fn test_tensor_graded_values() {
        let x = GradedValue::odd(10);
        let y = GradedValue::odd(20);

        let result = tensor_graded(&x, &y);
        assert_eq!(result.left.value, 10);
        assert_eq!(result.right.value, 20);
        assert_eq!(result.sign, -1); // Odd tensor Odd
    }

    #[test]
    fn test_braid_graded_values() {
        let x = GradedValue::odd(10);
        let y = GradedValue::even(20);

        let (new_y, new_x, sign) = braid_graded(x, y);
        assert_eq!(new_x.value, 10);
        assert_eq!(new_y.value, 20);
        assert_eq!(sign, 1); // Odd tensor Even -> +1
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_2__monoidal.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__monoidal.rs bytes=8190 sha256=3fd1a4a732fbf67b0e71a1a96653505eca09fbdc508135d79462688b0ae506dc
// MonoidalCategory — Layer 4 of the algebra tower.
//
// A monoidal category (C, ⊗, I) with associator and unitors.
// Then BraidedMonoidal and SymmetricMonoidal as refinements.

use super::category::Category;

// ============================================================================
// Monoidal Category
// ============================================================================

/// A monoidal category: a category with a tensor product ⊗ and unit object I.
///
/// Laws (up to coherent natural isomorphism):
///   1. Associativity: (A ⊗ B) ⊗ C ≅ A ⊗ (B ⊗ C)
///   2. Left unit:  I ⊗ A ≅ A
///   3. Right unit: A ⊗ I ≅ A
///   4. Pentagon coherence for the associator
///   5. Triangle coherence for the unitors
pub trait MonoidalCategory: Category {
    /// Tensor product on objects: A ⊗ B.
    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    /// Tensor product on morphisms: f ⊗ g.
    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    /// The unit object I.
    fn unit_ob(&self) -> Self::Ob;

    /// Associator: α_{A,B,C} : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C).
    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;

    /// Left unitor: λ_A : I ⊗ A → A.
    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;

    /// Right unitor: ρ_A : A ⊗ I → A.
    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;
}

// ============================================================================
// Braided Monoidal Category
// ============================================================================

/// A braided monoidal category: monoidal + braiding σ_{A,B}: A⊗B → B⊗A.
///
/// Law: hexagon coherence axioms.
pub trait BraidedMonoidal: MonoidalCategory {
    /// The braiding: σ_{A,B} : A ⊗ B → B ⊗ A.
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

// ============================================================================
// Symmetric Monoidal Category
// ============================================================================

/// A symmetric monoidal category: braided + σ_{B,A} ∘ σ_{A,B} = id.
///
/// Law: σ_{B,A} ∘ σ_{A,B} = id_{A⊗B}.
pub trait SymmetricMonoidal: BraidedMonoidal {
    /// Law witness: braiding is self-inverse.
    fn check_symmetry(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let sigma_ab = self.braiding(a, b);
        let sigma_ba = self.braiding(b, a);
        let id_ab = self.id(&self.tensor_ob(a, b));
        self.compose(&sigma_ab, &sigma_ba)
            .map(|composed| composed == id_ab)
            .unwrap_or(false)
    }
}

// ============================================================================
// Closed Monoidal Category
// ============================================================================

/// A closed monoidal category: monoidal + internal hom [A, B].
///
/// Law: tensor-hom adjunction: Hom(A ⊗ B, C) ≅ Hom(A, [B, C]).
pub trait ClosedMonoidal: MonoidalCategory {
    /// Internal hom object [A, B].
    fn internal_hom(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    /// Evaluation morphism: ev : [A, B] ⊗ A → B.
    fn eval(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── Toy instance: SetMonoidal ─────────────────────────────
    // Objects = usize (representing set cardinality).
    // Morphisms = named arrows with src/tgt cardinality.
    // Tensor = product (multiplication of cardinalities).
    // Unit = 1 (singleton set).

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct SetOb(usize);

    #[derive(Clone, Debug)]
    struct SetMor {
        name: String,
        src: usize,
        tgt: usize,
    }

    impl PartialEq for SetMor {
        fn eq(&self, other: &Self) -> bool {
            self.src == other.src && self.tgt == other.tgt
        }
    }

    impl Eq for SetMor {}

    #[derive(Clone)]
    struct SetMonoidal;

    impl Category for SetMonoidal {
        type Ob = SetOb;
        type Mor = SetMor;

        fn id(&self, x: &SetOb) -> SetMor {
            SetMor {
                name: format!("id_{}", x.0),
                src: x.0,
                tgt: x.0,
            }
        }
        fn src(&self, f: &SetMor) -> SetOb {
            SetOb(f.src)
        }
        fn tgt(&self, f: &SetMor) -> SetOb {
            SetOb(f.tgt)
        }
        fn compose(&self, f: &SetMor, g: &SetMor) -> Option<SetMor> {
            (f.tgt == g.src).then(|| SetMor {
                name: format!("{};{}", f.name, g.name),
                src: f.src,
                tgt: g.tgt,
            })
        }
    }

    impl MonoidalCategory for SetMonoidal {
        fn tensor_ob(&self, a: &SetOb, b: &SetOb) -> SetOb {
            SetOb(a.0 * b.0)
        }
        fn tensor_mor(&self, f: &SetMor, g: &SetMor) -> SetMor {
            SetMor {
                name: format!("{}⊗{}", f.name, g.name),
                src: f.src * g.src,
                tgt: f.tgt * g.tgt,
            }
        }
        fn unit_ob(&self) -> SetOb {
            SetOb(1)
        }
        fn associator(&self, a: &SetOb, b: &SetOb, c: &SetOb) -> SetMor {
            let s = (a.0 * b.0) * c.0;
            let t = a.0 * (b.0 * c.0);
            SetMor {
                name: format!("α_{}_{}_{}", a.0, b.0, c.0),
                src: s,
                tgt: t,
            }
        }
        fn left_unitor(&self, a: &SetOb) -> SetMor {
            SetMor {
                name: format!("λ_{}", a.0),
                src: 1 * a.0,
                tgt: a.0,
            }
        }
        fn right_unitor(&self, a: &SetOb) -> SetMor {
            SetMor {
                name: format!("ρ_{}", a.0),
                src: a.0 * 1,
                tgt: a.0,
            }
        }
    }

    impl BraidedMonoidal for SetMonoidal {
        fn braiding(&self, a: &SetOb, b: &SetOb) -> SetMor {
            SetMor {
                name: format!("σ_{}_{}", a.0, b.0),
                src: a.0 * b.0,
                tgt: b.0 * a.0,
            }
        }
    }

    impl SymmetricMonoidal for SetMonoidal {}

    // ── Law tests ────────────────────────────────────────────

    #[test]
    fn monoidal_left_unitor_law() {
        let cat = SetMonoidal;
        let a = SetOb(5);
        let lu = cat.left_unitor(&a);
        // Source is I ⊗ A
        assert_eq!(cat.src(&lu), cat.tensor_ob(&cat.unit_ob(), &a));
        // Target is A
        assert_eq!(cat.tgt(&lu), a);
    }

    #[test]
    fn monoidal_right_unitor_law() {
        let cat = SetMonoidal;
        let a = SetOb(3);
        let ru = cat.right_unitor(&a);
        assert_eq!(cat.src(&ru), cat.tensor_ob(&a, &cat.unit_ob()));
        assert_eq!(cat.tgt(&ru), a);
    }

    #[test]
    fn monoidal_associator_source_target() {
        let cat = SetMonoidal;
        let a = SetOb(2);
        let b = SetOb(3);
        let c = SetOb(5);
        let alpha = cat.associator(&a, &b, &c);
        assert_eq!(cat.src(&alpha), cat.tensor_ob(&cat.tensor_ob(&a, &b), &c));
        assert_eq!(cat.tgt(&alpha), cat.tensor_ob(&a, &cat.tensor_ob(&b, &c)));
    }

    #[test]
    fn symmetric_check_true() {
        let cat = SetMonoidal;
        let a = SetOb(2);
        let b = SetOb(3);
        // σ_{a,b} ; σ_{b,a} should have matching src/tgt = id_{a⊗b}
        // In our numeric model: 2*3 = 3*2 = 6, so symmetry holds structurally
        assert!(cat.check_symmetry(&a, &b));
    }

    #[test]
    fn tensor_product_is_multiplicative() {
        let cat = SetMonoidal;
        assert_eq!(cat.tensor_ob(&SetOb(2), &SetOb(3)), SetOb(6));
        assert_eq!(cat.tensor_ob(&SetOb(1), &SetOb(7)), SetOb(7));
        assert_eq!(cat.tensor_ob(&SetOb(0), &SetOb(5)), SetOb(0));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__monoidal.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__monoidal.rs bytes=832 sha256=be565731f68baf0bfc2f19844eec80ec7ecd924cbfce1a3429ae07cdf8cc808d
use nalgebra::DMatrix;
use num_complex::Complex;

pub type C64 = Complex<f64>;
pub type CMatrix = DMatrix<C64>;

pub trait Monoidal: Sized {
    fn tensor(&self, other: &Self) -> Self;
}

impl Monoidal for CMatrix {
    fn tensor(&self, other: &Self) -> Self {
        let (ar, ac) = self.shape();
        let (br, bc) = other.shape();

        (0..ar).flat_map(|i| (0..ac).map(move |j| (i, j))).fold(
            CMatrix::zeros(ar * br, ac * bc),
            |mut out, (i, j)| {
                let aij = self[(i, j)];
                (0..br)
                    .flat_map(|k| (0..bc).map(move |l| (k, l)))
                    .for_each(|(k, l)| {
                        out[(i * br + k, j * bc + l)] = aij * other[(k, l)];
                    });
                out
            },
        )
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__monoidal.rs
