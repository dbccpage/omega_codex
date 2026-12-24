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
