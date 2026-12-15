// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__module.rs bytes=7251 sha256=7b02e059ceca5e8d131ac3c9e718eee83ea1a5d88875010af1cc9139c4a4b9b4
// Module and Graded algebra — Layer 2 of the algebra tower.
//
// A Module<R> is a generalization of vector spaces over a ring R.
// Graded adds degree stratification.

use crate::obstruction_engine::algebra::scalars::ring::Ring;

// ============================================================================
// Module over a Ring
// ============================================================================

pub trait Module<R: Ring>: Clone + PartialEq {
    fn zero_module() -> Self;
    fn add_mod(&self, rhs: &Self) -> Self;
    fn neg_mod(&self) -> Self;
    fn scale(&self, r: &R) -> Self;

    fn sub_mod(&self, rhs: &Self) -> Self {
        self.add_mod(&rhs.neg_mod())
    }

    fn is_zero_mod(&self) -> bool {
        *self == Self::zero_module()
    }
}

// ============================================================================
// Graded structure
// ============================================================================

pub trait Graded {
    type Degree: Copy + Ord + std::fmt::Debug;
    fn degree(&self) -> Self::Degree;
}

/// Blanket: anything that is both Module and Graded is a GradedModule.
pub trait GradedModule<R: Ring>: Module<R> + Graded {}
impl<R: Ring, T: Module<R> + Graded> GradedModule<R> for T {}

// ============================================================================
// Concrete: Vec<R> as a free module
// ============================================================================

impl<R: Ring> Module<R> for Vec<R> {
    fn zero_module() -> Self {
        Vec::new()
    }

    fn add_mod(&self, rhs: &Self) -> Self {
        let len = self.len().max(rhs.len());
        (0..len)
            .map(|i| {
                let a = self.get(i).cloned().unwrap_or_else(R::zero);
                let b = rhs.get(i).cloned().unwrap_or_else(R::zero);
                a.add(&b)
            })
            .collect()
    }

    fn neg_mod(&self) -> Self {
        self.iter().map(|x| x.neg()).collect()
    }

    fn scale(&self, r: &R) -> Self {
        self.iter().map(|x| x.mul(r)).collect()
    }

    fn is_zero_mod(&self) -> bool {
        self.iter().all(|x| x.is_zero())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_module_add() {
        let a: Vec<i64> = vec![1, 2, 3];
        let b: Vec<i64> = vec![4, 5, 6];
        assert_eq!(a.add_mod(&b), vec![5, 7, 9]);
    }

    #[test]
    fn vec_module_scale() {
        let a: Vec<i64> = vec![1, 2, 3];
        assert_eq!(a.scale(&2), vec![2, 4, 6]);
    }

    #[test]
    fn vec_module_neg() {
        let a: Vec<i64> = vec![1, -2, 3];
        assert_eq!(a.neg_mod(), vec![-1, 2, -3]);
    }

    #[test]
    fn vec_module_zero_identity() {
        let a: Vec<i64> = vec![5, 10];
        let z: Vec<i64> = Vec::zero_module();
        assert_eq!(a.add_mod(&z), a);
    }

    #[test]
    fn vec_module_additive_inverse() {
        let a: Vec<i64> = vec![3, -7, 11];
        assert!(a.add_mod(&a.neg_mod()).is_zero_mod());
    }

    #[test]
    fn vec_module_scale_distributivity() {
        let a: Vec<i64> = vec![1, 2];
        let b: Vec<i64> = vec![3, 4];
        let r = 5i64;
        assert_eq!(a.add_mod(&b).scale(&r), a.scale(&r).add_mod(&b.scale(&r)));
    }

    #[test]
    fn vec_module_ring_distributivity_over_f64() {
        let a: Vec<f64> = vec![1.0, -2.0, 3.5];
        let r = 2.0f64;
        let s = -0.5f64;
        let lhs = a.scale(&(r + s));
        let rhs = a.scale(&r).add_mod(&a.scale(&s));
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn vec_module_scalar_associativity_over_f64() {
        let a: Vec<f64> = vec![1.0, -2.0, 3.5];
        let r = 2.0f64;
        let s = -0.5f64;
        let lhs = a.scale(&(r * s));
        let rhs = a.scale(&s).scale(&r);
        assert_eq!(lhs, rhs);
    }

    #[test]
    fn vec_module_scalar_identity_and_zero_over_f64() {
        let a: Vec<f64> = vec![1.0, -2.0, 3.5];
        assert_eq!(a.scale(&1.0), a);
        assert!(a.scale(&0.0).is_zero_mod());
    }
}

// ============================================================================
// VectorSpace: Module over a Field
// ============================================================================

use crate::obstruction_engine::algebra::scalars::ring::Field;

/// A vector space over a field K.
/// Inherits all Module operations; adds dimension concept.
pub trait VectorSpace<K: Field>: Module<K> {
    /// Dimension of the space (may be None for infinite-dimensional).
    fn dimension(&self) -> Option<usize>;
}

/// Vec<K> as a finite-dimensional vector space.
impl<K: Field> VectorSpace<K> for Vec<K> {
    fn dimension(&self) -> Option<usize> {
        Some(self.len())
    }
}

// ============================================================================
// InnerProductSpace: VectorSpace with a sesquilinear form
// ============================================================================

/// An inner product space over a field K.
///
/// Laws:
///   1. Linearity in first argument: <ax + by, z> = a<x,z> + b<y,z>
///   2. Conjugate symmetry: <x,y> = <y,x>* (for real fields, symmetry)
///   3. Positive definiteness: <x,x> ≥ 0, with equality iff x = 0
pub trait InnerProductSpace<K: Field>: VectorSpace<K> {
    /// Inner product ⟨self, other⟩ → K.
    fn inner_product(&self, other: &Self) -> K;

    /// Norm² = ⟨self, self⟩.
    fn norm_sq_ip(&self) -> K {
        self.inner_product(self)
    }
}

/// Vec<f64> as a real inner product space (dot product).
impl InnerProductSpace<f64> for Vec<f64> {
    fn inner_product(&self, other: &Self) -> f64 {
        self.iter().zip(other.iter()).map(|(a, b)| a * b).sum()
    }
}

#[cfg(test)]
mod ip_tests {
    use super::*;

    #[test]
    fn vec_f64_inner_product() {
        let a = vec![1.0, 2.0, 3.0];
        let b = vec![4.0, 5.0, 6.0];
        assert!((a.inner_product(&b) - 32.0).abs() < 1e-15);
    }

    #[test]
    fn vec_f64_norm_sq() {
        let a = vec![3.0, 4.0];
        assert!((a.norm_sq_ip() - 25.0).abs() < 1e-15);
    }

    #[test]
    fn vec_f64_inner_product_symmetry() {
        let a = vec![1.0, 2.0];
        let b = vec![3.0, -1.0];
        assert!((a.inner_product(&b) - b.inner_product(&a)).abs() < 1e-15);
    }

    #[test]
    fn vec_f64_inner_product_linearity() {
        let x = vec![1.0, 2.0];
        let y = vec![3.0, 4.0];
        let z = vec![5.0, 6.0];
        let r = 2.0f64;
        // <rx + y, z> = r<x,z> + <y,z>
        let lhs = x.scale(&r).add_mod(&y).inner_product(&z);
        let rhs = r * x.inner_product(&z) + y.inner_product(&z);
        assert!((lhs - rhs).abs() < 1e-12);
    }

    #[test]
    fn vec_f64_positive_definiteness() {
        let zero: Vec<f64> = vec![0.0, 0.0];
        let nonzero = vec![1.0, 0.0];
        assert!(zero.norm_sq_ip().abs() < 1e-15);
        assert!(nonzero.norm_sq_ip() > 0.0);
    }

    #[test]
    fn vec_f64_dimension() {
        use super::VectorSpace;
        let v = vec![1.0, 2.0, 3.0];
        assert_eq!(v.dimension(), Some(3));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__module.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__module.rs bytes=2184 sha256=c33e18443c659e844e3bb871a6ddf3a572c0d91a082280574f708f18ea6a3bd6
//! # L043 — Module Theory
//! status: Coal
//! R-modules: abelian groups with a ring action. Generalize vector spaces (R=field).
//! Tower: down → l042 (rings), up → l029 (homological: Ext/Tor), l044 (tensor products)

/// A finitely-generated free module over ℤ: ℤ^n with scalar multiplication.
#[derive(Debug, Clone, PartialEq)]
pub struct FreeModule {
    pub coords: Vec<i64>,
}

impl FreeModule {
    pub fn zero(n: usize) -> Self {
        Self { coords: vec![0; n] }
    }
    pub fn add(&self, other: &Self) -> Self {
        Self {
            coords: self
                .coords
                .iter()
                .zip(&other.coords)
                .map(|(a, b)| a + b)
                .collect(),
        }
    }
    pub fn scalar_mul(&self, r: i64) -> Self {
        Self {
            coords: self.coords.iter().map(|x| r * x).collect(),
        }
    }
    pub fn rank(&self) -> usize {
        self.coords.len()
    }
    /// Torsion element: m such that r·m = 0 for some nonzero r.
    pub fn is_torsion_free(&self) -> bool {
        true
    } // ℤⁿ is free, always torsion-free
}

/// Module homomorphism: an ℤ-linear map ℤⁿ → ℤᵐ given by matrix.
pub struct ModuleHom {
    pub matrix: Vec<Vec<i64>>,
    pub m: usize,
    pub n: usize,
}

impl ModuleHom {
    pub fn apply(&self, x: &FreeModule) -> FreeModule {
        FreeModule {
            coords: (0..self.m)
                .map(|i| {
                    self.matrix[i]
                        .iter()
                        .zip(&x.coords)
                        .map(|(a, b)| a * b)
                        .sum()
                })
                .collect(),
        }
    }
    pub fn kernel_rank(&self) -> usize {
        self.n.saturating_sub(self.m)
    } // approx for free modules
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_free_module_add() {
        let a = FreeModule {
            coords: vec![1, 2, 3],
        };
        let b = FreeModule {
            coords: vec![4, 5, 6],
        };
        assert_eq!(a.add(&b).coords, vec![5, 7, 9]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l043__module.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__module.rs bytes=1727 sha256=1e4afabbaa849bbc18a1884b8429b7934a6a8e10a1ba01556b08c7c7f573eb91

#[derive(Debug, Clone, PartialEq)]
pub struct FreeModule {
    pub coords: Vec<i64>,
}

impl FreeModule {
    pub fn zero(n: usize) -> Self {
        Self { coords: vec![0; n] }
    }
    pub fn add(&self, other: &Self) -> Self {
        Self {
            coords: self
                .coords
                .iter()
                .zip(&other.coords)
                .map(|(a, b)| a + b)
                .collect(),
        }
    }
    pub fn scalar_mul(&self, r: i64) -> Self {
        Self {
            coords: self.coords.iter().map(|x| r * x).collect(),
        }
    }
    pub fn rank(&self) -> usize {
        self.coords.len()
    }
    pub fn is_torsion_free(&self) -> bool {
        true
    } // ℤⁿ is free, always torsion-free
}

pub struct ModuleHom {
    pub matrix: Vec<Vec<i64>>,
    pub m: usize,
    pub n: usize,
}

impl ModuleHom {
    pub fn apply(&self, x: &FreeModule) -> FreeModule {
        FreeModule {
            coords: (0..self.m)
                .map(|i| {
                    self.matrix[i]
                        .iter()
                        .zip(&x.coords)
                        .map(|(a, b)| a * b)
                        .sum()
                })
                .collect(),
        }
    }
    pub fn kernel_rank(&self) -> usize {
        self.n.saturating_sub(self.m)
    } // approx for free modules
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_free_module_add() {
        let a = FreeModule {
            coords: vec![1, 2, 3],
        };
        let b = FreeModule {
            coords: vec![4, 5, 6],
        };
        assert_eq!(a.add(&b).coords, vec![5, 7, 9]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__module.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__module.rs bytes=25 sha256=0286e5cbe268c79d3ea278743e5286626187c9aa97d574782e9b7a5d733db722
// Stub file: module.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__module.rs
