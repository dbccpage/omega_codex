// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l036__alggeom.rs bytes=3141 sha256=984e268e1d190efc634a3ed62cc1dd5fbbe47157a73532398dd78bcf4ea999ff
//! --- yaml
//! title: alggeom
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Algebraic Geometry
//! substrate: Rust
//! ---
//! # L036 — Algebraic Geometry
//!
//! The geometry of polynomial equations: varieties, schemes, sheaves.
//! Spec(R) converts commutative algebra (l034) into geometric spaces.
//! The bridge between algebra and geometry.
//!
//! Tower bridges:
//!   down → l034 (commutative algebra), l023 (smooth geometry)
//!   up   → l037 (arithmetic geometry), l167 (∞-stacks)

/// An affine variety V(f₁,...,fₖ) — common zero locus of polynomials.
#[derive(Debug, Clone)]
pub struct AffineVariety {
    pub dim_ambient: usize,          // dimension of ambient space ℝⁿ
    pub defining_polynomials: usize, // number of generators of the ideal
}

impl AffineVariety {
    /// Expected codimension (dimension drops by one per equation, generically).
    pub fn expected_codim(&self) -> usize {
        self.defining_polynomials.min(self.dim_ambient)
    }

    /// Dimension of the variety (Krull dimension estimate).
    pub fn dim_estimate(&self) -> i64 {
        self.dim_ambient as i64 - self.expected_codim() as i64
    }
}

/// Spec of a ring R: the set of prime ideals with Zariski topology.
/// Prime ideals ↔ irreducible sub-varieties.
#[derive(Debug)]
pub struct Spec {
    pub ring_description: String,
    pub krull_dim: usize, // Krull dimension = length of longest prime chain
}

/// Hilbert Nullstellensatz: if f vanishes on V(I), then fᵏ ∈ I for some k.
/// Returns the radical exponent bound: k ≤ deg(f)^{dim ambient}.
pub fn nullstellensatz_bound(deg_f: usize, dim: usize) -> usize {
    deg_f.pow(dim as u32)
}

/// Bezout's theorem: degree of intersection of hypersurfaces of degrees d₁,...,dₖ.
/// Generically: #(V(f₁) ∩ ... ∩ V(fₖ)) = d₁ · d₂ · ... · dₖ.
pub fn bezout_count(degrees: &[usize]) -> usize {
    degrees.iter().product()
}

/// Tangent space dimension at a smooth point = dim of variety.
/// At a singular point: tangent space is larger.
pub fn is_smooth(tangent_space_dim: usize, variety_dim: usize) -> bool {
    tangent_space_dim == variety_dim
}

/// Hilbert polynomial: asymptotic dimension of graded pieces of R/I.
/// For a curve: P(n) = d·n + (1-g) where d = degree, g = genus.
pub fn hilbert_polynomial_curve(degree: i64, genus: i64, n: i64) -> i64 {
    degree * n + 1 - genus
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bezout_conics() {
        // Two conics (degree 2) intersect in 4 points (over ℂ, counted with mult)
        assert_eq!(bezout_count(&[2, 2]), 4);
    }

    #[test]
    fn test_curve_dim() {
        // Curve in ℝ² defined by one equation: dim = 2-1 = 1
        let v = AffineVariety {
            dim_ambient: 2,
            defining_polynomials: 1,
        };
        assert_eq!(v.dim_estimate(), 1);
    }

    #[test]
    fn test_hilbert_poly_p1() {
        // ℙ¹: genus 0, degree 1. P(n) = n+1.
        assert_eq!(hilbert_polynomial_curve(1, 0, 5), 6);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l036__alggeom.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__alggeom.rs bytes=1491 sha256=a416c70584161ffa0d853ec5abe9bd9ac45d6367a8a7cc8a5771714e6fde77f4

#[derive(Debug, Clone)]
pub struct AffineVariety {
    pub dim_ambient: usize,          // dimension of ambient space ℝⁿ
    pub defining_polynomials: usize, // number of generators of the ideal
}

impl AffineVariety {
    pub fn expected_codim(&self) -> usize {
        self.defining_polynomials.min(self.dim_ambient)
    }

    pub fn dim_estimate(&self) -> i64 {
        self.dim_ambient as i64 - self.expected_codim() as i64
    }
}

#[derive(Debug)]
pub struct Spec {
    pub ring_description: String,
    pub krull_dim: usize, // Krull dimension = length of longest prime chain
}

pub fn nullstellensatz_bound(deg_f: usize, dim: usize) -> usize {
    deg_f.pow(dim as u32)
}

pub fn bezout_count(degrees: &[usize]) -> usize {
    degrees.iter().product()
}

pub fn is_smooth(tangent_space_dim: usize, variety_dim: usize) -> bool {
    tangent_space_dim == variety_dim
}

pub fn hilbert_polynomial_curve(degree: i64, genus: i64, n: i64) -> i64 {
    degree * n + 1 - genus
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bezout_conics() {
        assert_eq!(bezout_count(&[2, 2]), 4);
    }

    #[test]
    fn test_curve_dim() {
        let v = AffineVariety {
            dim_ambient: 2,
            defining_polynomials: 1,
        };
        assert_eq!(v.dim_estimate(), 1);
    }

    #[test]
    fn test_hilbert_poly_p1() {
        assert_eq!(hilbert_polynomial_curve(1, 0, 5), 6);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__alggeom.rs
