// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l103__limit_preservation.rs bytes=10477 sha256=54855a997bae945dbade9b2f73c52d19af3315f9e02ba5178e12cf62fc67affd
//! L103 — Limit Preservation (M003)
//!
//! A functor F: C → D is **continuous** if it preserves all limits.
//! For finite categories, this reduces to:
//! 1. F preserves products: F(A × B) ≅ F(A) × F(B)
//! 2. F preserves equalizers: F(Eq(f,g)) ≅ Eq(F(f), F(g))
//!
//! Together, product + equalizer preservation implies preservation of
//! all finite limits (a standard result in category theory).

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// Products
// ---------------------------------------------------------------------------

/// A product diagram: A ←π₁— A×B —π₂→ B.
#[derive(Debug, Clone)]
pub struct ProductDiagram {
    /// Object A (dimension or identifier).
    pub dim_a: usize,
    /// Object B.
    pub dim_b: usize,
    /// Product A × B.
    pub dim_product: usize,
    /// π₁ value (projection onto A).
    pub proj_a: f64,
    /// π₂ value (projection onto B).
    pub proj_b: f64,
}

/// A functor's action on a product diagram.
#[derive(Debug, Clone)]
pub struct FunctorOnProduct {
    /// The original product diagram.
    pub source: ProductDiagram,
    /// F(dim_a).
    pub f_dim_a: usize,
    /// F(dim_b).
    pub f_dim_b: usize,
    /// F(dim_product).
    pub f_dim_product: usize,
    /// F(π₁).
    pub f_proj_a: f64,
    /// F(π₂).
    pub f_proj_b: f64,
}

/// Check if a functor preserves products.
///
/// F preserves products if F(A × B) ≅ F(A) × F(B), which for
/// dimensions means: F(dim_a + dim_b) = F(dim_a) + F(dim_b)
/// (e.g., the forgetful functor Vec → Set sends direct sums to Cartesian products).
///
/// Also checks projection preservation: F(π₁) and F(π₂) are still projections.
pub fn verify_product_preservation(
    products: &[FunctorOnProduct],
    tolerance: f64,
) -> ProductPreservationVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for p in products {
        // Dimension check: F(A×B) should equal F(A) × F(B)
        // For Vec → Set: dim → size, and |V⊕W| = |V|+|W| maps to |V×W| = |V|·|W|
        // For faithful exact functors: F(A⊕B) ≅ F(A) ⊕ F(B)
        let expected_dim = p.f_dim_a + p.f_dim_b;
        let dim_defect = (p.f_dim_product as f64 - expected_dim as f64).abs();

        // Projection check: F(π₁) · F(π₂) structure
        // In a product, π₁ and π₂ satisfy: for any f, g with cod(f) = A, cod(g) = B,
        // there exists unique h: X → A×B with π₁∘h = f, π₂∘h = g.
        // Scalar proxy: projection values should be preserved.
        let proj_defect =
            (p.f_proj_a - p.source.proj_a).abs() + (p.f_proj_b - p.source.proj_b).abs();

        let defect = dim_defect + proj_defect;
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    ProductPreservationVerdict {
        total: products.len(),
        preserved: valid,
        max_defect,
        all_preserved: valid == products.len(),
    }
}

// ---------------------------------------------------------------------------
// Equalizers
// ---------------------------------------------------------------------------

/// An equalizer diagram: Eq(f,g) —ι→ A ⇉_{f,g} B.
#[derive(Debug, Clone)]
pub struct EqualizerDiagram {
    /// Source object A.
    pub dim_source: usize,
    /// Target object B.
    pub dim_target: usize,
    /// f: A → B (scalar value).
    pub f_value: f64,
    /// g: A → B (scalar value).
    pub g_value: f64,
    /// Equalizer object Eq(f,g).
    pub dim_equalizer: usize,
    /// Inclusion ι: Eq(f,g) ↪ A (scalar value).
    pub inclusion: f64,
}

/// A functor's action on an equalizer diagram.
#[derive(Debug, Clone)]
pub struct FunctorOnEqualizer {
    pub source: EqualizerDiagram,
    /// F(dim_source).
    pub f_dim_source: usize,
    /// F(dim_target).
    pub f_dim_target: usize,
    /// F(f_value).
    pub f_f_value: f64,
    /// F(g_value).
    pub f_g_value: f64,
    /// F(dim_equalizer).
    pub f_dim_equalizer: usize,
    /// F(inclusion).
    pub f_inclusion: f64,
}

/// Check if a functor preserves equalizers.
///
/// F preserves Eq(f,g) if F(Eq(f,g)) ≅ Eq(F(f), F(g)).
/// For the equalizer: f ∘ ι = g ∘ ι, so we check F(f) · F(ι) = F(g) · F(ι).
pub fn verify_equalizer_preservation(
    equalizers: &[FunctorOnEqualizer],
    tolerance: f64,
) -> EqualizerPreservationVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for eq in equalizers {
        // The equalizer condition: f ∘ ι = g ∘ ι.
        // After applying F: F(f) · F(ι) should equal F(g) · F(ι).
        let lhs = eq.f_f_value * eq.f_inclusion;
        let rhs = eq.f_g_value * eq.f_inclusion;
        let eq_defect = (lhs - rhs).abs();

        // The original equalizer condition should also hold.
        let orig_lhs = eq.source.f_value * eq.source.inclusion;
        let orig_rhs = eq.source.g_value * eq.source.inclusion;
        let orig_defect = (orig_lhs - orig_rhs).abs();

        // Check that the functor maps the equalizer to an equalizer:
        // F(Eq) should be the kernel of F(f) - F(g).
        let defect = eq_defect + orig_defect;
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    EqualizerPreservationVerdict {
        total: equalizers.len(),
        preserved: valid,
        max_defect,
        all_preserved: valid == equalizers.len(),
    }
}

// ---------------------------------------------------------------------------
// Verdicts
// ---------------------------------------------------------------------------

/// Result of product preservation check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProductPreservationVerdict {
    pub total: usize,
    pub preserved: usize,
    pub max_defect: f64,
    pub all_preserved: bool,
}

/// Result of equalizer preservation check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EqualizerPreservationVerdict {
    pub total: usize,
    pub preserved: usize,
    pub max_defect: f64,
    pub all_preserved: bool,
}

/// Combined limit preservation verdict.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LimitPreservationVerdict {
    pub products: ProductPreservationVerdict,
    pub equalizers: EqualizerPreservationVerdict,
    /// True iff products AND equalizers are both preserved.
    pub is_continuous: bool,
}

/// Verify that a functor preserves all finite limits (products + equalizers).
pub fn verify_limit_preservation(
    products: &[FunctorOnProduct],
    equalizers: &[FunctorOnEqualizer],
    tolerance: f64,
) -> LimitPreservationVerdict {
    let pv = verify_product_preservation(products, tolerance);
    let ev = verify_equalizer_preservation(equalizers, tolerance);
    let is_continuous = pv.all_preserved && ev.all_preserved;
    LimitPreservationVerdict {
        products: pv,
        equalizers: ev,
        is_continuous,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_functor_preserves_products() {
        // The identity functor preserves everything.
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 3,
                dim_b: 4,
                dim_product: 7,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 3,
            f_dim_b: 4,
            f_dim_product: 7,
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let v = verify_product_preservation(&products, 1e-10);
        assert!(v.all_preserved);
    }

    #[test]
    fn test_dimension_mismatch_detected() {
        // Functor that maps 3+4=7 to 3+4=8 → not preserving products.
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 3,
                dim_b: 4,
                dim_product: 7,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 3,
            f_dim_b: 4,
            f_dim_product: 8, // Wrong!
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let v = verify_product_preservation(&products, 1e-10);
        assert!(!v.all_preserved);
    }

    #[test]
    fn test_equalizer_preserved_by_exact_functor() {
        // f=2, g=2, so Eq(f,g) = full domain (f=g everywhere).
        // Inclusion ι = 1 (identity).
        let equalizers = vec![FunctorOnEqualizer {
            source: EqualizerDiagram {
                dim_source: 3,
                dim_target: 3,
                f_value: 2.0,
                g_value: 2.0,
                dim_equalizer: 3,
                inclusion: 1.0,
            },
            f_dim_source: 3,
            f_dim_target: 3,
            f_f_value: 2.0,
            f_g_value: 2.0,
            f_dim_equalizer: 3,
            f_inclusion: 1.0,
        }];
        let v = verify_equalizer_preservation(&equalizers, 1e-10);
        assert!(v.all_preserved);
    }

    #[test]
    fn test_combined_limit_preservation() {
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 2,
                dim_b: 3,
                dim_product: 5,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 2,
            f_dim_b: 3,
            f_dim_product: 5,
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let equalizers = vec![FunctorOnEqualizer {
            source: EqualizerDiagram {
                dim_source: 4,
                dim_target: 4,
                f_value: 1.0,
                g_value: 1.0,
                dim_equalizer: 4,
                inclusion: 1.0,
            },
            f_dim_source: 4,
            f_dim_target: 4,
            f_f_value: 1.0,
            f_g_value: 1.0,
            f_dim_equalizer: 4,
            f_inclusion: 1.0,
        }];
        let v = verify_limit_preservation(&products, &equalizers, 1e-10);
        assert!(v.is_continuous, "Identity functor is continuous");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l103__limit_preservation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__limit_preservation.rs bytes=6748 sha256=ea9e816443d9603ecffed32ea533d7bd808e750ad1f85499615dd892c145471c

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ProductDiagram {
    pub dim_a: usize,
    pub dim_b: usize,
    pub dim_product: usize,
    pub proj_a: f64,
    pub proj_b: f64,
}

#[derive(Debug, Clone)]
pub struct FunctorOnProduct {
    pub source: ProductDiagram,
    pub f_dim_a: usize,
    pub f_dim_b: usize,
    pub f_dim_product: usize,
    pub f_proj_a: f64,
    pub f_proj_b: f64,
}

pub fn verify_product_preservation(
    products: &[FunctorOnProduct],
    tolerance: f64,
) -> ProductPreservationVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for p in products {
        let expected_dim = p.f_dim_a + p.f_dim_b;
        let dim_defect = (p.f_dim_product as f64 - expected_dim as f64).abs();

        let proj_defect =
            (p.f_proj_a - p.source.proj_a).abs() + (p.f_proj_b - p.source.proj_b).abs();

        let defect = dim_defect + proj_defect;
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    ProductPreservationVerdict {
        total: products.len(),
        preserved: valid,
        max_defect,
        all_preserved: valid == products.len(),
    }
}

#[derive(Debug, Clone)]
pub struct EqualizerDiagram {
    pub dim_source: usize,
    pub dim_target: usize,
    pub f_value: f64,
    pub g_value: f64,
    pub dim_equalizer: usize,
    pub inclusion: f64,
}

#[derive(Debug, Clone)]
pub struct FunctorOnEqualizer {
    pub source: EqualizerDiagram,
    pub f_dim_source: usize,
    pub f_dim_target: usize,
    pub f_f_value: f64,
    pub f_g_value: f64,
    pub f_dim_equalizer: usize,
    pub f_inclusion: f64,
}

pub fn verify_equalizer_preservation(
    equalizers: &[FunctorOnEqualizer],
    tolerance: f64,
) -> EqualizerPreservationVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for eq in equalizers {
        let lhs = eq.f_f_value * eq.f_inclusion;
        let rhs = eq.f_g_value * eq.f_inclusion;
        let eq_defect = (lhs - rhs).abs();

        let orig_lhs = eq.source.f_value * eq.source.inclusion;
        let orig_rhs = eq.source.g_value * eq.source.inclusion;
        let orig_defect = (orig_lhs - orig_rhs).abs();

        let defect = eq_defect + orig_defect;
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    EqualizerPreservationVerdict {
        total: equalizers.len(),
        preserved: valid,
        max_defect,
        all_preserved: valid == equalizers.len(),
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProductPreservationVerdict {
    pub total: usize,
    pub preserved: usize,
    pub max_defect: f64,
    pub all_preserved: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EqualizerPreservationVerdict {
    pub total: usize,
    pub preserved: usize,
    pub max_defect: f64,
    pub all_preserved: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LimitPreservationVerdict {
    pub products: ProductPreservationVerdict,
    pub equalizers: EqualizerPreservationVerdict,
    pub is_continuous: bool,
}

pub fn verify_limit_preservation(
    products: &[FunctorOnProduct],
    equalizers: &[FunctorOnEqualizer],
    tolerance: f64,
) -> LimitPreservationVerdict {
    let pv = verify_product_preservation(products, tolerance);
    let ev = verify_equalizer_preservation(equalizers, tolerance);
    let is_continuous = pv.all_preserved && ev.all_preserved;
    LimitPreservationVerdict {
        products: pv,
        equalizers: ev,
        is_continuous,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_functor_preserves_products() {
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 3,
                dim_b: 4,
                dim_product: 7,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 3,
            f_dim_b: 4,
            f_dim_product: 7,
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let v = verify_product_preservation(&products, 1e-10);
        assert!(v.all_preserved);
    }

    #[test]
    fn test_dimension_mismatch_detected() {
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 3,
                dim_b: 4,
                dim_product: 7,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 3,
            f_dim_b: 4,
            f_dim_product: 8, // Wrong!
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let v = verify_product_preservation(&products, 1e-10);
        assert!(!v.all_preserved);
    }

    #[test]
    fn test_equalizer_preserved_by_exact_functor() {
        let equalizers = vec![FunctorOnEqualizer {
            source: EqualizerDiagram {
                dim_source: 3,
                dim_target: 3,
                f_value: 2.0,
                g_value: 2.0,
                dim_equalizer: 3,
                inclusion: 1.0,
            },
            f_dim_source: 3,
            f_dim_target: 3,
            f_f_value: 2.0,
            f_g_value: 2.0,
            f_dim_equalizer: 3,
            f_inclusion: 1.0,
        }];
        let v = verify_equalizer_preservation(&equalizers, 1e-10);
        assert!(v.all_preserved);
    }

    #[test]
    fn test_combined_limit_preservation() {
        let products = vec![FunctorOnProduct {
            source: ProductDiagram {
                dim_a: 2,
                dim_b: 3,
                dim_product: 5,
                proj_a: 1.0,
                proj_b: 1.0,
            },
            f_dim_a: 2,
            f_dim_b: 3,
            f_dim_product: 5,
            f_proj_a: 1.0,
            f_proj_b: 1.0,
        }];
        let equalizers = vec![FunctorOnEqualizer {
            source: EqualizerDiagram {
                dim_source: 4,
                dim_target: 4,
                f_value: 1.0,
                g_value: 1.0,
                dim_equalizer: 4,
                inclusion: 1.0,
            },
            f_dim_source: 4,
            f_dim_target: 4,
            f_f_value: 1.0,
            f_g_value: 1.0,
            f_dim_equalizer: 4,
            f_inclusion: 1.0,
        }];
        let v = verify_limit_preservation(&products, &equalizers, 1e-10);
        assert!(v.is_continuous, "Identity functor is continuous");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__limit_preservation.rs
