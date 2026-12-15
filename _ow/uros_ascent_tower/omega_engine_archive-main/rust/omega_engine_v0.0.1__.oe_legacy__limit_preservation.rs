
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
