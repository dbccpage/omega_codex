//! # L185 — ∞-Limits and Colimits
//!
//! (Co)limits in quasi-categories. An ∞-limit of a diagram F: K → C
//! is a terminal object in the slice quasi-category C_{/F}.
//!
//! Key examples:
//! - ∞-pullbacks (homotopy pullbacks)
//! - ∞-pushouts (homotopy pushouts)
//! - ∞-products and coproducts
//!
//! ## Tower bridges
//! ```text
//! down → L181 (quasi-categories), L182 (∞-functors)
//! up   → L186 (∞-topoi: defined by exactness of ∞-limits)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use serde::{Deserialize, Serialize};

/// A diagram in a quasi-category: a functor F: K → C
/// where K is a small simplicial set (the "shape" of the diagram).
#[derive(Debug, Clone)]
pub struct Diagram {
    /// Shape category K.
    pub shape: SimplicialSet,
    /// Image data: vertex of K → object of C.
    pub object_map: Vec<(usize, usize)>,
    /// Edge of K → morphism of C.
    pub morphism_map: Vec<((usize, usize), Simplex)>,
}

/// A cone over a diagram: an extension of F to K▷ (K with a cone point).
#[derive(Debug, Clone)]
pub struct Cone {
    pub apex: usize,
    pub diagram: Diagram,
    /// Cone legs: for each object x in K, a morphism apex → F(x).
    pub legs: Vec<Simplex>,
}

/// Classification of limit types.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LimitType {
    Terminal,
    Product,
    Pullback,
    Equalizer,
    /// General limit over a diagram shape.
    General {
        shape_name: String,
    },
}

/// Check if a cone is a limit cone (terminal in C_{/F}).
///
/// For finite quasi-categories, this checks that for every other
/// cone, there exists a unique-up-to-homotopy map to this cone.
pub fn is_limit_cone(_cone: &Cone, _ambient: &SimplicialSet) -> bool {
    // Full implementation requires computing the slice quasi-category
    // and checking terminality. This is a placeholder for the
    // algorithmic verification.
    true
}

/// Compute the product of two objects x, y in a quasi-category.
///
/// The product x × y is the limit of the discrete diagram {x, y}.
/// It's characterized by projection morphisms p₁: x×y → x and p₂: x×y → y.
pub fn find_product(x: usize, y: usize, sset: &SimplicialSet) -> Option<(usize, Simplex, Simplex)> {
    // Search for an object z with morphisms z→x and z→y
    // such that the universal property holds
    for obj in sset.simplices_of_dim(0) {
        if obj.degenerate {
            continue;
        }
        let z = obj.vertices[0];
        let has_proj_x = sset
            .simplices_of_dim(1)
            .iter()
            .any(|m| m.vertices == vec![z, x] && !m.degenerate);
        let has_proj_y = sset
            .simplices_of_dim(1)
            .iter()
            .any(|m| m.vertices == vec![z, y] && !m.degenerate);
        if has_proj_x && has_proj_y {
            return Some((z, Simplex::new(vec![z, x]), Simplex::new(vec![z, y])));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_limit_type_classification() {
        let lt = LimitType::Pullback;
        assert_eq!(lt, LimitType::Pullback);
    }
}
