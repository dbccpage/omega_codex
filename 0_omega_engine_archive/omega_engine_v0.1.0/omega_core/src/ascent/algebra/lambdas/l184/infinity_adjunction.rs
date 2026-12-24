//! # L184 — ∞-Adjunctions
//!
//! An adjunction F ⊣ G between ∞-categories C and D consists of:
//! - ∞-functors F: C → D (left adjoint) and G: D → C (right adjoint)
//! - Unit η: id_C ⇒ GF and counit ε: FG ⇒ id_D
//! - Triangle identities (up to coherent homotopy)
//!
//! ## Tower bridges
//! ```text
//! down → L182 (∞-functors), L183 (∞-natural transformations)
//! up   → L186 (∞-topoi: sheafification adjunction)
//! ```

use crate::ascent::lambdas::l182::infinity_functor::InfinityFunctor;
use crate::ascent::lambdas::l183::infinity_nat_trans::InfinityNatTrans;

/// An ∞-adjunction F ⊣ G.
#[derive(Debug, Clone)]
pub struct InfinityAdjunction {
    pub name: String,
    pub left: InfinityFunctor,
    pub right: InfinityFunctor,
    pub unit: InfinityNatTrans,
    pub counit: InfinityNatTrans,
}

/// Classification of adjunctions.
#[derive(Debug, Clone, PartialEq)]
pub enum AdjunctionType {
    /// F ⊣ G with F fully faithful → G is a localization.
    Localization,
    /// F ⊣ G with G fully faithful → F is a colocalization.
    Colocalization,
    /// F ⊣ G is a reflection (unit is an equivalence).
    Reflection,
    /// General adjunction.
    General,
}

impl InfinityAdjunction {
    pub fn new(
        name: &str,
        left: InfinityFunctor,
        right: InfinityFunctor,
        unit: InfinityNatTrans,
        counit: InfinityNatTrans,
    ) -> Self {
        Self {
            name: name.to_string(),
            left,
            right,
            unit,
            counit,
        }
    }

    /// Classify the adjunction type.
    pub fn classify(&self) -> AdjunctionType {
        // Check if unit components are all equivalences → reflection
        if self.unit.is_isomorphism() {
            return AdjunctionType::Reflection;
        }
        AdjunctionType::General
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_adjunction_creation() {
        let l = InfinityFunctor::identity(2);
        let r = InfinityFunctor::identity(2);
        let eta = InfinityNatTrans::identity(&l, &[0, 1, 2]);
        let eps = InfinityNatTrans::identity(&r, &[0, 1, 2]);
        let adj = InfinityAdjunction::new("test", l, r, eta, eps);
        assert_eq!(adj.classify(), AdjunctionType::Reflection);
    }
}
