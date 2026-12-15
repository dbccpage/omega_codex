//! Descent Data — Layer 3 of the algebra tower.
//!
//! Algebraic encoding of descent: when local objects glue to global ones.
//! The cocycle condition ensures local-to-global consistency.

// ============================================================================
// DescentData
// ============================================================================

/// Descent data for gluing local objects.
///
/// Given a covering {Uᵢ → U}, descent data consists of:
///   - local objects Fᵢ over each Uᵢ
///   - gluing isomorphisms φᵢⱼ: Fᵢ|_{Uᵢⱼ} → Fⱼ|_{Uᵢⱼ}
///
/// Laws (cocycle condition):
///   φⱼₖ ∘ φᵢⱼ = φᵢₖ  on triple overlaps Uᵢⱼₖ
pub trait DescentData {
    type LocalObject: Clone + PartialEq + std::fmt::Debug;
    type GluingIso: Clone + PartialEq + std::fmt::Debug;

    /// Local objects over each element of the covering.
    fn local_objects(&self) -> &[Self::LocalObject];

    /// Gluing isomorphisms indexed by pairs (i, j).
    fn gluing(&self, i: usize, j: usize) -> Option<&Self::GluingIso>;

    /// Check the cocycle condition: φ_{j,k} ∘ φ_{i,j} = φ_{i,k}.
    fn check_cocycle_condition(
        &self,
        i: usize,
        j: usize,
        k: usize,
        compose: impl Fn(&Self::GluingIso, &Self::GluingIso) -> Self::GluingIso,
    ) -> bool {
        match (self.gluing(i, j), self.gluing(j, k), self.gluing(i, k)) {
            (Some(phi_ij), Some(phi_jk), Some(phi_ik)) => compose(phi_ij, phi_jk) == *phi_ik,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Trivial descent: 2 objects, identity gluings
    struct TrivialDescent {
        objects: Vec<i64>,
        gluings: Vec<Vec<Option<i64>>>,
    }

    impl DescentData for TrivialDescent {
        type LocalObject = i64;
        type GluingIso = i64;

        fn local_objects(&self) -> &[i64] {
            &self.objects
        }
        fn gluing(&self, i: usize, j: usize) -> Option<&i64> {
            self.gluings
                .get(i)
                .and_then(|row| row.get(j).and_then(|v| v.as_ref()))
        }
    }

    fn make_trivial() -> TrivialDescent {
        TrivialDescent {
            objects: vec![1, 2],
            gluings: vec![
                vec![Some(0), Some(0)], // φ_{0,0}=0, φ_{0,1}=0
                vec![Some(0), Some(0)], // φ_{1,0}=0, φ_{1,1}=0
            ],
        }
    }

    #[test]
    fn trivial_descent_has_objects() {
        let d = make_trivial();
        assert_eq!(d.local_objects().len(), 2);
    }

    #[test]
    fn trivial_descent_cocycle_holds() {
        let d = make_trivial();
        // 0 + 0 = 0 (identity composition in additive group)
        assert!(d.check_cocycle_condition(0, 1, 0, |a, b| a + b));
    }

    #[test]
    fn missing_gluing_fails_cocycle() {
        let d = TrivialDescent {
            objects: vec![1],
            gluings: vec![vec![Some(0)]],
        };
        // (0,1) doesn't exist
        assert!(!d.check_cocycle_condition(0, 1, 0, |a, b| a + b));
    }
}
