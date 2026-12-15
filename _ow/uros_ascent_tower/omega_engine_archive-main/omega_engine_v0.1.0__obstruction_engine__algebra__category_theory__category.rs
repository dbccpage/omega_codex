//! Category — Layer 4 of the algebra tower.
//!
//! Generic categorical core decoupled from FinitePosetGraph.
//! FinitePosetGraph becomes ONE instance, not the basis.

// ============================================================================
// Category
// ============================================================================

/// A category: objects, morphisms, identity, source, target, composition.
///
/// Laws:
///   1. compose(id(x), f) = f  (left identity)
///   2. compose(f, id(y)) = f  (right identity)
///   3. compose(compose(f, g), h) = compose(f, compose(g, h))  (associativity)
pub trait Category {
    type Ob: Clone + Eq + std::fmt::Debug;
    type Mor: Clone + Eq + std::fmt::Debug;

    fn id(&self, x: &Self::Ob) -> Self::Mor;
    fn src(&self, f: &Self::Mor) -> Self::Ob;
    fn tgt(&self, f: &Self::Mor) -> Self::Ob;

    /// Compose f: A → B with g: B → C to get g∘f: A → C.
    /// Returns None if tgt(f) ≠ src(g).
    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;

    /// Law witness: left identity.
    fn check_left_identity(&self, f: &Self::Mor) -> bool {
        let id_src = self.id(&self.src(f));
        self.compose(&id_src, f).map(|g| g == *f).unwrap_or(false)
    }

    /// Law witness: right identity.
    fn check_right_identity(&self, f: &Self::Mor) -> bool {
        let id_tgt = self.id(&self.tgt(f));
        self.compose(f, &id_tgt).map(|g| g == *f).unwrap_or(false)
    }

    /// Law witness: associativity.
    /// Given composable f, g, h: checks (f;g);h = f;(g;h).
    fn check_associativity(&self, f: &Self::Mor, g: &Self::Mor, h: &Self::Mor) -> bool {
        let fg_h = self.compose(f, g).and_then(|fg| self.compose(&fg, h));
        let f_gh = self.compose(g, h).and_then(|gh| self.compose(f, &gh));
        match (fg_h, f_gh) {
            (Some(left), Some(right)) => left == right,
            (None, None) => true, // both fail = vacuously true
            _ => false,
        }
    }

    /// Law witness: identity has matching src and tgt.
    fn check_id_boundaries(&self, x: &Self::Ob) -> bool {
        let id_x = self.id(x);
        self.src(&id_x) == *x && self.tgt(&id_x) == *x
    }
}

// ============================================================================
// Functor
// ============================================================================

/// A functor F: C → D between categories.
pub trait Functor {
    type Source: Category;
    type Target: Category;

    fn map_ob(&self, x: &<Self::Source as Category>::Ob) -> <Self::Target as Category>::Ob;
    fn map_mor(&self, f: &<Self::Source as Category>::Mor) -> <Self::Target as Category>::Mor;
}

// ============================================================================
// Concrete: Discrete category (objects only, only identity morphisms)
// ============================================================================

#[derive(Clone, Debug)]
pub struct DiscreteCategory<T: Clone + Eq + std::fmt::Debug> {
    _phantom: std::marker::PhantomData<T>,
}

impl<T: Clone + Eq + std::fmt::Debug> DiscreteCategory<T> {
    pub fn new() -> Self {
        DiscreteCategory {
            _phantom: std::marker::PhantomData,
        }
    }
}

/// In a discrete category, morphisms are just (source, target) identity pairs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscreteMor<T: Clone + Eq + std::fmt::Debug> {
    pub object: T,
}

impl<T: Clone + Eq + std::fmt::Debug> Category for DiscreteCategory<T> {
    type Ob = T;
    type Mor = DiscreteMor<T>;

    fn id(&self, x: &T) -> DiscreteMor<T> {
        DiscreteMor { object: x.clone() }
    }

    fn src(&self, f: &DiscreteMor<T>) -> T {
        f.object.clone()
    }

    fn tgt(&self, f: &DiscreteMor<T>) -> T {
        f.object.clone()
    }

    fn compose(&self, f: &DiscreteMor<T>, g: &DiscreteMor<T>) -> Option<DiscreteMor<T>> {
        (f.object == g.object).then(|| DiscreteMor {
            object: f.object.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discrete_category_identity() {
        let cat = DiscreteCategory::<i32>::new();
        let id_5 = cat.id(&5);
        assert_eq!(cat.src(&id_5), 5);
        assert_eq!(cat.tgt(&id_5), 5);
    }

    #[test]
    fn id_has_matching_src_and_tgt() {
        let cat = DiscreteCategory::<i32>::new();
        assert!(cat.check_id_boundaries(&42));
        assert!(cat.check_id_boundaries(&0));
        assert!(cat.check_id_boundaries(&-99));
    }

    #[test]
    fn compose_id_left_for_multiple_objects() {
        let cat = DiscreteCategory::<i32>::new();
        for &obj in &[1, 2, 42, -7, 0] {
            let f = cat.id(&obj);
            assert!(
                cat.check_left_identity(&f),
                "left identity failed for obj={}",
                obj
            );
        }
    }

    #[test]
    fn compose_id_right_for_multiple_objects() {
        let cat = DiscreteCategory::<i32>::new();
        for &obj in &[1, 2, 42, -7, 0] {
            let f = cat.id(&obj);
            assert!(
                cat.check_right_identity(&f),
                "right identity failed for obj={}",
                obj
            );
        }
    }

    #[test]
    fn compose_returns_none_on_boundary_mismatch() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&1);
        let g = cat.id(&2);
        assert_eq!(cat.compose(&f, &g), None);
    }

    #[test]
    fn discrete_category_associativity_via_trait_checker() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&3);
        let g = cat.id(&3);
        let h = cat.id(&3);
        assert!(cat.check_associativity(&f, &g, &h));
    }

    #[test]
    fn discrete_category_associativity_mismatch_is_vacuously_true() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&1);
        let g = cat.id(&2);
        let h = cat.id(&3);
        // All compose calls fail → vacuously true
        assert!(cat.check_associativity(&f, &g, &h));
    }
}
