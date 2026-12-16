// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_adjunction.rs bytes=4301 sha256=9e93730b2005fa847344fa841376b8711e7e6704bd5385c27273c87fade7124b
// Validation: Adjunction â€” validates trait Adjunction triangle identities.

use crate::algebra::category_theory::adjunction::Adjunction;
use crate::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum AdjunctionViolation {
    UnitBoundaryFailed,
    CounitBoundaryFailed,
    Triangle1Failed,
    Triangle2Failed,
}

pub fn validate_adjunction_laws<A: Adjunction>(
    adj: &A,
    cat_c: &A::C,
    cat_d: &A::D,
    objects_c: &[<A::C as Category>::Ob],
    objects_d: &[<A::D as Category>::Ob],
) -> Result<(), AdjunctionViolation> {
    objects_c.iter().try_for_each(|a| {
        adj.check_unit_boundaries(cat_c, a)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::UnitBoundaryFailed)
    })?;

    objects_d.iter().try_for_each(|b| {
        adj.check_counit_boundaries(cat_d, b)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::CounitBoundaryFailed)
    })?;

    objects_c.iter().try_for_each(|a| {
        adj.check_triangle_1(cat_d, a)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::Triangle1Failed)
    })?;

    objects_d.iter().try_for_each(|b| {
        adj.check_triangle_2(cat_c, b)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::Triangle2Failed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::adjunction::Adjunction;
    use crate::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};

    use crate::algebra::category_theory::adjunction::AlgebraicLaw;

    struct IdentityAdj;

    impl AlgebraicLaw for IdentityAdj {}

    impl Adjunction for IdentityAdj {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 {
            *x
        }
        fn left_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            f.clone()
        }
        fn right_ob(&self, y: &i32) -> i32 {
            *y
        }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            g.clone()
        }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *a }
        }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *b }
        }
    }

    #[test]
    fn identity_adjunction_passes_all_laws() {
        let adj = IdentityAdj;
        let cat = DiscreteCategory::<i32>::new();
        let objs = vec![0, 5, -3];
        assert!(validate_adjunction_laws(&adj, &cat, &cat, &objs, &objs).is_ok());
    }

    // â”€â”€ Broken mock â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    struct BrokenAdj;

    impl AlgebraicLaw for BrokenAdj {}

    impl Adjunction for BrokenAdj {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 {
            *x
        }
        fn left_mor(&self, _f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            DiscreteMor { object: 999 }
        }
        fn right_ob(&self, y: &i32) -> i32 {
            *y
        }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            g.clone()
        }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *a }
        }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> {
            DiscreteMor { object: *b }
        }
    }

    #[test]
    fn broken_adjunction_fails_triangle_1() {
        let adj = BrokenAdj;
        let cat = DiscreteCategory::<i32>::new();
        let objs = vec![5];
        assert_eq!(
            validate_adjunction_laws(&adj, &cat, &cat, &objs, &objs),
            Err(AdjunctionViolation::Triangle1Failed)
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_adjunction.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_adjunction.rs bytes=3914 sha256=ba98e9c2b6db803a5cd7750efdcf7f93668eceaaa1b2be6d52c64c0e86d3d255
// Validation: Adjunction — validates trait Adjunction triangle identities.

use crate::obstruction_engine::algebra::category_theory::adjunction::Adjunction;
use crate::obstruction_engine::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum AdjunctionViolation {
    UnitBoundaryFailed,
    CounitBoundaryFailed,
    Triangle1Failed,
    Triangle2Failed,
}

pub fn validate_adjunction_laws<A: Adjunction>(
    adj: &A,
    cat_c: &A::C,
    cat_d: &A::D,
    objects_c: &[<A::C as Category>::Ob],
    objects_d: &[<A::D as Category>::Ob],
) -> Result<(), AdjunctionViolation> {
    objects_c.iter().try_for_each(|a| {
        adj.check_unit_boundaries(cat_c, a)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::UnitBoundaryFailed)
    })?;

    objects_d.iter().try_for_each(|b| {
        adj.check_counit_boundaries(cat_d, b)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::CounitBoundaryFailed)
    })?;

    objects_c.iter().try_for_each(|a| {
        adj.check_triangle_1(cat_d, a)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::Triangle1Failed)
    })?;

    objects_d.iter().try_for_each(|b| {
        adj.check_triangle_2(cat_c, b)
            .holds
            .then_some(())
            .ok_or(AdjunctionViolation::Triangle2Failed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};
    use crate::obstruction_engine::algebra::category_theory::adjunction::Adjunction;

    use crate::obstruction_engine::algebra::category_theory::adjunction::AlgebraicLaw;

    struct IdentityAdj;

    impl AlgebraicLaw for IdentityAdj {}

    impl Adjunction for IdentityAdj {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 { *x }
        fn left_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> { f.clone() }
        fn right_ob(&self, y: &i32) -> i32 { *y }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> { g.clone() }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> { DiscreteMor { object: *a } }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> { DiscreteMor { object: *b } }
    }

    #[test]
    fn identity_adjunction_passes_all_laws() {
        let adj = IdentityAdj;
        let cat = DiscreteCategory::<i32>::new();
        let objs = vec![0, 5, -3];
        assert!(validate_adjunction_laws(&adj, &cat, &cat, &objs, &objs).is_ok());
    }

    // ── Broken mock ──────────────────────────────────────────────

    struct BrokenAdj;

    impl AlgebraicLaw for BrokenAdj {}

    impl Adjunction for BrokenAdj {
        type C = DiscreteCategory<i32>;
        type D = DiscreteCategory<i32>;

        fn left_ob(&self, x: &i32) -> i32 { *x }
        fn left_mor(&self, _f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            DiscreteMor { object: 999 }
        }
        fn right_ob(&self, y: &i32) -> i32 { *y }
        fn right_mor(&self, g: &DiscreteMor<i32>) -> DiscreteMor<i32> { g.clone() }
        fn unit_at(&self, a: &i32) -> DiscreteMor<i32> { DiscreteMor { object: *a } }
        fn counit_at(&self, b: &i32) -> DiscreteMor<i32> { DiscreteMor { object: *b } }
    }

    #[test]
    fn broken_adjunction_fails_triangle_1() {
        let adj = BrokenAdj;
        let cat = DiscreteCategory::<i32>::new();
        let objs = vec![5];
        assert_eq!(
            validate_adjunction_laws(&adj, &cat, &cat, &objs, &objs),
            Err(AdjunctionViolation::Triangle1Failed)
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_adjunction.rs
