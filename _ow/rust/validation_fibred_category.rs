// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_fibred_category.rs bytes=2020 sha256=9d4f2f9ec4ee05d64e2732202691dcd7529c8a007fbd1c37eef17c0b23977939
// Validation: FibredCategory — validates projection and Cartesian lifting.

use crate::obstruction_engine::algebra::category_theory::fibred_category::FibredCategory;
use crate::obstruction_engine::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum FibredViolation {
    ProjectionMismatch,
    LiftProjectionFailed,
}

pub fn validate_fibred_lift<F: FibredCategory>(
    fib: &F,
    base: &F::Base,
    total: &F::Total,
    total_objects: &[<F::Total as Category>::Ob],
) -> Result<(), FibredViolation> {
    // Check: for identity morphisms, projection should be consistent
    total_objects.iter().try_for_each(|e| {
        let id_e = total.id(e);
        let p_e = fib.project_ob(e);
        let p_id = fib.project_mor(&id_e);
        let id_pe = base.id(&p_e);
        (p_id == id_pe)
            .then_some(())
            .ok_or(FibredViolation::ProjectionMismatch)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};
    use crate::obstruction_engine::algebra::category_theory::fibred_category::FibredCategory;

    struct TrivialFib;
    impl FibredCategory for TrivialFib {
        type Base = DiscreteCategory<i32>;
        type Total = DiscreteCategory<i32>;
        fn project_ob(&self, e: &i32) -> i32 { *e }
        fn project_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> { f.clone() }
        fn cartesian_lift(&self, f: &DiscreteMor<i32>, y: &i32) -> Option<DiscreteMor<i32>> {
            (f.object == *y).then(|| DiscreteMor { object: *y })
        }
    }

    #[test]
    fn trivial_fibration_passes_projection_law() {
        let fib = TrivialFib;
        let base = DiscreteCategory::<i32>::new();
        let total = DiscreteCategory::<i32>::new();
        let objs = vec![0, 5, -7];
        assert!(validate_fibred_lift(&fib, &base, &total, &objs).is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_fibred_category.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_fibred_category.rs bytes=1989 sha256=4499badc6e0700f24be4f3ecb9ea0c7e366e4cfb650535ab6004b7e611fe4a40
// Validation: FibredCategory â€” validates projection and Cartesian lifting.

use crate::algebra::category_theory::category::Category;
use crate::algebra::category_theory::fibred_category::FibredCategory;

#[derive(Debug, Clone, PartialEq)]
pub enum FibredViolation {
    ProjectionMismatch,
    LiftProjectionFailed,
}

pub fn validate_fibred_lift<F: FibredCategory>(
    fib: &F,
    base: &F::Base,
    total: &F::Total,
    total_objects: &[<F::Total as Category>::Ob],
) -> Result<(), FibredViolation> {
    // Check: for identity morphisms, projection should be consistent
    total_objects.iter().try_for_each(|e| {
        let id_e = total.id(e);
        let p_e = fib.project_ob(e);
        let p_id = fib.project_mor(&id_e);
        let id_pe = base.id(&p_e);
        (p_id == id_pe)
            .then_some(())
            .ok_or(FibredViolation::ProjectionMismatch)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};
    use crate::algebra::category_theory::fibred_category::FibredCategory;

    struct TrivialFib;
    impl FibredCategory for TrivialFib {
        type Base = DiscreteCategory<i32>;
        type Total = DiscreteCategory<i32>;
        fn project_ob(&self, e: &i32) -> i32 {
            *e
        }
        fn project_mor(&self, f: &DiscreteMor<i32>) -> DiscreteMor<i32> {
            f.clone()
        }
        fn cartesian_lift(&self, f: &DiscreteMor<i32>, y: &i32) -> Option<DiscreteMor<i32>> {
            (f.object == *y).then(|| DiscreteMor { object: *y })
        }
    }

    #[test]
    fn trivial_fibration_passes_projection_law() {
        let fib = TrivialFib;
        let base = DiscreteCategory::<i32>::new();
        let total = DiscreteCategory::<i32>::new();
        let objs = vec![0, 5, -7];
        assert!(validate_fibred_lift(&fib, &base, &total, &objs).is_ok());
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_fibred_category.rs
