// --- begin source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_category.rs bytes=3042 sha256=5494ed7a45fdc412f1fdd8ec8d16027725f35e898bcb5c7f01a2db51030e1143
// Validation: Category â€” validates trait Category laws.

use crate::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum CategoryViolation {
    LeftIdentityFailed,
    RightIdentityFailed,
    AssociativityFailed,
    IdBoundaryFailed,
}

pub fn validate_category_laws<C: Category>(
    cat: &C,
    objects: &[C::Ob],
    morphisms: &[C::Mor],
) -> Result<(), CategoryViolation> {
    // id boundaries
    objects.iter().try_for_each(|x| {
        cat.check_id_boundaries(x)
            .then_some(())
            .ok_or(CategoryViolation::IdBoundaryFailed)
    })?;

    // left identity
    morphisms.iter().try_for_each(|f| {
        cat.check_left_identity(f)
            .then_some(())
            .ok_or(CategoryViolation::LeftIdentityFailed)
    })?;

    // right identity
    morphisms.iter().try_for_each(|f| {
        cat.check_right_identity(f)
            .then_some(())
            .ok_or(CategoryViolation::RightIdentityFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};

    #[test]
    fn discrete_category_passes_all_laws() {
        let cat = DiscreteCategory::<i32>::new();
        let objects = vec![0, 1, 42, -7];
        let morphisms: Vec<DiscreteMor<i32>> = objects.iter().map(|&o| cat.id(&o)).collect();
        assert!(validate_category_laws(&cat, &objects, &morphisms).is_ok());
    }

    // â”€â”€ Broken mock â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    struct BrokenIdentityCategory;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct BrokenMor {
        object: i32,
        broken: bool,
    }

    impl Category for BrokenIdentityCategory {
        type Ob = i32;
        type Mor = BrokenMor;

        fn id(&self, x: &i32) -> BrokenMor {
            // Broken: id has wrong src
            BrokenMor {
                object: x + 1,
                broken: true,
            }
        }
        fn src(&self, f: &BrokenMor) -> i32 {
            f.object
        }
        fn tgt(&self, f: &BrokenMor) -> i32 {
            f.object
        }
        fn compose(&self, f: &BrokenMor, g: &BrokenMor) -> Option<BrokenMor> {
            (f.object == g.object).then(|| f.clone())
        }
    }

    #[test]
    fn broken_identity_fails_id_boundary() {
        let cat = BrokenIdentityCategory;
        let objects = vec![5];
        let morphisms = vec![];
        assert_eq!(
            validate_category_laws(&cat, &objects, &morphisms),
            Err(CategoryViolation::IdBoundaryFailed)
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__category_theory__validation_category.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_category.rs bytes=2721 sha256=4567ca1ef9e482adc63843ed3a9813c30f015598c5ca1f0875e324736b2c5e02
// Validation: Category — validates trait Category laws.

use crate::obstruction_engine::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum CategoryViolation {
    LeftIdentityFailed,
    RightIdentityFailed,
    AssociativityFailed,
    IdBoundaryFailed,
}

pub fn validate_category_laws<C: Category>(
    cat: &C,
    objects: &[C::Ob],
    morphisms: &[C::Mor],
) -> Result<(), CategoryViolation> {
    // id boundaries
    objects.iter().try_for_each(|x| {
        cat.check_id_boundaries(x)
            .then_some(())
            .ok_or(CategoryViolation::IdBoundaryFailed)
    })?;

    // left identity
    morphisms.iter().try_for_each(|f| {
        cat.check_left_identity(f)
            .then_some(())
            .ok_or(CategoryViolation::LeftIdentityFailed)
    })?;

    // right identity
    morphisms.iter().try_for_each(|f| {
        cat.check_right_identity(f)
            .then_some(())
            .ok_or(CategoryViolation::RightIdentityFailed)
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::category::{DiscreteCategory, DiscreteMor};

    #[test]
    fn discrete_category_passes_all_laws() {
        let cat = DiscreteCategory::<i32>::new();
        let objects = vec![0, 1, 42, -7];
        let morphisms: Vec<DiscreteMor<i32>> = objects.iter().map(|&o| cat.id(&o)).collect();
        assert!(validate_category_laws(&cat, &objects, &morphisms).is_ok());
    }

    // ── Broken mock ──────────────────────────────────────────────

    struct BrokenIdentityCategory;

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct BrokenMor { object: i32, broken: bool }

    impl Category for BrokenIdentityCategory {
        type Ob = i32;
        type Mor = BrokenMor;

        fn id(&self, x: &i32) -> BrokenMor {
            // Broken: id has wrong src
            BrokenMor { object: x + 1, broken: true }
        }
        fn src(&self, f: &BrokenMor) -> i32 { f.object }
        fn tgt(&self, f: &BrokenMor) -> i32 { f.object }
        fn compose(&self, f: &BrokenMor, g: &BrokenMor) -> Option<BrokenMor> {
            (f.object == g.object).then(|| f.clone())
        }
    }

    #[test]
    fn broken_identity_fails_id_boundary() {
        let cat = BrokenIdentityCategory;
        let objects = vec![5];
        let morphisms = vec![];
        assert_eq!(
            validate_category_laws(&cat, &objects, &morphisms),
            Err(CategoryViolation::IdBoundaryFailed)
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__category_theory__validation_category.rs
