// Validation: MonoidalCategory â€” validates unitor and symmetry laws.

use crate::algebra::category_theory::category::Category;
use crate::algebra::category_theory::monoidal::{MonoidalCategory, SymmetricMonoidal};

#[derive(Debug, Clone, PartialEq)]
pub enum MonoidalViolation {
    LeftUnitorBoundaryFailed,
    RightUnitorBoundaryFailed,
    AssociatorBoundaryFailed,
    SymmetryFailed,
}

pub fn validate_monoidal_laws<C: SymmetricMonoidal>(
    cat: &C,
    objects: &[C::Ob],
) -> Result<(), MonoidalViolation> {
    let unit = cat.unit_ob();

    objects.iter().try_for_each(|a| {
        let lu = cat.left_unitor(a);
        let expected_src = cat.tensor_ob(&unit, a);
        (cat.src(&lu) == expected_src && cat.tgt(&lu) == *a)
            .then_some(())
            .ok_or(MonoidalViolation::LeftUnitorBoundaryFailed)
    })?;

    objects.iter().try_for_each(|a| {
        let ru = cat.right_unitor(a);
        let expected_src = cat.tensor_ob(a, &unit);
        (cat.src(&ru) == expected_src && cat.tgt(&ru) == *a)
            .then_some(())
            .ok_or(MonoidalViolation::RightUnitorBoundaryFailed)
    })?;

    objects.iter().try_for_each(|a| {
        objects.iter().try_for_each(|b| {
            cat.check_symmetry(a, b)
                .then_some(())
                .ok_or(MonoidalViolation::SymmetryFailed)
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::category_theory::category::Category;
    use crate::algebra::category_theory::monoidal::{
        BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
    };

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct SOb(usize);

    #[derive(Clone, Debug, PartialEq, Eq)]
    struct SMor {
        src: usize,
        tgt: usize,
    }

    struct SetMon;

    impl Category for SetMon {
        type Ob = SOb;
        type Mor = SMor;
        fn id(&self, x: &SOb) -> SMor {
            SMor { src: x.0, tgt: x.0 }
        }
        fn src(&self, f: &SMor) -> SOb {
            SOb(f.src)
        }
        fn tgt(&self, f: &SMor) -> SOb {
            SOb(f.tgt)
        }
        fn compose(&self, f: &SMor, g: &SMor) -> Option<SMor> {
            (f.tgt == g.src).then(|| SMor {
                src: f.src,
                tgt: g.tgt,
            })
        }
    }

    impl MonoidalCategory for SetMon {
        fn tensor_ob(&self, a: &SOb, b: &SOb) -> SOb {
            SOb(a.0 * b.0)
        }
        fn tensor_mor(&self, f: &SMor, g: &SMor) -> SMor {
            SMor {
                src: f.src * g.src,
                tgt: f.tgt * g.tgt,
            }
        }
        fn unit_ob(&self) -> SOb {
            SOb(1)
        }
        fn associator(&self, a: &SOb, b: &SOb, c: &SOb) -> SMor {
            SMor {
                src: (a.0 * b.0) * c.0,
                tgt: a.0 * (b.0 * c.0),
            }
        }
        fn left_unitor(&self, a: &SOb) -> SMor {
            SMor {
                src: 1 * a.0,
                tgt: a.0,
            }
        }
        fn right_unitor(&self, a: &SOb) -> SMor {
            SMor {
                src: a.0 * 1,
                tgt: a.0,
            }
        }
    }

    impl BraidedMonoidal for SetMon {
        fn braiding(&self, a: &SOb, b: &SOb) -> SMor {
            SMor {
                src: a.0 * b.0,
                tgt: b.0 * a.0,
            }
        }
    }

    impl SymmetricMonoidal for SetMon {}

    #[test]
    fn set_monoidal_passes_all_laws() {
        let cat = SetMon;
        let objs = vec![SOb(1), SOb(2), SOb(3), SOb(5)];
        assert!(validate_monoidal_laws(&cat, &objs).is_ok());
    }
}
