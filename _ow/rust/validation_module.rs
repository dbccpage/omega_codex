// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_module.rs bytes=4479 sha256=2f57dd1461ac8e7ccdc7faf7a73e4d4e2c3f0751a62c4988b94de96dce13bc67
// Validation: Linear Module — validates basic Module axioms.

use crate::obstruction_engine::algebra::linear::module::Module;
use crate::obstruction_engine::algebra::scalars::ring::Ring;

#[derive(Debug, Clone, PartialEq)]
pub enum ModuleViolation {
    ZeroIdentityFailed,
    AdditiveInverseFailed,
    AdditiveAssociativityFailed,
    AdditiveCommutativityFailed,
    ScalarIdentityFailed,
    ScalarZeroAnnihilationFailed,
    ScaleDistributivityFailed,
    RingDistributivityFailed,
    ScalarAssociativityFailed,
}

pub fn validate_module_laws<R: Ring + PartialEq, M: Module<R>>(
    elements: &[M],
    scalars: &[R],
) -> Result<(), ModuleViolation> {
    let zero = M::zero_module();

    elements.iter().try_for_each(|a| {
        (a.add_mod(&zero) == *a)
            .then_some(())
            .ok_or(ModuleViolation::ZeroIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        (a.add_mod(&a.neg_mod()).is_zero_mod())
            .then_some(())
            .ok_or(ModuleViolation::AdditiveInverseFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            (a.add_mod(b) == b.add_mod(a))
                .then_some(())
                .ok_or(ModuleViolation::AdditiveCommutativityFailed)
        })
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            elements.iter().try_for_each(|c| {
                let lhs = a.add_mod(b).add_mod(c);
                let rhs = a.add_mod(&b.add_mod(c));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::AdditiveAssociativityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        (a.scale(&R::one()) == *a)
            .then_some(())
            .ok_or(ModuleViolation::ScalarIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        (a.scale(&R::zero()).is_zero_mod())
            .then_some(())
            .ok_or(ModuleViolation::ScalarZeroAnnihilationFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            scalars.iter().try_for_each(|r| {
                let lhs = a.add_mod(b).scale(r);
                let rhs = a.scale(r).add_mod(&b.scale(r));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::ScaleDistributivityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        scalars.iter().try_for_each(|r| {
            scalars.iter().try_for_each(|s| {
                let lhs = a.scale(&r.add(s));
                let rhs = a.scale(r).add_mod(&a.scale(s));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::RingDistributivityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        scalars.iter().try_for_each(|r| {
            scalars.iter().try_for_each(|s| {
                let lhs = a.scale(&r.mul(s));
                let rhs = a.scale(s).scale(r);
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::ScalarAssociativityFailed)
            })
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_module_passes_laws() {
        let elements = vec![vec![1i64, 2i64], vec![-5i64, 10i64], vec![0i64, 0i64]];
        let scalars = vec![0i64, 1i64, 2i64, -1i64];
        assert!(validate_module_laws::<i64, Vec<i64>>(&elements, &scalars).is_ok());
    }

    #[derive(Clone, PartialEq, Debug)]
    struct BrokenModule(i64);

    impl Module<i64> for BrokenModule {
        fn zero_module() -> Self {
            BrokenModule(0)
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            BrokenModule(self.0 + rhs.0 + 1)
        } // Broken
        fn neg_mod(&self) -> Self {
            BrokenModule(-self.0)
        }
        fn scale(&self, r: &i64) -> Self {
            BrokenModule(self.0 * r)
        }
    }

    #[test]
    fn broken_module_fails_zero_id() {
        let elements = vec![BrokenModule(5)];
        let scalars = vec![2];
        assert_eq!(
            validate_module_laws(&elements, &scalars),
            Err(ModuleViolation::ZeroIdentityFailed)
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_module.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__linear__validation_module.rs bytes=4444 sha256=842f1fad74a1a167eff676735fb99d449d295356f21e4c61faf73221adbef548
// Validation: Linear Module â€” validates basic Module axioms.

use crate::algebra::linear::module::Module;
use crate::algebra::scalars::ring::Ring;

#[derive(Debug, Clone, PartialEq)]
pub enum ModuleViolation {
    ZeroIdentityFailed,
    AdditiveInverseFailed,
    AdditiveAssociativityFailed,
    AdditiveCommutativityFailed,
    ScalarIdentityFailed,
    ScalarZeroAnnihilationFailed,
    ScaleDistributivityFailed,
    RingDistributivityFailed,
    ScalarAssociativityFailed,
}

pub fn validate_module_laws<R: Ring + PartialEq, M: Module<R>>(
    elements: &[M],
    scalars: &[R],
) -> Result<(), ModuleViolation> {
    let zero = M::zero_module();

    elements.iter().try_for_each(|a| {
        (a.add_mod(&zero) == *a)
            .then_some(())
            .ok_or(ModuleViolation::ZeroIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        (a.add_mod(&a.neg_mod()).is_zero_mod())
            .then_some(())
            .ok_or(ModuleViolation::AdditiveInverseFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            (a.add_mod(b) == b.add_mod(a))
                .then_some(())
                .ok_or(ModuleViolation::AdditiveCommutativityFailed)
        })
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            elements.iter().try_for_each(|c| {
                let lhs = a.add_mod(b).add_mod(c);
                let rhs = a.add_mod(&b.add_mod(c));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::AdditiveAssociativityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        (a.scale(&R::one()) == *a)
            .then_some(())
            .ok_or(ModuleViolation::ScalarIdentityFailed)
    })?;

    elements.iter().try_for_each(|a| {
        (a.scale(&R::zero()).is_zero_mod())
            .then_some(())
            .ok_or(ModuleViolation::ScalarZeroAnnihilationFailed)
    })?;

    elements.iter().try_for_each(|a| {
        elements.iter().try_for_each(|b| {
            scalars.iter().try_for_each(|r| {
                let lhs = a.add_mod(b).scale(r);
                let rhs = a.scale(r).add_mod(&b.scale(r));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::ScaleDistributivityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        scalars.iter().try_for_each(|r| {
            scalars.iter().try_for_each(|s| {
                let lhs = a.scale(&r.add(s));
                let rhs = a.scale(r).add_mod(&a.scale(s));
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::RingDistributivityFailed)
            })
        })
    })?;

    elements.iter().try_for_each(|a| {
        scalars.iter().try_for_each(|r| {
            scalars.iter().try_for_each(|s| {
                let lhs = a.scale(&r.mul(s));
                let rhs = a.scale(s).scale(r);
                (lhs == rhs)
                    .then_some(())
                    .ok_or(ModuleViolation::ScalarAssociativityFailed)
            })
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_module_passes_laws() {
        let elements = vec![vec![1i64, 2i64], vec![-5i64, 10i64], vec![0i64, 0i64]];
        let scalars = vec![0i64, 1i64, 2i64, -1i64];
        assert!(validate_module_laws::<i64, Vec<i64>>(&elements, &scalars).is_ok());
    }

    #[derive(Clone, PartialEq, Debug)]
    struct BrokenModule(i64);

    impl Module<i64> for BrokenModule {
        fn zero_module() -> Self {
            BrokenModule(0)
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            BrokenModule(self.0 + rhs.0 + 1)
        } // Broken
        fn neg_mod(&self) -> Self {
            BrokenModule(-self.0)
        }
        fn scale(&self, r: &i64) -> Self {
            BrokenModule(self.0 * r)
        }
    }

    #[test]
    fn broken_module_fails_zero_id() {
        let elements = vec![BrokenModule(5)];
        let scalars = vec![2];
        assert_eq!(
            validate_module_laws(&elements, &scalars),
            Err(ModuleViolation::ZeroIdentityFailed)
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__linear__validation_module.rs
