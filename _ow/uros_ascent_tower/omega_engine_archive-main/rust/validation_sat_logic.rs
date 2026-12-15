// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_sat_logic.rs bytes=10664 sha256=61395b3c7e4053eebb1bcb7b126c3c14d8c1b21a404f130b93ef43187e2a3e5a
// Validation: Boolean Algebra laws â€” scalars/sat_logic.rs
//
// Validates bounded exhaustive elements for Lattice and BooleanAlgebra traits.

use crate::algebra::scalars::sat_logic::{BooleanAlgebra, BoundedLattice, Lattice};

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum SatLogicViolation<L: std::fmt::Debug> {
    IdempotencyFailed {
        element: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    CommutativityFailed {
        a: L,
        b: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    AssociativityFailed {
        a: L,
        b: L,
        c: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    AbsorptionFailed {
        a: L,
        b: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    IdentityFailed {
        a: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    AnnihilatorFailed {
        a: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    ComplementationFailed {
        a: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    DistributivityFailed {
        a: L,
        b: L,
        c: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
    DeMorganFailed {
        a: L,
        b: L,
        op: &'static str,
        lhs: L,
        rhs: L,
    },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_lattice_laws<L: Lattice + std::fmt::Debug + Clone>(
    elements: &[L],
) -> Result<(), SatLogicViolation<L>> {
    for a in elements {
        if a.meet(a) != *a {
            return Err(SatLogicViolation::IdempotencyFailed {
                element: a.clone(),
                op: "meet",
                lhs: a.meet(a),
                rhs: a.clone(),
            });
        }
        if a.join(a) != *a {
            return Err(SatLogicViolation::IdempotencyFailed {
                element: a.clone(),
                op: "join",
                lhs: a.join(a),
                rhs: a.clone(),
            });
        }

        for b in elements {
            if a.meet(b) != b.meet(a) {
                return Err(SatLogicViolation::CommutativityFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "meet",
                    lhs: a.meet(b),
                    rhs: b.meet(a),
                });
            }
            if a.join(b) != b.join(a) {
                return Err(SatLogicViolation::CommutativityFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "join",
                    lhs: a.join(b),
                    rhs: b.join(a),
                });
            }

            if a.meet(&a.join(b)) != *a {
                return Err(SatLogicViolation::AbsorptionFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "meet",
                    lhs: a.meet(&a.join(b)),
                    rhs: a.clone(),
                });
            }
            if a.join(&a.meet(b)) != *a {
                return Err(SatLogicViolation::AbsorptionFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "join",
                    lhs: a.join(&a.meet(b)),
                    rhs: a.clone(),
                });
            }

            for c in elements {
                if a.meet(&b.meet(c)) != a.meet(b).meet(c) {
                    return Err(SatLogicViolation::AssociativityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        op: "meet",
                        lhs: a.meet(&b.meet(c)),
                        rhs: a.meet(b).meet(c),
                    });
                }
                if a.join(&b.join(c)) != a.join(b).join(c) {
                    return Err(SatLogicViolation::AssociativityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        op: "join",
                        lhs: a.join(&b.join(c)),
                        rhs: a.join(b).join(c),
                    });
                }
            }
        }
    }
    Ok(())
}

pub fn validate_boolean_algebra_laws<L: BooleanAlgebra + std::fmt::Debug + Clone>(
    elements: &[L],
) -> Result<(), SatLogicViolation<L>> {
    validate_lattice_laws(elements)?;

    let top = L::top();
    let bot = L::bottom();

    for a in elements {
        if a.meet(&top) != *a {
            return Err(SatLogicViolation::IdentityFailed {
                a: a.clone(),
                op: "meet",
                lhs: a.meet(&top),
                rhs: a.clone(),
            });
        }
        if a.join(&bot) != *a {
            return Err(SatLogicViolation::IdentityFailed {
                a: a.clone(),
                op: "join",
                lhs: a.join(&bot),
                rhs: a.clone(),
            });
        }

        if a.meet(&bot) != bot {
            return Err(SatLogicViolation::AnnihilatorFailed {
                a: a.clone(),
                op: "meet",
                lhs: a.meet(&bot),
                rhs: bot.clone(),
            });
        }
        if a.join(&top) != top {
            return Err(SatLogicViolation::AnnihilatorFailed {
                a: a.clone(),
                op: "join",
                lhs: a.join(&top),
                rhs: top.clone(),
            });
        }

        if a.meet(&a.not()) != bot {
            return Err(SatLogicViolation::ComplementationFailed {
                a: a.clone(),
                op: "meet",
                lhs: a.meet(&a.not()),
                rhs: bot.clone(),
            });
        }
        if a.join(&a.not()) != top {
            return Err(SatLogicViolation::ComplementationFailed {
                a: a.clone(),
                op: "join",
                lhs: a.join(&a.not()),
                rhs: top.clone(),
            });
        }

        for b in elements {
            let dm_meet_lhs = a.meet(b).not();
            let dm_meet_rhs = a.not().join(&b.not());
            if dm_meet_lhs != dm_meet_rhs {
                return Err(SatLogicViolation::DeMorganFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "meet",
                    lhs: dm_meet_lhs,
                    rhs: dm_meet_rhs,
                });
            }

            let dm_join_lhs = a.join(b).not();
            let dm_join_rhs = a.not().meet(&b.not());
            if dm_join_lhs != dm_join_rhs {
                return Err(SatLogicViolation::DeMorganFailed {
                    a: a.clone(),
                    b: b.clone(),
                    op: "join",
                    lhs: dm_join_lhs,
                    rhs: dm_join_rhs,
                });
            }

            for c in elements {
                let dist_meet_lhs = a.meet(&b.join(c));
                let dist_meet_rhs = a.meet(b).join(&a.meet(c));
                if dist_meet_lhs != dist_meet_rhs {
                    return Err(SatLogicViolation::DistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        op: "meet",
                        lhs: dist_meet_lhs,
                        rhs: dist_meet_rhs,
                    });
                }

                let dist_join_lhs = a.join(&b.meet(c));
                let dist_join_rhs = a.join(b).meet(&a.join(c));
                if dist_join_lhs != dist_join_rhs {
                    return Err(SatLogicViolation::DistributivityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        op: "join",
                        lhs: dist_join_lhs,
                        rhs: dist_join_rhs,
                    });
                }
            }
        }
    }
    Ok(())
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bool_primitive_laws_hold() {
        let elements = vec![true, false];
        validate_boolean_algebra_laws(&elements)
            .expect("primitive bool must satisfy boolean algebra laws");
    }

    #[test]
    fn empty_elements_slice_validates_vacuously() {
        let elements: Vec<bool> = vec![];
        validate_boolean_algebra_laws(&elements).expect("empty slices validate vacuously");
    }

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenBool(bool);

    impl Lattice for BrokenBool {
        fn meet(&self, _other: &Self) -> Self {
            self.clone()
        } // breaks commutativity
        fn join(&self, _other: &Self) -> Self {
            self.clone()
        }
    }

    // Just testing that the framework correctly catches structural failures.
    #[test]
    fn lattice_commutativity_fails() {
        let elements = vec![BrokenBool(true), BrokenBool(false)];
        let res = validate_lattice_laws(&elements);
        assert!(matches!(
            res,
            Err(SatLogicViolation::CommutativityFailed { .. })
        ));
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_sat_logic.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_sat_logic.rs bytes=7330 sha256=2b3ae6dd2abced8cfd4f0d989edb6d96ab390fcf82dcfcb4edae8fa7243e025e
// Validation: Boolean Algebra laws — scalars/sat_logic.rs
//
// Validates bounded exhaustive elements for Lattice and BooleanAlgebra traits.

use crate::obstruction_engine::algebra::scalars::sat_logic::{Lattice, BoundedLattice, BooleanAlgebra};

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum SatLogicViolation<L: std::fmt::Debug> {
    IdempotencyFailed { element: L, op: &'static str, lhs: L, rhs: L },
    CommutativityFailed { a: L, b: L, op: &'static str, lhs: L, rhs: L },
    AssociativityFailed { a: L, b: L, c: L, op: &'static str, lhs: L, rhs: L },
    AbsorptionFailed { a: L, b: L, op: &'static str, lhs: L, rhs: L },
    IdentityFailed { a: L, op: &'static str, lhs: L, rhs: L },
    AnnihilatorFailed { a: L, op: &'static str, lhs: L, rhs: L },
    ComplementationFailed { a: L, op: &'static str, lhs: L, rhs: L },
    DistributivityFailed { a: L, b: L, c: L, op: &'static str, lhs: L, rhs: L },
    DeMorganFailed { a: L, b: L, op: &'static str, lhs: L, rhs: L },
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_lattice_laws<L: Lattice + std::fmt::Debug + Clone>(
    elements: &[L],
) -> Result<(), SatLogicViolation<L>> {
    for a in elements {
        if a.meet(a) != *a {
            return Err(SatLogicViolation::IdempotencyFailed { element: a.clone(), op: "meet", lhs: a.meet(a), rhs: a.clone() });
        }
        if a.join(a) != *a {
            return Err(SatLogicViolation::IdempotencyFailed { element: a.clone(), op: "join", lhs: a.join(a), rhs: a.clone() });
        }

        for b in elements {
            if a.meet(b) != b.meet(a) {
                return Err(SatLogicViolation::CommutativityFailed { a: a.clone(), b: b.clone(), op: "meet", lhs: a.meet(b), rhs: b.meet(a) });
            }
            if a.join(b) != b.join(a) {
                return Err(SatLogicViolation::CommutativityFailed { a: a.clone(), b: b.clone(), op: "join", lhs: a.join(b), rhs: b.join(a) });
            }

            if a.meet(&a.join(b)) != *a {
                return Err(SatLogicViolation::AbsorptionFailed { a: a.clone(), b: b.clone(), op: "meet", lhs: a.meet(&a.join(b)), rhs: a.clone() });
            }
            if a.join(&a.meet(b)) != *a {
                return Err(SatLogicViolation::AbsorptionFailed { a: a.clone(), b: b.clone(), op: "join", lhs: a.join(&a.meet(b)), rhs: a.clone() });
            }

            for c in elements {
                if a.meet(&b.meet(c)) != a.meet(b).meet(c) {
                    return Err(SatLogicViolation::AssociativityFailed { a: a.clone(), b: b.clone(), c: c.clone(), op: "meet", lhs: a.meet(&b.meet(c)), rhs: a.meet(b).meet(c) });
                }
                if a.join(&b.join(c)) != a.join(b).join(c) {
                    return Err(SatLogicViolation::AssociativityFailed { a: a.clone(), b: b.clone(), c: c.clone(), op: "join", lhs: a.join(&b.join(c)), rhs: a.join(b).join(c) });
                }
            }
        }
    }
    Ok(())
}

pub fn validate_boolean_algebra_laws<L: BooleanAlgebra + std::fmt::Debug + Clone>(
    elements: &[L],
) -> Result<(), SatLogicViolation<L>> {
    validate_lattice_laws(elements)?;

    let top = L::top();
    let bot = L::bottom();

    for a in elements {
        if a.meet(&top) != *a {
            return Err(SatLogicViolation::IdentityFailed { a: a.clone(), op: "meet", lhs: a.meet(&top), rhs: a.clone() });
        }
        if a.join(&bot) != *a {
            return Err(SatLogicViolation::IdentityFailed { a: a.clone(), op: "join", lhs: a.join(&bot), rhs: a.clone() });
        }

        if a.meet(&bot) != bot {
            return Err(SatLogicViolation::AnnihilatorFailed { a: a.clone(), op: "meet", lhs: a.meet(&bot), rhs: bot.clone() });
        }
        if a.join(&top) != top {
            return Err(SatLogicViolation::AnnihilatorFailed { a: a.clone(), op: "join", lhs: a.join(&top), rhs: top.clone() });
        }

        if a.meet(&a.not()) != bot {
            return Err(SatLogicViolation::ComplementationFailed { a: a.clone(), op: "meet", lhs: a.meet(&a.not()), rhs: bot.clone() });
        }
        if a.join(&a.not()) != top {
            return Err(SatLogicViolation::ComplementationFailed { a: a.clone(), op: "join", lhs: a.join(&a.not()), rhs: top.clone() });
        }

        for b in elements {
            let dm_meet_lhs = a.meet(b).not();
            let dm_meet_rhs = a.not().join(&b.not());
            if dm_meet_lhs != dm_meet_rhs {
                return Err(SatLogicViolation::DeMorganFailed { a: a.clone(), b: b.clone(), op: "meet", lhs: dm_meet_lhs, rhs: dm_meet_rhs });
            }

            let dm_join_lhs = a.join(b).not();
            let dm_join_rhs = a.not().meet(&b.not());
            if dm_join_lhs != dm_join_rhs {
                return Err(SatLogicViolation::DeMorganFailed { a: a.clone(), b: b.clone(), op: "join", lhs: dm_join_lhs, rhs: dm_join_rhs });
            }

            for c in elements {
                let dist_meet_lhs = a.meet(&b.join(c));
                let dist_meet_rhs = a.meet(b).join(&a.meet(c));
                if dist_meet_lhs != dist_meet_rhs {
                    return Err(SatLogicViolation::DistributivityFailed { a: a.clone(), b: b.clone(), c: c.clone(), op: "meet", lhs: dist_meet_lhs, rhs: dist_meet_rhs });
                }

                let dist_join_lhs = a.join(&b.meet(c));
                let dist_join_rhs = a.join(b).meet(&a.join(c));
                if dist_join_lhs != dist_join_rhs {
                    return Err(SatLogicViolation::DistributivityFailed { a: a.clone(), b: b.clone(), c: c.clone(), op: "join", lhs: dist_join_lhs, rhs: dist_join_rhs });
                }
            }
        }
    }
    Ok(())
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bool_primitive_laws_hold() {
        let elements = vec![true, false];
        validate_boolean_algebra_laws(&elements).expect("primitive bool must satisfy boolean algebra laws");
    }

    #[test]
    fn empty_elements_slice_validates_vacuously() {
        let elements: Vec<bool> = vec![];
        validate_boolean_algebra_laws(&elements).expect("empty slices validate vacuously");
    }

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenBool(bool);

    impl Lattice for BrokenBool {
        fn meet(&self, _other: &Self) -> Self { self.clone() } // breaks commutativity
        fn join(&self, _other: &Self) -> Self { self.clone() }
    }
    
    // Just testing that the framework correctly catches structural failures.
    #[test]
    fn lattice_commutativity_fails() {
        let elements = vec![BrokenBool(true), BrokenBool(false)];
        let res = validate_lattice_laws(&elements);
        assert!(matches!(res, Err(SatLogicViolation::CommutativityFailed { .. })));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_sat_logic.rs
