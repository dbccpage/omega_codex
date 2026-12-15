pub trait Lattice: Sized {
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
}

pub trait HeytingAlgebra: Lattice {
    fn top() -> Self;
    fn bot() -> Self;
    fn implies(&self, other: &Self) -> Self;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Heyting {
    Bot,
    Goo,
    Coal,
    Solid,
    Diamond,
}

impl Lattice for Heyting {
    fn meet(&self, other: &Self) -> Self {
        (*self).min(*other)
    }

    fn join(&self, other: &Self) -> Self {
        (*self).max(*other)
    }
}

impl HeytingAlgebra for Heyting {
    fn top() -> Self {
        Self::Diamond
    }

    fn bot() -> Self {
        Self::Bot
    }

    fn implies(&self, other: &Self) -> Self {
        if self <= other {
            Self::Diamond
        } else {
            *other
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // All 5 Heyting values for exhaustive checking
    const ALL: [Heyting; 5] = [
        Heyting::Bot,
        Heyting::Goo,
        Heyting::Coal,
        Heyting::Solid,
        Heyting::Diamond,
    ];

    // ── Lattice Laws (meet/join) ─────────────────────────────

    #[test]
    fn meet_idempotent() {
        ALL.iter()
            .for_each(|a| assert_eq!(a.meet(a), *a, "meet idempotent failed for {:?}", a));
    }

    #[test]
    fn meet_commutative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(a.meet(b), b.meet(a), "meet comm failed for {:?},{:?}", a, b);
            });
        });
    }

    #[test]
    fn meet_associative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                ALL.iter().for_each(|c| {
                    assert_eq!(
                        a.meet(b).meet(c),
                        a.meet(&b.meet(c)),
                        "meet assoc failed for {:?},{:?},{:?}",
                        a,
                        b,
                        c
                    );
                });
            });
        });
    }

    #[test]
    fn join_idempotent() {
        ALL.iter()
            .for_each(|a| assert_eq!(a.join(a), *a, "join idempotent failed for {:?}", a));
    }

    #[test]
    fn join_commutative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(a.join(b), b.join(a), "join comm failed for {:?},{:?}", a, b);
            });
        });
    }

    #[test]
    fn join_associative() {
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                ALL.iter().for_each(|c| {
                    assert_eq!(
                        a.join(b).join(c),
                        a.join(&b.join(c)),
                        "join assoc failed for {:?},{:?},{:?}",
                        a,
                        b,
                        c
                    );
                });
            });
        });
    }

    #[test]
    fn absorption_meet_join() {
        // a ∧ (a ∨ b) = a
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(
                    a.meet(&a.join(b)),
                    *a,
                    "absorption 1 failed for {:?},{:?}",
                    a,
                    b
                );
            });
        });
    }

    #[test]
    fn absorption_join_meet() {
        // a ∨ (a ∧ b) = a
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert_eq!(
                    a.join(&a.meet(b)),
                    *a,
                    "absorption 2 failed for {:?},{:?}",
                    a,
                    b
                );
            });
        });
    }

    // ── Heyting Algebra Laws ─────────────────────────────────

    #[test]
    fn top_is_top() {
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.meet(&Heyting::top()),
                *a,
                "top right-unit failed for {:?}",
                a
            );
            assert_eq!(
                a.join(&Heyting::top()),
                Heyting::top(),
                "top absorbs join for {:?}",
                a
            );
        });
    }

    #[test]
    fn bot_is_bot() {
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.join(&Heyting::bot()),
                *a,
                "bot right-unit failed for {:?}",
                a
            );
            assert_eq!(
                a.meet(&Heyting::bot()),
                Heyting::bot(),
                "bot absorbs meet for {:?}",
                a
            );
        });
    }

    #[test]
    fn heyting_adjunction_order() {
        // a ∧ c ≤ b  iff  c ≤ (a ⇒ b)
        // We check the forward direction: a ∧ (a ⇒ b) ≤ b
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                let imp = a.implies(b);
                let lhs = a.meet(&imp);
                assert!(
                    lhs <= *b,
                    "adjunction failed: {:?} ∧ ({:?} ⇒ {:?}) = {:?} > {:?}",
                    a,
                    a,
                    b,
                    lhs,
                    b
                );
            });
        });
    }

    #[test]
    fn heyting_modus_ponens() {
        // a ∧ (a ⇒ b) ≤ b
        ALL.iter().for_each(|a| {
            ALL.iter().for_each(|b| {
                assert!(a.meet(&a.implies(b)) <= *b);
            });
        });
    }

    #[test]
    fn heyting_self_implies_is_top() {
        // a ⇒ a = ⊤
        ALL.iter().for_each(|a| {
            assert_eq!(
                a.implies(a),
                Heyting::Diamond,
                "a ⇒ a should be ⊤ for {:?}",
                a
            );
        });
    }
}
