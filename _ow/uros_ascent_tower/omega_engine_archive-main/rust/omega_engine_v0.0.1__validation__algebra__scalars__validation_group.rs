// Validation: Group laws â€” scalars/group.rs
//
// Validates law witnesses for any type implementing Group.

use crate::algebra::scalars::group::Group;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum GroupViolation<G: std::fmt::Debug> {
    RightIdentityFailed { a: G, got: G },
    LeftIdentityFailed { a: G, got: G },
    AssociativityFailed { a: G, b: G, c: G, lhs: G, rhs: G },
    RightInverseFailed { a: G, got: G },
    LeftInverseFailed { a: G, got: G },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validate all Group laws for a given set of witness elements.
pub fn validate_group_laws<G: Group + std::fmt::Debug>(
    witnesses: &[G],
) -> Result<(), GroupViolation<G>> {
    let id = G::identity();

    witnesses.iter().try_for_each(|a| {
        // G1: Right identity
        let ar = a.op(&id);
        (ar == *a)
            .then_some(())
            .ok_or_else(|| GroupViolation::RightIdentityFailed {
                a: a.clone(),
                got: ar.clone(),
            })?;

        // G2: Left identity
        let la = id.op(a);
        (la == *a)
            .then_some(())
            .ok_or_else(|| GroupViolation::LeftIdentityFailed {
                a: a.clone(),
                got: la.clone(),
            })?;

        // G4: Right inverse
        let ar_inv = a.op(&a.inv());
        (ar_inv == id)
            .then_some(())
            .ok_or_else(|| GroupViolation::RightInverseFailed {
                a: a.clone(),
                got: ar_inv.clone(),
            })?;

        // G5: Left inverse
        let la_inv = a.inv().op(a);
        (la_inv == id)
            .then_some(())
            .ok_or_else(|| GroupViolation::LeftInverseFailed {
                a: a.clone(),
                got: la_inv.clone(),
            })?;

        Ok(())
    })?;

    // Triple laws: associativity
    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            witnesses.iter().try_for_each(|c| {
                // G3: Associativity
                let lhs = a.op(b).op(c);
                let rhs = a.op(&b.op(c));
                (lhs == rhs)
                    .then_some(())
                    .ok_or_else(|| GroupViolation::AssociativityFailed {
                        a: a.clone(),
                        b: b.clone(),
                        c: c.clone(),
                        lhs: lhs.clone(),
                        rhs: rhs.clone(),
                    })?;
                Ok(())
            })
        })
    })
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::scalars::primitive_zn::Zn;

    #[test]
    fn zn_group_laws_hold() {
        let witnesses = vec![
            Zn::<5>::new(0),
            Zn::<5>::new(1),
            Zn::<5>::new(2),
            Zn::<5>::new(3),
            Zn::<5>::new(4),
        ];
        validate_group_laws(&witnesses).expect("Zn<5> must satisfy exact group laws");
    }

    // â”€â”€ Broken mock negative-path tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenGroup(u32);

    impl Group for BrokenGroup {
        fn identity() -> Self {
            BrokenGroup(0)
        }
        fn op(&self, other: &Self) -> Self {
            BrokenGroup(self.0 + other.0)
        }
        fn inv(&self) -> Self {
            BrokenGroup(self.0)
        } // broken: inv is identity, not negation
    }

    #[test]
    fn broken_group_fails_inverse() {
        let witnesses = vec![BrokenGroup(1), BrokenGroup(2)];
        let res = validate_group_laws(&witnesses);
        assert!(matches!(
            res,
            Err(GroupViolation::RightInverseFailed { .. })
        ));
    }
}
