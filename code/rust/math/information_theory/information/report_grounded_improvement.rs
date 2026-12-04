//! DER-154. Report-grounded strict improvement: collision, the finite-carrier bound and
//! the charged horizon.
//!
//! Lean module mirrored: `ReportGroundedImprovement`
//! (`fm/lean/Math/Order/ReportGroundedImprovement.lean`): `Grounded`, `chain_dominates`,
//! `report_collision`, `finite_carrier_bound`, `capReport`, `capDom`, `capDom_grounded`,
//! `capDom_irrefl`, `capDom_trans`, `finite_carrier_bound_sharp`, `budget_horizon`,
//! `charged_horizon`, `charged_horizon_sharp`, `carrier_binding_instance`,
//! `budget_binding_instance`, `grounding_necessary`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module reconstructs
//! CW@15df75f8c153e30a7f5902447fef7e310ed10b2d; nothing is ported from a Rust tree.
//!
//! Bounds (task, comparison class, cost measure). Task: keep improving strictly.
//! Comparison class: trajectories under a dominance `gt` that is irreflexive, transitive
//! and grounded in a report with values below `n` (and, for the charged form, whose every
//! improvement strictly lowers a natural-number budget starting at `B0`). Cost measure:
//! the number of consecutive improving steps from step 0. The count is below `n`, and
//! below `min n (B0 + 1)` when charged; both are attained by the capped report dominance.
//!
//! A mechanised mirror on small carriers, not a proof.

/// Lean `capReport m x = min x m`.
pub fn cap_report(m: usize, x: usize) -> usize {
    x.min(m)
}

/// Lean `capDom m a b`: `a` dominates `b` when its capped report is larger.
pub fn cap_dom(m: usize, a: usize, b: usize) -> bool {
    cap_report(m, b) < cap_report(m, a)
}

/// Lean `Grounded report gt` on the states `0..states`.
pub fn grounded(states: usize, report: &dyn Fn(usize) -> usize, gt: &dyn Fn(usize, usize) -> bool) -> bool {
    (0..states).all(|a| {
        (0..states).all(|a2| {
            report(a) != report(a2)
                || (0..states).all(|b| {
                    (0..states).all(|b2| report(b) != report(b2) || !gt(a, b) || gt(a2, b2))
                })
        })
    })
}

/// The number of consecutive improving steps from step 0 along `f`, looking at most
/// `limit` steps ahead.
pub fn improving_prefix(gt: &dyn Fn(usize, usize) -> bool, f: &dyn Fn(usize) -> usize, limit: usize) -> usize {
    (0..limit).take_while(|&k| gt(f(k + 1), f(k))).count()
}

/// The longest run of improving steps over every trajectory in the states `0..states`,
/// capped at `cap` steps (so a relation that improves forever returns `cap`).
pub fn longest_improving_run(states: usize, gt: &dyn Fn(usize, usize) -> bool, cap: usize) -> usize {
    fn go(states: usize, gt: &dyn Fn(usize, usize) -> bool, last: usize, left: usize) -> usize {
        if left == 0 {
            return 0;
        }
        (0..states)
            .filter(|&nx| gt(nx, last))
            .map(|nx| 1 + go(states, gt, nx, left - 1))
            .max()
            .unwrap_or(0)
    }
    (0..states).map(|s| go(states, gt, s, cap)).max().unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cap_dominance_laws() {
        // capDom_grounded, capDom_irrefl, capDom_trans for m <= 4 on states 0..8.
        for m in 0..=4usize {
            let gt = |a: usize, b: usize| cap_dom(m, a, b);
            assert!(grounded(8, &|s| cap_report(m, s), &gt));
            for a in 0..8 {
                assert!(!gt(a, a));
                for b in 0..8 {
                    for c in 0..8 {
                        assert!(!(gt(a, b) && gt(b, c)) || gt(a, c));
                    }
                }
            }
        }
    }

    #[test]
    fn finite_carrier_bound_exhaustive() {
        // finite_carrier_bound: for every irreflexive transitive relation on report values
        // 0..n (n <= 3) pulled back along the report s -> s mod n on 2n states, no
        // trajectory makes n improving steps; some relation makes n - 1.
        for n in 1..=3usize {
            let states = 2 * n;
            let report = |s: usize| s % n;
            let mut best = 0;
            for code in 0..1usize << (n * n) {
                let r = |a: usize, b: usize| (code >> (a * n + b)) & 1 == 1;
                let irr = (0..n).all(|a| !r(a, a));
                let trans = (0..n).all(|a| (0..n).all(|b| (0..n).all(|c| !(r(a, b) && r(b, c)) || r(a, c))));
                if !(irr && trans) {
                    continue;
                }
                let gt = |a: usize, b: usize| r(report(a), report(b));
                assert!(grounded(states, &report, &gt));
                let run = longest_improving_run(states, &gt, n + 1);
                assert!(run < n, "n={n} code={code}");
                best = best.max(run);
            }
            assert_eq!(best, n - 1);
        }
    }

    #[test]
    fn finite_carrier_bound_sharp() {
        // finite_carrier_bound_sharp: with m = n - 1 the identity trajectory improves for
        // k + 1 < n and stops at step n - 1.
        for n in 1..=8usize {
            let m = n - 1;
            assert!((0..20).all(|s| cap_report(m, s) < n));
            assert!((0..n.saturating_sub(1)).all(|k| cap_dom(m, k + 1, k)));
            assert!(!cap_dom(m, n, n - 1));
            assert_eq!(improving_prefix(&|a, b| cap_dom(m, a, b), &|k| k, 50), n - 1);
        }
    }

    #[test]
    fn charged_horizon_instances() {
        // carrier_binding_instance (n = 4, budget 10) and budget_binding_instance
        // (n = 10, budget 3): both give min n (c + 1) = 4, attained with 3 improving steps.
        // charged_horizon_sharp for all n, c <= 8 with m + 1 = min n (c + 1).
        assert_eq!(4usize.min(10 + 1), 4);
        assert_eq!(10usize.min(3 + 1), 4);
        for n in 1..=8usize {
            for c in 0..=8usize {
                let h = n.min(c + 1);
                let m = h - 1;
                assert!((0..20).all(|s| cap_report(m, s) < n));
                // every improvement strictly lowers the budget c - k
                assert!((0..20).all(|k| !cap_dom(m, k + 1, k) || c.saturating_sub(k + 1) < c.saturating_sub(k)));
                assert!((0..h.saturating_sub(1)).all(|k| cap_dom(m, k + 1, k)));
                assert_eq!(improving_prefix(&|a, b| cap_dom(m, a, b), &|k| k, 50), h - 1);
            }
        }
    }

    #[test]
    fn grounding_necessary() {
        // grounding_necessary: one report value, gt = "greater than" is irreflexive and
        // transitive, improves at every step, and is not grounded.
        let gt = |a: usize, b: usize| b < a;
        assert!(!grounded(4, &|_| 0, &gt));
        assert_eq!(improving_prefix(&gt, &|k| k, 50), 50);
    }
}
