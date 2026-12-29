//! Exact finite arithmetic related to the existing Atlas/DAG record
//! LGGR-L-LggrVIII-optional_stopping_expectation_conservation_vs_skew.
//! Weighted rational cases extend the test domain, not the cited Lean theorem.
use lggr_derivations::{descent, q, Q};
use num_traits::Zero;

fn expectations(x: &[Q; 7], p: &Q, u: &Q, d: &Q, stops: [bool; 2]) -> (bool, Q, Q, Q) {
    lggr_derivations::stopped_tree::expectations(x, p, u, d, stops).unwrap()
}

#[test]
fn stopped_tree_applicability_conservation_and_loss_separate() {
    let half = q(1) / q(2);
    for invalid in [q(-1), q(0), q(1), q(2)] {
        assert!(lggr_derivations::stopped_tree::expectations(
            &[0, 1, -1, 2, 0, 1, -3].map(q),
            &invalid,
            &half,
            &half,
            [true, false]
        )
        .is_err());
    }
    let drift = [0, 1, 1, 1, 1, 1, 1].map(q);
    let (fair, e, _, loss) = expectations(&drift, &half, &half, &half, [true, false]);
    assert!(!fair);
    assert_eq!(e, q(1));
    assert!(loss.is_zero());
    assert_eq!(descent::evaluator_defect(fair, true, loss <= q(1)), 1);
    let fair_tree = [0, 1, -1, 2, 0, 1, -3].map(q);
    let (fair, e, h, loss) = expectations(&fair_tree, &half, &half, &half, [true, false]);
    assert!(fair);
    assert!(e.is_zero() && h.is_zero());
    assert_eq!(loss, q(3));
    assert_eq!(descent::evaluator_defect(fair, true, loss <= q(1)), -1);
    let cancel = [0, 0, 0, 1, 1, -1, -1].map(q);
    let (fair, e, h, _) = expectations(&cancel, &half, &half, &half, [false, false]);
    assert!(!fair);
    assert!(e.is_zero() && h.is_zero());
    let peak = [0, 10, -10, 30, -10, -10, -10].map(q);
    assert_eq!(
        expectations(&peak, &half, &half, &half, [false, false]).3,
        q(10)
    );
    let unreached = [0, 1, -1, 101, -99, 99, -101].map(q);
    assert_eq!(
        expectations(&unreached, &half, &half, &half, [true, true]).3,
        q(1)
    );
}

#[test]
fn stopped_tree_weighted_census_matches_four_path_enumeration() {
    // 3^3 branch weights * 3^3 base values * 4 perturbations * 4 stopping rules.
    let weights = [q(1) / q(5), q(1) / q(2), q(2) / q(3)];
    for p in &weights {
        for u in &weights {
            for d in &weights {
                for first in -1..=1 {
                    for left in -1..=1 {
                        for right in -1..=1 {
                            let up = q(first);
                            let down = -p * &up / (q(1) - p);
                            let base = [
                                q(0),
                                up.clone(),
                                down.clone(),
                                q(left),
                                (&up - u * q(left)) / (q(1) - u),
                                q(right),
                                (&down - d * q(right)) / (q(1) - d),
                            ];
                            for perturb in 0..4 {
                                let mut x = base.clone();
                                match perturb {
                                    1 => x[0] += q(1) / q(7),
                                    2 => x[3] += q(1) / q(11),
                                    3 => {
                                        x[3] += q(1);
                                        x[4] += q(1);
                                        x[5] -= p / (q(1) - p);
                                        x[6] -= p / (q(1) - p);
                                    }
                                    _ => {}
                                }
                                for mask in 0..4 {
                                    let stops = [mask & 1 != 0, mask & 2 != 0];
                                    let (fair, stopped, horizon, loss) =
                                        expectations(&x, p, u, d, stops);
                                    let (mut es, mut eh, mut maxloss) = (q(0), q(0), q(0));
                                    let mut branch_drift = [q(0), q(0)];
                                    for b in 0..2 {
                                        for child in 0..2 {
                                            let prob = if b == 0 { p.clone() } else { q(1) - p };
                                            let conditional = if b == 0 { u } else { d };
                                            let weight = prob
                                                * if child == 0 {
                                                    conditional.clone()
                                                } else {
                                                    q(1) - conditional
                                                };
                                            let leaf = &x[3 + 2 * b + child];
                                            let terminal = if stops[b] { &x[1 + b] } else { leaf };
                                            es += &weight * terminal;
                                            eh += &weight * leaf;
                                            maxloss = maxloss.max((&x[0] - terminal).max(q(0)));
                                            branch_drift[b] += weight * (leaf - &x[1 + b]);
                                        }
                                    }
                                    assert_eq!(
                                        (stopped.clone(), horizon.clone(), loss),
                                        (es, eh, maxloss)
                                    );
                                    let root_drift =
                                        p * (&x[1] - &x[0]) + (q(1) - p) * (&x[2] - &x[0]);
                                    assert_eq!(
                                        fair,
                                        root_drift.is_zero()
                                            && branch_drift.iter().all(Zero::is_zero)
                                    );
                                    if fair {
                                        assert_eq!(stopped, x[0]);
                                        assert_eq!(horizon, x[0]);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
