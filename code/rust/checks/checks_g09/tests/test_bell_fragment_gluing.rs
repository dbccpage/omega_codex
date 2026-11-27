//! DER-9165. The conditional-independence gluing W = P0*P1/M of the two DER-9161
//! fragments, computed by exact integer division with the M = 0 branch, equals the
//! four-bit joint d + p*chsh + t*b0*b1 at scale 16d for every shared numerator t.
//! Run: cargo test --offline -p checks_g09 --test test_bell_fragment_gluing
//! Finite tests are receipts for instances, not proofs for all integers.

const SIGNS: [i64; 2] = [-1, 1];

fn chsh(a0: i64, a1: i64, b0: i64, b1: i64) -> i64 {
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
}

/// Fragment weight at scale 8d; `dir` = 1 for (A0,B0,B1), -1 for (A1,B0,B1);
/// `u` is the free triple moment a*b0*b1, which leaves every pair report unchanged.
fn fragment(dir: i64, d: i64, p: i64, t: i64, u: i64, a: i64, b0: i64, b1: i64) -> i64 {
    d + p * a * (b0 + dir * b1) + t * b0 * b1 + u * a * b0 * b1
}

/// Glue two fragments cell by cell at scale 16d; each weight is the fraction (num, den).
fn glue(d: i64, p: i64, t: i64, u0: i64, u1: i64) -> Vec<((i64, i64, i64, i64), (i64, i64))> {
    let mut out = Vec::new();
    for b0 in SIGNS {
        for b1 in SIGNS {
            // shared table at scale 8d: sum over a of either fragment
            let m0: i64 = SIGNS
                .iter()
                .map(|&a| fragment(1, d, p, t, u0, a, b0, b1))
                .sum();
            let m1: i64 = SIGNS
                .iter()
                .map(|&a| fragment(-1, d, p, t, u1, a, b0, b1))
                .sum();
            assert_eq!(m0, m1, "shared marginal must agree");
            for a0 in SIGNS {
                for a1 in SIGNS {
                    let q0 = fragment(1, d, p, t, u0, a0, b0, b1);
                    let q1 = fragment(-1, d, p, t, u1, a1, b0, b1);
                    // W/(16d) = (q0/8d)(q1/8d)/(m/8d); keep it as the fraction 2*q0*q1/m
                    let w = if m0 == 0 { (0, 1) } else { (2 * q0 * q1, m0) };
                    out.push(((a0, a1, b0, b1), w));
                }
            }
        }
    }
    out
}

#[test]
fn explicit_fragments_glue_to_the_boundary_preserving_joint() {
    let (mut cases, mut feasible, mut zero_cells) = (0, 0, 0);
    for d in 1..=8i64 {
        for p in 0..=d {
            for t in -d..=d {
                cases += 1;
                let first_ok = 2 * p - d <= t && t <= d;
                let second_ok = -d <= t && t <= d - 2 * p;
                let both = first_ok && second_ok;
                let joint: Vec<_> = SIGNS
                    .iter()
                    .flat_map(|&a0| {
                        SIGNS.iter().flat_map(move |&a1| {
                            SIGNS
                                .iter()
                                .flat_map(move |&b0| SIGNS.iter().map(move |&b1| (a0, a1, b0, b1)))
                        })
                    })
                    .map(|(a0, a1, b0, b1)| {
                        ((a0, a1, b0, b1), d + p * chsh(a0, a1, b0, b1) + t * b0 * b1)
                    })
                    .collect();
                // report: total 16d, zero singles, correlations 16p,16p,16p,-16p, shared moment 16t
                let mom = |f: &dyn Fn(i64, i64, i64, i64) -> i64| -> i64 {
                    joint
                        .iter()
                        .map(|&((a0, a1, b0, b1), w)| f(a0, a1, b0, b1) * w)
                        .sum()
                };
                assert_eq!(mom(&|_, _, _, _| 1), 16 * d);
                for f in [
                    |a0, _, _, _| a0,
                    |_, a1, _, _| a1,
                    |_, _, b0, _| b0,
                    |_, _, _, b1| b1,
                ] as [fn(i64, i64, i64, i64) -> i64; 4]
                {
                    assert_eq!(mom(&f), 0);
                }
                assert_eq!(mom(&|a0, _, b0, _| a0 * b0), 16 * p);
                assert_eq!(mom(&|a0, _, _, b1| a0 * b1), 16 * p);
                assert_eq!(mom(&|_, a1, b0, _| a1 * b0), 16 * p);
                assert_eq!(mom(&|_, a1, _, b1| a1 * b1), -16 * p);
                assert_eq!(mom(&|_, _, b0, b1| b0 * b1), 16 * t);
                assert_eq!(
                    joint.iter().all(|&(_, w)| w >= 0),
                    both,
                    "d={d} p={p} t={t}"
                );
                // fragment nonnegativity is exactly each interval
                let frag_ok = |dir| {
                    SIGNS.iter().all(|&a| {
                        SIGNS.iter().all(|&b0| {
                            SIGNS
                                .iter()
                                .all(|&b1| fragment(dir, d, p, t, 0, a, b0, b1) >= 0)
                        })
                    })
                };
                assert_eq!(frag_ok(1), first_ok);
                assert_eq!(frag_ok(-1), second_ok);
                if both {
                    feasible += 1;
                    let glued = glue(d, p, t, 0, 0);
                    assert_eq!(glued.len(), 16);
                    for &(z, w) in &joint {
                        let &(_, (num, den)) = glued.iter().find(|(z2, _)| *z2 == z).unwrap();
                        if den == 1 && num == 0 && w == 0 {
                            zero_cells += 1;
                        }
                        assert_eq!(num, w * den, "division formula equals the joint at {z:?}");
                    }
                }
            }
        }
    }
    assert!(zero_cells > 0, "the M = 0 branch is exercised");
    assert_eq!(cases, 524);
    assert_eq!(feasible, 164);
}

/// Every deterministic four-bit assignment satisfies the two facets that bound the
/// shared moment: a0(b0+b1) - b0b1 <= 1 and a1(b0-b1) + b0b1 <= 1.
#[test]
fn the_two_facets_hold_on_every_deterministic_assignment() {
    let mut checked = 0;
    for a0 in SIGNS {
        for a1 in SIGNS {
            for b0 in SIGNS {
                for b1 in SIGNS {
                    assert!(a0 * (b0 + b1) - b0 * b1 <= 1);
                    assert!(a1 * (b0 - b1) + b0 * b1 <= 1);
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 16);
}

/// Arbitrary nonnegative fragment witnesses (free triple moments u0, u1) still glue
/// to a nonnegative joint with both triple marginals; checked by cross-multiplication.
#[test]
fn arbitrary_fragment_witnesses_glue_with_exact_marginals() {
    let mut glued_cases = 0;
    for d in 1..=6i64 {
        for p in 0..=d {
            for t in -d..=d {
                for u0 in -d..=d {
                    for u1 in -d..=d {
                        let ok = |dir, u| {
                            SIGNS.iter().all(|&a| {
                                SIGNS.iter().all(|&b0| {
                                    SIGNS
                                        .iter()
                                        .all(|&b1| fragment(dir, d, p, t, u, a, b0, b1) >= 0)
                                })
                            })
                        };
                        if !(ok(1, u0) && ok(-1, u1)) {
                            continue;
                        }
                        glued_cases += 1;
                        let w = glue(d, p, t, u0, u1);
                        for &(_, (num, den)) in &w {
                            assert!(den > 0 && num >= 0, "glued weights are nonnegative");
                        }
                        for b0 in SIGNS {
                            for b1 in SIGNS {
                                let m: i64 = SIGNS
                                    .iter()
                                    .map(|&a| fragment(1, d, p, t, u0, a, b0, b1))
                                    .sum();
                                for a in SIGNS {
                                    // sum over a1 of 2*q0*q1/m equals 2*q0 (the A0 triple at scale 16d)
                                    let q0 = fragment(1, d, p, t, u0, a, b0, b1);
                                    let s0: i64 = SIGNS
                                        .iter()
                                        .map(|&a1| 2 * q0 * fragment(-1, d, p, t, u1, a1, b0, b1))
                                        .sum();
                                    let q1 = fragment(-1, d, p, t, u1, a, b0, b1);
                                    let s1: i64 = SIGNS
                                        .iter()
                                        .map(|&a0| 2 * fragment(1, d, p, t, u0, a0, b0, b1) * q1)
                                        .sum();
                                    if m == 0 {
                                        assert_eq!(
                                            (q0, q1),
                                            (0, 0),
                                            "a zero shared cell forces zero fragment cells"
                                        );
                                    } else {
                                        assert_eq!(s0, 2 * q0 * m);
                                        assert_eq!(s1, 2 * q1 * m);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(glued_cases > 1000, "{glued_cases}");
}
