//! DER-9166. Independent exact optimization of the negative mass of signed three-bit
//! joints with the DER-9160 triangle reports. The solution set is the line
//! base + tau * abc (rank 7 of 8 is checked here); the negative mass is convex and
//! piecewise linear in tau with integer breakpoints at scale 8d, so its minimum is
//! attained at a breakpoint.
//! Run: cargo test --offline -p checks_g09 --test test_triangle_negative_mass
//! Finite tests are receipts for instances, not proofs for all integers.

const SIGNS: [i64; 2] = [1, -1];

fn states() -> Vec<[i64; 3]> {
    let mut v = Vec::new();
    for a in SIGNS {
        for b in SIGNS {
            for c in SIGNS {
                v.push([a, b, c]);
            }
        }
    }
    v
}

/// Weights at scale 8d with uniform singles and the three disagreement numerators.
fn base(d: i64, p: i64, q: i64, r: i64, s: [i64; 3]) -> i64 {
    let [a, b, c] = s;
    d + (d - 2 * p) * a * b + (d - 2 * q) * a * c + (d - 2 * r) * b * c
}

fn neg_mass(w: &[i64]) -> i64 {
    w.iter().map(|&x| (-x).max(0)).sum()
}

fn formula(d: i64, p: i64, q: i64, r: i64) -> i64 {
    // numerator at scale 8d of max(0, p+q+r-2d, p-q-r, q-p-r, r-p-q) / (2d)
    4 * [0, p + q + r - 2 * d, p - q - r, q - p - r, r - p - q]
        .into_iter()
        .max()
        .unwrap()
}

fn rank(mut m: Vec<Vec<i128>>) -> usize {
    let cols = m[0].len();
    let mut rk = 0;
    for col in 0..cols {
        let Some(piv) = (rk..m.len()).find(|&i| m[i][col] != 0) else {
            continue;
        };
        m.swap(rk, piv);
        for i in 0..m.len() {
            if i != rk && m[i][col] != 0 {
                let (f, g) = (m[i][col], m[rk][col]);
                for j in 0..cols {
                    m[i][j] = m[i][j] * g - m[rk][j] * f;
                }
            }
        }
        rk += 1;
    }
    rk
}

#[test]
fn constraint_rank_is_seven_with_kernel_abc() {
    let st = states();
    let mut rows: Vec<Vec<i128>> = vec![vec![1; 8]];
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        for x in SIGNS {
            for y in SIGNS {
                rows.push(
                    st.iter()
                        .map(|s| (s[i] == x && s[j] == y) as i128)
                        .collect(),
                );
            }
        }
    }
    assert_eq!(rank(rows.clone()), 7);
    let kernel: Vec<i128> = st.iter().map(|s| (s[0] * s[1] * s[2]) as i128).collect();
    for row in &rows {
        assert_eq!(row.iter().zip(&kernel).map(|(a, b)| a * b).sum::<i128>(), 0);
    }
}

#[test]
fn exact_minimum_matches_the_formula_on_every_instance_up_to_d_10() {
    let st = states();
    let mut instances = 0;
    for d in 1..=10i64 {
        for p in 0..=d {
            for q in 0..=d {
                for r in 0..=d {
                    instances += 1;
                    let w0: Vec<i64> = st.iter().map(|&s| base(d, p, q, r, s)).collect();
                    // reports: total 8d, uniform singles, every pair cell
                    assert_eq!(w0.iter().sum::<i64>(), 8 * d);
                    for (i, j, num) in [(0, 1, p), (0, 2, q), (1, 2, r)] {
                        for x in SIGNS {
                            assert_eq!(
                                st.iter()
                                    .zip(&w0)
                                    .filter(|(s, _)| s[i] == x)
                                    .map(|(_, w)| w)
                                    .sum::<i64>(),
                                4 * d
                            );
                            for y in SIGNS {
                                let cell: i64 = st
                                    .iter()
                                    .zip(&w0)
                                    .filter(|(s, _)| s[i] == x && s[j] == y)
                                    .map(|(_, w)| w)
                                    .sum();
                                assert_eq!(cell, if x != y { 4 * num } else { 4 * (d - num) });
                            }
                        }
                    }
                    // minimize over the whole solution line at its breakpoints
                    let kernel: Vec<i64> = st.iter().map(|s| s[0] * s[1] * s[2]).collect();
                    let mut best = i64::MAX;
                    for (&w, &k) in w0.iter().zip(&kernel) {
                        let tau = -w * k; // makes this entry zero
                        let wt: Vec<i64> = w0
                            .iter()
                            .zip(&kernel)
                            .map(|(&x, &kk)| x + tau * kk)
                            .collect();
                        best = best.min(neg_mass(&wt));
                    }
                    best = best.min(neg_mass(&w0));
                    assert_eq!(best, formula(d, p, q, r), "({p},{q},{r},{d})");
                    // the tau = 0 joint (each antipodal pair split equally) attains it
                    assert_eq!(neg_mass(&w0), best);
                    // zero exactly on the DER-9160 criterion
                    let feasible = p <= q + r && q <= p + r && r <= p + q && p + q + r <= 2 * d;
                    assert_eq!(best == 0, feasible);
                }
            }
        }
    }
    assert_eq!(
        instances,
        (1..=10).map(|d: i64| (d + 1).pow(3)).sum::<i64>()
    );
}

#[test]
fn three_quarters_triangle_costs_one_eighth() {
    let (d, p, q, r) = (4, 3, 3, 3);
    let st = states();
    let w0: Vec<i64> = st.iter().map(|&s| base(d, p, q, r, s)).collect();
    // scale 8d = 32: entries -2/32 twice and 6/32 six times, negative mass 4/32 = 1/8
    let mut sorted = w0.clone();
    sorted.sort();
    assert_eq!(sorted, vec![-2, -2, 6, 6, 6, 6, 6, 6]);
    assert_eq!(neg_mass(&w0), 4);
    assert_eq!(formula(d, p, q, r) * 8, 32);
    // a different minimizer: tau = 2 (1/16 in probability units) puts all of it on one entry
    let kernel: Vec<i64> = st.iter().map(|s| s[0] * s[1] * s[2]).collect();
    let w2: Vec<i64> = w0.iter().zip(&kernel).map(|(&x, &k)| x + 2 * k).collect();
    assert_eq!(neg_mass(&w2), 4);
    // beyond the minimizing segment the cost rises
    let w6: Vec<i64> = w0.iter().zip(&kernel).map(|(&x, &k)| x + 10 * k).collect();
    assert!(neg_mass(&w6) > 4);
}
