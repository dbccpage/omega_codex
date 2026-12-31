//! One test per claim or claim group. The name of each test starts with the claim ID used
//! in `paper_claim_ledger.md`.

use num_traits::{Signed, Zero};
use omega_general_relativity::ship_claims::*;

fn table(q: &[&[i64]]) -> Matrix {
    int_matrix(q)
}

#[test]
fn a01_echo_gives_bounds_and_no_instant() {
    // Alice sends at row 0, receives at row 4; Bob's event b lies after 0 and before 4
    let allowed: Vec<i32> = (0..=4).filter(|p| 0 < *p && *p < 4).collect();
    assert_eq!(allowed, [1, 2, 3]);
    // relabelling Alice's ticks by any increasing map keeps the order and not the durations
    let f = [0i64, 1, 2, 3, 4];
    let g = f.map(|x| x * x);
    assert!((0..5).all(|i| (0..5).all(|j| (f[i] < f[j]) == (g[i] < g[j]))));
    assert_ne!(f[2] - f[1], g[2] - g[1]);
}

#[test]
fn a02_repeats_can_fail_to_reach_a_larger_step() {
    for m in -3i64..3 {
        for n in -3i64..3 {
            for k in 0..200 {
                assert!((m, n + k) < (m + 1, n)); // tuples compare lexicographically
            }
        }
    }
    // rational steps do reach: the iteration cut recovers the ratio 7/3 between 2 and 3
    let (g, h) = (rat(7, 1), rat(3, 1));
    assert!(&h * int(2) <= g && g < &h * int(3));
}

#[test]
fn a03_echo_product_ignores_units_and_relays_multiply() {
    let (da, db, da2, dc) = (rat(3, 2), rat(5, 7), rat(27, 8), rat(2, 9));
    let k = |a: &R, b: &R| b / a;
    for (l, m) in [(rat(2, 1), rat(1, 3)), (rat(9, 4), rat(8, 5))] {
        let (a, b, a2) = (&da * &l, &db * &m, &da2 * &l);
        assert_ne!(k(&a, &b), k(&da, &db));
        assert_eq!(k(&a, &b) * k(&b, &a2), &da2 / &da);
    }
    assert_eq!(k(&da, &db) * k(&db, &dc), k(&da, &dc));
}

#[test]
fn a04_op06_s604_origin_shifts_keep_cycle_sums() {
    let a = [int(1), rat(3, 2), int(2), rat(5, 3)];
    let u = [rat(1, 7), rat(-2, 3), int(4), rat(9, 5)];
    let b = |i: usize, j: usize| rat((3 * i + 5 * j + 1) as i64, (i + 2 * j + 2) as i64);
    for cycle in [vec![0, 1, 2], vec![0, 1, 2, 3], vec![2, 0, 3]] {
        let (mut before, mut after) = (int(0), int(0));
        for n in 0..cycle.len() {
            let (i, j) = (cycle[n], cycle[(n + 1) % cycle.len()]);
            let old = stationary_parts(&a[i], &a[j], &b(i, j), &b(j, i));
            let (bij, bji) = shift_origins(&a[i], &a[j], &b(i, j), &b(j, i), &u[i], &u[j]);
            let new = stationary_parts(&a[i], &a[j], &bij, &bji);
            assert_eq!((&old.0, &old.1), (&new.0, &new.1));
            assert_eq!(&new.2 - &old.2, &u[j] - &u[i]);
            before += old.2;
            after += new.2;
        }
        assert_eq!(before, after);
    }
    // the unnormalized shift a_j h_j − a_i h_i changes S
    let (b1, b2) = (b(0, 2) + &a[2] * &u[2] - &a[0] * &u[0], b(2, 0) + &a[0] * &u[0] - &a[2] * &u[2]);
    let s = |x: &R, y: &R| stationary_parts(&a[0], &a[2], x, y).1;
    assert_ne!(s(&b1, &b2), s(&b(0, 2), &b(2, 0)));
}

#[test]
fn a04_round_trip_and_relay_bound() {
    let (ai, aj, bij, bji) = (int(2), int(3), rat(5, 2), rat(7, 3));
    let f = ClockMap { slope: &aj / &ai, shift: bij.clone() };
    let g = ClockMap { slope: &ai / &aj, shift: bji.clone() };
    let (_, s, _) = stationary_parts(&ai, &aj, &bij, &bji);
    assert_eq!(f.then(&g), ClockMap { slope: int(1), shift: int(2) * &ai * s });
    // EXP-04: S = 3, 4, 5 and a loop sum Ω carried by one edge
    let dominated = |o: i64| {
        let d = |i: usize, j: usize| {
            let s = [[0, 3, 4], [3, 0, 5], [4, 5, 0]][i][j];
            let w = if (i, j) == (0, 1) { o } else if (i, j) == (1, 0) { -o } else { 0 };
            s + w
        };
        [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
            .iter()
            .all(|t| d(t[0], t[1]) + d(t[1], t[2]) >= d(t[0], t[2]))
    };
    assert_eq!((-5..=5).filter(|o| dominated(*o)).collect::<Vec<_>>(), [-2, -1, 0, 1, 2]);
    // OP-06 D: widths 1/4, 1/3, 2/3 miss relay order by 1/24
    assert_eq!(rat(2, 3) - (rat(3, 2) * rat(1, 4) + rat(1, 3)), rat(-1, 24));
}

#[test]
fn a05_triangle_sign_is_the_signature() {
    for a in 0i64..7 {
        for b in 0..7 {
            for c in 0..7 {
                let q = table(&[&[0, a * a, b * b], &[a * a, 0, c * c], &[b * b, c * c, 0]]);
                let l = quadratic_lift(&q, 0);
                let four_det = (&l[0][0] * &l[1][1] - &l[0][1] * &l[1][0]) * int(4);
                assert_eq!(four_det, int((a + b + c) * (a + b - c) * (a + c - b) * (b + c - a)));
                let sign = four_det.signum();
                let i = inertia(&l);
                if sign.is_zero() {
                    assert!(i.1 == 0 && i.2 >= 1); // collinear
                } else {
                    assert_eq!(i, if sign.is_positive() { (2, 0, 0) } else { (1, 1, 0) });
                }
                // every ship gives the same signature
                assert_eq!(inertia(&quadratic_lift(&q, 1)), inertia(&l));
                assert_eq!(inertia(&quadratic_lift(&q, 2)), inertia(&l));
            }
        }
    }
}

#[test]
fn a06_two_ships_fit_alone_and_not_together() {
    let q = table(&[
        &[0, 9, 16, 25, 25],
        &[9, 0, 25, 16, 16],
        &[16, 25, 0, 9, 73],
        &[25, 16, 9, 0, 62],
        &[25, 16, 73, 62, 0],
    ]);
    let without = |k: usize| -> Matrix {
        let ix: Vec<usize> = (0..5).filter(|i| *i != k).collect();
        ix.iter().map(|&i| ix.iter().map(|&j| q[i][j].clone()).collect()).collect()
    };
    assert_eq!(inertia(&quadratic_lift(&without(4), 0)), (2, 0, 1));
    assert_eq!(inertia(&quadratic_lift(&without(3), 0)), (2, 0, 1));
    for o in 0..5 {
        assert_eq!(inertia(&quadratic_lift(&q, o)), (3, 1, 0));
    }
    // the predicted entry 64 is the only one that keeps two dimensions
    for d in 55..70 {
        let mut p = q.clone();
        p[3][4] = int(d);
        p[4][3] = int(d);
        assert_eq!(inertia(&quadratic_lift(&p, 0)) == (2, 0, 2), d == 64);
    }
}

#[test]
fn a07_a12_a13_forgotten_records_collide() {
    // interval alone, then interval with both null readings
    let ev = [(4i64, 0i64), (5, 3), (5, -3)];
    let q: Vec<_> = ev.iter().map(|&(t, x)| (t * t - x * x, (t + x, t - x))).collect();
    assert_eq!(first_collision(&q), Some((0, 1)));
    let full: Vec<_> = ev.iter().map(|&(t, x)| ((t * t - x * x, t + x), (t + x, t - x))).collect();
    assert_eq!(first_collision(&full), None);
    // last rate alone, then the running total
    let hist = [vec![1i64, 0, 2], vec![1, 7, 2]];
    let ends: Vec<_> = hist.iter().map(|h| ((h[0], h[2]), h.iter().sum::<i64>())).collect();
    assert_eq!(first_collision(&ends), Some((0, 1)));
    // boosts by any rational factor keep the product
    let l = rat(7, 3);
    assert_eq!((&l * int(8)) * (int(2) / &l), int(16));
}

#[test]
fn a08_unforced_flyby_has_a_bent_comparison() {
    // v = 3/5, b = 3 at τ = −4, 0, 4: F = γτ + r, r² = (γvτ)² + b²
    let r2 = |t: i64| rat(3, 4) * rat(3, 4) * int(t * t) + int(9);
    assert_eq!((r2(-4), r2(0), r2(4)), (int(18), int(9), int(18)));
    // second difference 2√18 − 6 = 0 would need 18 = 9
    assert_ne!(r2(4), r2(0));
}

#[test]
fn a09_delay_readings_are_fitted_or_refused() {
    let read = |v2: R, t: R, b2: R| -> Vec<(R, R)> {
        (-2..5).map(|m| (int(m), &v2 * (int(m) - &t) * (int(m) - &t) + &b2)).collect()
    };
    let good = read(rat(9, 25), rat(1, 3), int(16));
    let f = fit_inertial_delay(&good).unwrap();
    assert_eq!(f, InertialDelay { speed_sq: rat(9, 25), closest_at: Some(rat(1, 3)), impact_sq: int(16) });
    assert_eq!(fit_inertial_delay(&read(int(4), int(0), int(1))), Err(DelayRefusal::NotSlowerThanLight));
    assert_eq!(fit_inertial_delay(&read(rat(1, 4), int(0), int(-1))), Err(DelayRefusal::NegativeImpactSquare));
    let mut bent = good.clone();
    bent[5].1 += rat(1, 1000);
    assert_eq!(fit_inertial_delay(&bent), Err(DelayRefusal::ThirdDifference));
    assert_eq!(fit_inertial_delay(&good[..2]), Err(DelayRefusal::RepeatedReading));
}

#[test]
fn a10_paired_emission_identity_from_exact_derivatives() {
    for (p, q, r) in [(3i64, 4i64, 5i64), (5, 12, 13), (8, 15, 17)] {
        for b in [int(3), rat(7, 2)] {
            let (v2, g) = (rat(p * p, r * r), rat(r, q));
            // L(m) at closest approach
            let l = Jet(&b * &b, int(0), v2.clone()).sqrt(&b).unwrap().scale(&int(2));
            let product = &l.0 * int(2) * &l.2;
            assert_eq!(product, int(4) * &v2);
            // F(e) = γe + √((γ²−1)e² + b²) at e
            let slope = |e: &R, root: &R| {
                let x = Jet(e.clone(), int(1), int(0));
                let under = x.times(&x).scale(&(&g * &g - int(1))).plus(&Jet(&b * &b, int(0), int(0)));
                x.scale(&g).plus(&under.sqrt(root).unwrap()).1
            };
            let paired = slope(&-&b, &(&g * &b));
            assert_eq!(paired, int(1) / &g);
            assert_eq!(product, int(4) * (int(1) - &paired * &paired));
            // evaluated at the midpoint instead, the identity fails
            let wrong = slope(&int(0), &b);
            assert!((int(4) * (int(1) - &wrong * &wrong)).is_negative());
        }
    }
}

#[test]
fn a11_moves_compose_inside_the_family() {
    for k in [int(0), int(1), rat(1, 4), int(-1)] {
        let (u, v) = (rat(1, 2), rat(2, 5));
        let f = int(1) + &k * &u * &v;
        let w = (&u + &v) / &f;
        let lhs = mat_mul(&unnormalized_move(&k, &v), &unnormalized_move(&k, &u));
        let rhs: Matrix = unnormalized_move(&k, &w).iter().map(|r| r.iter().map(|x| x * &f).collect()).collect();
        assert_eq!(lhs, rhs);
    }
    // x/(1+x) keeps lines and not midpoints
    let g = |x: i64| rat(x, 1 + x);
    assert_ne!(g(1) * int(2), g(0) + g(2));
}

#[test]
fn a14_a18_nine_light_rays_leave_one_scale() {
    let row = |t: i64, x: i64, y: i64, z: i64| -> Vec<R> {
        [t * t, x * x, y * y, z * z, 2 * t * x, 2 * t * y, 2 * t * z, 2 * x * y, 2 * x * z, 2 * y * z]
            .map(int)
            .to_vec()
    };
    let axes = [[1, 1, 0, 0], [1, -1, 0, 0], [1, 0, 1, 0], [1, 0, -1, 0], [1, 0, 0, 1], [1, 0, 0, -1]];
    let mut m: Matrix = axes.iter().map(|r| row(r[0], r[1], r[2], r[3])).collect();
    assert_eq!(rank(&m), 6);
    m.extend([row(5, 3, 4, 0), row(5, 3, 0, 4), row(5, 0, 3, 4)]);
    assert_eq!(rank(&m), 9);
    let eta = [1i64, -1, -1, -1, 0, 0, 0, 0, 0, 0];
    assert!(m.iter().all(|r| r.iter().zip(eta).fold(int(0), |s, (x, e)| s + x * int(e)).is_zero()));
    // more rays add nothing, one clock reading removes the scale
    m.push(row(9, 1, 4, 8));
    assert_eq!(rank(&m), 9);
    m.push(row(1, 0, 0, 0));
    assert_eq!(rank(&m), 10);
}

#[test]
fn a15_accelerated_ships_in_flat_space() {
    // T(L) = (2/g) ln(1+gL): the residual lies between −gL² and −gL² + (2/3)g²L³
    let g = rat(1, 2);
    for l in [rat(1, 10), rat(1, 2), int(1), rat(3, 2)] {
        let (lo, hi) = ln1p_bracket(&(&g * &l), 30);
        let (lo, hi) = (int(2) / &g * lo, int(2) / &g * hi);
        let lead = -(&g * &l * &l);
        assert!(&hi - int(2) * &l < int(0));
        assert!(&lo - int(2) * &l > lead);
        assert!(&hi - int(2) * &l < &lead + rat(2, 3) * &g * &g * &l * &l * &l);
    }
    // positions 1, 2, 4: equal optical steps, unequal ruler steps
    let (a, b) = (ln1p_bracket(&int(1), 40), ln1p_bracket(&int(3), 40));
    assert!(&a.0 * int(2) <= b.1 && b.0 <= &a.1 * int(2));
    // light rays: out keeps x−t, back keeps x+t, boost factor grows by (r2/r1)²
    for (r1, r2) in [(int(1), int(2)), (rat(3, 4), rat(9, 5))] {
        for e in [int(1), rat(5, 3)] {
            let e2 = &r2 * &e / &r1;
            let e3 = &r2 * &e2 / &r1;
            assert_eq!(e3 / &e, (&r2 / &r1) * (&r2 / &r1));
        }
    }
}

#[test]
fn a16_second_difference_rejects_the_tidal_record() {
    let second = |q: &[R]| &q[2] - int(2) * &q[1] + &q[0];
    assert_eq!(second(&[int(4), int(4), int(1)]), int(-3));
    for a in -2i64..3 {
        for v in -2i64..3 {
            for w in -2i64..3 {
                let q: Vec<R> = (0..3).map(|t| int((a + v * t).pow(2) + (1 + w * t).pow(2))).collect();
                assert_eq!(second(&q), int(2 * (v * v + w * w)));
            }
        }
    }
    // rank of the preparations: axes fix a linear response, not a symmetric quadratic one
    let quad = |p: &[i64; 3]| -> Vec<R> {
        [p[0] * p[0], p[1] * p[1], p[2] * p[2], p[0] * p[1], p[0] * p[2], p[1] * p[2]].map(int).to_vec()
    };
    let mut prep = vec![[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    assert_eq!(rank(&prep.iter().map(quad).collect()), 3);
    prep.extend([[1, 1, 0], [1, 0, 1], [0, 1, 1]]);
    assert_eq!(rank(&prep.iter().map(quad).collect()), 6);
}

#[test]
fn a17_routes_are_loops_exactly_for_invertible_maps() {
    let maps: Vec<[usize; 3]> = (0..27).map(|m| [m % 3, m / 3 % 3, m / 9]).collect();
    let after = |g: &[usize; 3], f: &[usize; 3]| f.map(|x| g[x]);
    let id = [0, 1, 2];
    for f in &maps {
        for g in &maps {
            let inverse = maps.iter().find(|h| after(h, g) == id && after(g, h) == id);
            if let Some(h) = inverse {
                assert_eq!(f == g, after(h, f) == id);
            }
        }
    }
    // reset to 0 and reset to 1: no correction d turns one into the other
    assert!(!maps.iter().any(|d| after(&[1, 1, 1], d) == [0, 0, 0]));
}

#[test]
fn a19_closed_is_not_exact_on_a_ring() {
    // no face fills the ring, so every cochain on it is closed
    let ring = |w: i64| vec![(0, 1, int(1)), (1, 2, int(1)), (2, 0, int(w))];
    assert_eq!(potential(3, &ring(-2)), Ok(vec![int(0), int(1), int(2)]));
    let (sum, walk) = potential(3, &ring(1)).unwrap_err();
    assert_eq!((sum.abs(), walk.len()), (int(3), 3));
    // a tree never obstructs
    assert!(potential(4, &[(0, 1, int(5)), (1, 2, int(-7)), (1, 3, rat(1, 3))]).is_ok());
}

#[test]
fn a20_a21_s601_signed_tables_repair_bell_at_a_price() {
    for v in assignments() {
        let mut w = vec![int(0); 16];
        w[assignments().position(|u| u == v).unwrap()] = int(1);
        assert_eq!(chsh(&project(&w)).abs(), int(2));
    }
    for (eta, n) in [(int(1), rat(1, 2)), (rat(3, 4), rat(1, 4)), (rat(3, 5), rat(1, 10)), (rat(1, 2), int(0))] {
        let t = isotropic(&eta);
        let s = chsh(&t);
        assert_eq!(s, int(4) * &eta);
        let w = signed_repair(&s);
        assert_eq!(w.iter().fold(int(0), |a, b| a + b), int(1));
        assert_eq!(project(&w), t);
        assert_eq!(negative_mass(&w), n);
        // |S| ≤ 2 + 4N, so no signed table does better
        assert_eq!(n, (s - int(2)) / int(4));
        assert!(no_signaling(&t));
    }
    let pr = signed_repair(&int(4));
    assert_eq!(pr.iter().filter(|w| **w == rat(3, 16)).count(), 8);
    assert_eq!(pr.iter().filter(|w| **w == rat(-1, 16)).count(), 8);
}

#[test]
fn a22_a23_square_roots_and_layers() {
    let dist = |a: &[i64], b: &[i64]| a.iter().zip(b).map(|(x, y)| (x - y).abs()).sum::<i64>();
    let layers = |p: &[i64]| -> Vec<i64> { p.iter().flat_map(|x| (0..5).map(move |k| i64::from(k < *x))).collect() };
    let cases: Vec<[i64; 3]> = (0..125).map(|m| [m % 5, m / 5 % 5, m / 25]).collect();
    for p in cases.iter().step_by(3) {
        for q in cases.iter().step_by(7) {
            let (lp, lq) = (layers(p), layers(q));
            let sq: i64 = lp.iter().zip(&lq).map(|(a, b)| (a - b).pow(2)).sum();
            assert_eq!(sq, dist(p, q));
            let inner: i64 = lp.iter().zip(&lq).map(|(a, b)| a * b).sum();
            assert_eq!(inner, p.iter().zip(q).map(|(a, b)| *a.min(b)).sum::<i64>());
            // Hellinger with amplitudes p, q
            let h: i64 = p.iter().zip(q).map(|(a, b)| (a - b).pow(2)).sum();
            let cross: i64 = p.iter().zip(q).map(|(a, b)| a * b).sum();
            assert_eq!(h, p.iter().map(|a| a * a).sum::<i64>() + q.iter().map(|b| b * b).sum::<i64>() - 2 * cross);
        }
    }
    // the ordinary distance on 0, f, g, f+g breaks the parallelogram identity: 8 against 4
    let (o, f, g, s) = ([0, 0], [1, 0], [0, 1], [1, 1]);
    assert_eq!(dist(&o, &s).pow(2) + dist(&f, &g).pow(2), 8);
    assert_eq!(2 * (dist(&o, &f).pow(2) + dist(&o, &g).pow(2)), 4);
}

#[test]
fn a24_squared_amplitudes_stay_classical() {
    let mut seed = 7i64;
    for _ in 0..200 {
        let mut w: Vec<R> = (0..16)
            .map(|_| {
                seed = (seed * 48271) % 2147483647;
                int((seed % 9).pow(2))
            })
            .collect();
        let n = w.iter().fold(int(0), |a, b| a + b);
        if n.is_zero() {
            continue;
        }
        w.iter_mut().for_each(|x| *x /= &n);
        assert!(chsh(&project(&w)).abs() <= int(2));
    }
}

#[test]
fn a25_a26_interference_and_polarization() {
    for (c, s) in [(int(1), int(0)), (int(-1), int(0)), (int(0), int(1)), (rat(3, 5), rat(4, 5)), (rat(3, 5), rat(-4, 5))] {
        let port = |sign: i64| ((int(1) + int(sign) * &c).pow(2) + s.pow(2)) / int(4);
        assert_eq!(port(1), (int(1) + &c) / int(2));
        assert_eq!(port(1) + port(-1), int(1));
    }
    // one reading merges ±φ, a quarter turn more separates them
    let read = |s: i64| ((rat(3, 5), (int(5) - int(s)) / int(10)), s);
    assert_eq!(first_collision(&[(read(4).0 .0, 4), (read(-4).0 .0, -4)]), Some((0, 1)));
    assert_eq!(first_collision(&[read(4), read(-4)]), None);
    let law = |n: fn(i64) -> i64| (-3..4).all(|x| (-3..4).all(|y| n(x + y) + n(x - y) == 2 * n(x) + 2 * n(y)));
    assert!(law(|x| x * x) && !law(|x| x.pow(4)));
}

#[test]
fn a26_op08_real_states_that_local_tests_cannot_separate() {
    let yy = table(&[&[0, 0, 0, -1], &[0, 0, 1, 0], &[0, 1, 0, 0], &[-1, 0, 0, 0]]);
    let rho = |k: i64| -> Matrix {
        (0..4).map(|i| (0..4).map(|j| (int((i == j) as i64) + int(k) * &yy[i][j]) / int(4)).collect()).collect()
    };
    let (r0, r1) = (rho(0), rho(1));
    assert_eq!(inertia(&r1), (2, 0, 2));
    let tests = [table(&[&[1, 0], &[0, 1]]), table(&[&[0, 1], &[1, 0]]), table(&[&[1, 0], &[0, -1]])];
    for e in &tests {
        for f in &tests {
            assert_eq!(joint_reading(&r0, e, f), joint_reading(&r1, e, f));
        }
    }
    let yy_reading = |r: &Matrix| (0..4).fold(int(0), |t, i| (0..4).fold(t, |t, j| t + &r[i][j] * &yy[j][i]));
    assert_eq!((yy_reading(&r0), yy_reading(&r1)), (int(0), int(1)));
}

#[test]
fn a27_aging_and_bell_failure_vary_separately() {
    let classical = |t: &BellTable| {
        // all eight sign placements of the bound: necessary and sufficient here (Fine)
        let e = |x: usize, y: usize| &t[x][y][0][0] + &t[x][y][1][1] - &t[x][y][0][1] - &t[x][y][1][0];
        (0..4).all(|m| {
            let s = (0..4).fold(int(0), |s, c| if c == m { s - e(c >> 1, c & 1) } else { s + e(c >> 1, c & 1) });
            s.abs() <= int(2)
        })
    };
    let mut seen = vec![];
    for away in [5i64, 4] {
        for eta in [int(0), rat(3, 4)] {
            let ring = [(0, 1, int(5)), (0, 1, int(away))];
            seen.push((potential(2, &ring).is_ok(), classical(&isotropic(&eta))));
        }
    }
    assert_eq!(seen, [(true, true), (true, false), (false, true), (false, false)]);
}

#[test]
fn a28_a29_exp16_tables_come_from_one_state() {
    let w = [rat(22, 40), rat(10, 40), rat(4, 40), rat(4, 40)];
    let rho = bell_diagonal(&w);
    assert_eq!(inertia(&rho), (4, 0, 0));
    let z = [table(&[&[1, 0], &[0, 0]]), table(&[&[0, 0], &[0, 1]])];
    let x = [vec![vec![rat(1, 2); 2]; 2], vec![vec![rat(1, 2), rat(-1, 2)], vec![rat(-1, 2), rat(1, 2)]]];
    let sets = [&z, &x];
    let p = bell_table(|s, t, a, b| joint_reading(&rho, &sets[s][a], &sets[t][b]));
    assert_eq!(p[0][0], [[rat(2, 5), rat(1, 10)], [rat(1, 10), rat(2, 5)]]);
    assert_eq!(p[1][1], [[rat(13, 40), rat(7, 40)], [rat(7, 40), rat(13, 40)]]);
    // effects on separate factors never signal, whatever the state
    assert!(no_signaling(&p));
    let skew: Matrix = (0..4).map(|i| (0..4).map(|j| rat((i * j + i + j + 1) as i64, 30)).collect()).collect();
    assert!(no_signaling(&bell_table(|s, t, a, b| joint_reading(&skew, &sets[s][a], &sets[t][b]))));
}

#[test]
fn op07_s602_one_bearing_separates_the_twirl() {
    let accel = |v: R, b: R, sin: R, cos: R| v.pow(4) / b.pow(2) * (cos.pow(2) + int(1) / sin.pow(2));
    assert_eq!(accel(rat(3, 5), int(3), rat(3, 5), rat(4, 5)), rat(769, 15625));
    for (s, c) in [(rat(4, 5), rat(3, 5)), (rat(5, 13), rat(12, 13)), (int(1), int(0))] {
        assert_eq!(s.pow(2) + c.pow(2), int(1));
        assert!(accel(rat(3, 5), int(3), s, c).is_positive());
    }
    let (inertial, twirled) = ([int(0), int(1), int(0)], [rat(3, 5), int(0), rat(4, 5)]);
    let len = |n: &[R; 3]| n.iter().fold(int(0), |t, x| t + x * x);
    assert_eq!(len(&inertial), len(&twirled));
    assert_ne!(inertial, twirled);
    // the rejected delay formula is not symmetric about closest approach
    let l = |s: i64| rat(9 * s + 15 * 5, 8);
    assert_eq!((l(3), l(-3)), (rat(102, 8), rat(48, 8)));
}

#[test]
fn op35_op09_phase_laws_and_drift() {
    let seen = [int(1), rat(1, 2), rat(1, 2)];
    assert_ne!(seen[0], seen[1]); // no constant law
    // φ = δκ: P(1) = 1/2 fixes cos δ = 0, then P(2) = (1 + cos 2δ)/2 = cos²δ = 0
    let cos = int(2) * &seen[1] - int(1);
    assert_eq!(&cos * &cos, int(0));
    assert_ne!(&cos * &cos, seen[2]);
    let r = |p: &[R]| &p[0] + &p[2] - int(2) * &p[1];
    let law: Vec<R> = (0..3).map(|k| rat(1, 7) + rat(2, 9) * int(k)).collect();
    assert_eq!(r(&law), int(0));
    let e = rat(1, 100);
    let mut worst = int(0);
    for s in 0..9 {
        let steps = [int(s % 3 - 1) * &e, int(s / 3 - 1) * &e];
        let d = [int(0), steps[0].clone(), &steps[0] + &steps[1]];
        let p: Vec<R> = law.iter().zip(&d).map(|(a, b)| a + b + int(5)).collect();
        worst = worst.max(r(&p).abs());
    }
    assert_eq!(worst, int(2) * e);
}

#[test]
fn op10_octant_loop_turns_frame_and_phase() {
    // great-circle quarter turns x → y → z → x, about z, x, y in turn
    let steps = [[1, 0, 0, 1], [1, 1, 0, 0], [1, 0, 1, 0]];
    let q = steps.iter().fold([1, 0, 0, 0], |acc, s| quat_mul(s, &acc));
    assert_eq!(q, [2, 2, 0, 0]); // angle π/4 for the phase
    let frame = steps.iter().fold(rotation(&[1, 0, 0, 0]), |acc, s| mat_mul(&rotation(s), &acc));
    assert_eq!(frame, rotation(&q));
    assert_eq!(frame, table(&[&[1, 0, 0], &[0, 0, -1], &[0, 1, 0]])); // a quarter turn
    // flat transport keeps the frame, so channel drift cannot match the joint record
    let flat = rotation(&[1, 0, 0, 0]);
    assert!((0..8).all(|drift| (&flat, drift) != (&frame, 1)));
    // going there and back is no loop
    let there_and_back = quat_mul(&[1, 0, 0, -1], &[1, 0, 0, 1]);
    assert_eq!(rotation(&there_and_back), flat);
}
