//! DER-11100. Replays `WitnessedDifference.TallyLadder` in exact integers: the two- and
//! three-run pair tables of the isotropic report `c, c, c, -c` (`c = p/d`) are the N-fold
//! convolutions of the single-run table; the two certificates are nonnegative on every
//! assignment of tallies; the two symmetric joint families reproduce the two-run tables and
//! are nonnegative exactly on `p^2 + 4pd <= 3d^2`; the three-run certificate refuses
//! `p^3 + 3pd^2 > 2d^3`.
//! Run: cargo test --offline -p checks_g09 --test test_tally_ladder
//! Finite tests are receipts for instances, not proofs for all integers.

type Z4 = [i64; 4];
/// (Alice coordinate, Bob coordinate, sign of the correlator)
const CTXS: [(usize, usize, i64); 4] = [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, -1)];
const VALS2: [i64; 3] = [-2, 0, 2];
const VALS3: [i64; 4] = [-3, -1, 1, 3];

fn grid(vs: &[i64]) -> Vec<Z4> {
    let mut out = Vec::new();
    for &a0 in vs {
        for &a1 in vs {
            for &b0 in vs {
                for &b1 in vs {
                    out.push([a0, a1, b0, b1]);
                }
            }
        }
    }
    out
}

fn chsh(z: &Z4, f: impl Fn(i64) -> i64) -> i64 {
    let [a0, a1, b0, b1] = z.map(f);
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
}

/// N-fold convolution of the single-run table `d + s a b p` (scale `(4d)^N`), by enumeration.
fn conv(n: u32, d: i64, p: i64, s: i64, a_tot: i64, b_tot: i64) -> i64 {
    let mut total = 0;
    for mask in 0..(1u32 << (2 * n)) {
        let (mut ta, mut tb, mut w) = (0, 0, 1);
        for r in 0..n {
            let a = if mask >> (2 * r) & 1 == 1 { 1 } else { -1 };
            let b = if mask >> (2 * r + 1) & 1 == 1 { 1 } else { -1 };
            ta += a;
            tb += b;
            w *= d + s * a * b * p;
        }
        if ta == a_tot && tb == b_tot {
            total += w;
        }
    }
    total
}

/// Two-run table coefficients on (X, Y, Z) = (d^2, p^2, pd) at scale 256 X.
fn tab2c(s: i64, a: i64, b: i64) -> [i64; 3] {
    if a == 0 && b == 0 {
        [64, 64, 0]
    } else if a == 0 || b == 0 {
        [32, -32, 0]
    } else if a * b * s > 0 {
        [16, 16, 32]
    } else {
        [16, 16, -32]
    }
}

/// Three-run table coefficients on (d^3, d^2 p, d p^2, p^3) at scale 64 d^3.
fn tab3c(s: i64, a: i64, b: i64) -> [i64; 4] {
    let base = match (a.abs(), b.abs(), a.signum() == b.signum()) {
        (3, 3, true) => [1, 3, 3, 1],
        (3, 3, false) => [1, -3, 3, -1],
        (1, 1, true) => [9, 3, 3, 9],
        (1, 1, false) => [9, -3, 3, -9],
        (_, _, true) => [3, 3, -3, -3],
        (_, _, false) => [3, -3, -3, 3],
    };
    [base[0], s * base[1], base[2], s * base[3]]
}

fn ev(c: &[i64], atoms: &[i64]) -> i64 {
    c.iter().zip(atoms).map(|(x, y)| x * y).sum()
}

fn k2(s: i64, a: i64, b: i64) -> i64 {
    (if a == 0 && b == 0 { 0 } else { 2 }) - s * a * b
}

fn sgn(a: i64) -> i64 {
    if a > 0 { 1 } else { -1 }
}

fn k3(s: i64, a: i64, b: i64) -> i64 {
    1 - 2 * s * sgn(a) * sgn(b)
}

/// Pair table of a joint `w` on a list of assignments.
fn cell(l: &[Z4], w: &dyn Fn(&Z4) -> i64, k: (usize, usize, i64), a: i64, b: i64) -> i64 {
    l.iter().filter(|z| z[k.0] == a && z[k.1] == b).map(w).sum()
}

/// A certificate written on the pair tables, paired with tables `t`.
fn pairing(vs: &[i64], kf: fn(i64, i64, i64) -> i64, t: &dyn Fn((usize, usize, i64), i64, i64) -> i64) -> i64 {
    let mut total = 0;
    for k in CTXS {
        for &a in vs {
            for &b in vs {
                total += kf(k.2, a, b) * t(k, a, b);
            }
        }
    }
    total
}

const ORB_FULL: [Z4; 8] = [[-2, -2, -2, -2], [-2, -2, -2, 2], [-2, 2, -2, -2], [-2, 2, 2, -2],
    [2, -2, -2, 2], [2, -2, 2, 2], [2, 2, 2, -2], [2, 2, 2, 2]];
const ORB_THREE: [Z4; 8] = [[-2, -2, -2, 0], [-2, 0, -2, -2], [-2, 2, 0, -2], [0, -2, -2, 2],
    [0, 2, 2, -2], [2, -2, 0, 2], [2, 0, 2, 2], [2, 2, 2, 0]];
const ORB_MIXED: [Z4; 16] = [[-2, -2, 0, -2], [-2, -2, 0, 2], [-2, 0, -2, 2], [-2, 0, 2, -2],
    [-2, 2, -2, 0], [-2, 2, 2, 0], [0, -2, -2, -2], [0, -2, 2, 2], [0, 2, -2, -2], [0, 2, 2, 2],
    [2, -2, -2, 0], [2, -2, 2, 0], [2, 0, -2, 2], [2, 0, 2, -2], [2, 2, 0, -2], [2, 2, 0, 2]];
const ORB_PAIR: [Z4; 8] = [[-2, -2, 0, 0], [-2, 2, 0, 0], [0, 0, -2, -2], [0, 0, -2, 2],
    [0, 0, 2, -2], [0, 0, 2, 2], [2, -2, 0, 0], [2, 2, 0, 0]];

fn fam_a(z: &Z4) -> [i64; 3] {
    if *z == [0; 4] {
        [64, 64, 0]
    } else if ORB_THREE.contains(z) {
        [0, 0, 32]
    } else if ORB_MIXED.contains(z) {
        [8, 8, -16]
    } else if ORB_PAIR.contains(z) {
        [8, -24, 0]
    } else {
        [0, 0, 0]
    }
}

fn fam_b(z: &Z4) -> [i64; 3] {
    if *z == [0; 4] {
        [64, 64, 0]
    } else if ORB_FULL.contains(z) {
        [-8, 24, 0]
    } else if ORB_THREE.contains(z) {
        [8, -24, 32]
    } else if ORB_MIXED.contains(z) {
        [12, -4, -16]
    } else {
        [0, 0, 0]
    }
}

fn two_run_cap(d: i64, p: i64) -> bool {
    p * p + 4 * p * d <= 3 * d * d
}

fn three_run_cap(d: i64, p: i64) -> bool {
    p * p * p + 3 * d * d * p <= 2 * d * d * d
}

#[test]
fn grids_have_81_and_256_assignments() {
    assert_eq!(grid(&VALS2).len(), 81);
    assert_eq!(grid(&VALS3).len(), 256);
}

#[test]
fn tables_are_the_convolutions_of_one_run() {
    for d in 1..=7i64 {
        for p in -d..=d {
            for k in CTXS {
                for &a in &VALS2 {
                    for &b in &VALS2 {
                        assert_eq!(ev(&tab2c(k.2, a, b), &[d * d, p * p, p * d]), 16 * conv(2, d, p, k.2, a, b));
                    }
                }
                for &a in &VALS3 {
                    for &b in &VALS3 {
                        let atoms = [d * d * d, d * d * p, d * p * p, p * p * p];
                        assert_eq!(ev(&tab3c(k.2, a, b), &atoms), conv(3, d, p, k.2, a, b));
                    }
                }
            }
        }
    }
}

#[test]
fn certificates_are_nonnegative_on_every_assignment() {
    let mut zeros2 = 0;
    for z in grid(&VALS2) {
        let form: i64 = CTXS.iter().map(|k| k2(k.2, z[k.0], z[k.1])).sum();
        let nz: i64 = CTXS.iter().map(|k| if z[k.0] == 0 && z[k.1] == 0 { 0 } else { 2 }).sum();
        assert_eq!(form, nz - chsh(&z, |x| x));
        assert!(form >= 0, "{z:?}");
        zeros2 += (form == 0) as i32;
    }
    let mut zeros3 = 0;
    for z in grid(&VALS3) {
        let form: i64 = CTXS.iter().map(|k| k3(k.2, z[k.0], z[k.1])).sum();
        assert_eq!(form, 4 - 2 * chsh(&z, sgn));
        assert!(form >= 0, "{z:?}");
        zeros3 += (form == 0) as i32;
    }
    // the certificates are tight: both vanish somewhere (the origin, and every sign pattern with S = 2)
    assert!(zeros2 > 0 && zeros3 > 0);
}

#[test]
fn certificates_on_the_tables_are_the_caps() {
    for d in 1..=40i64 {
        for p in 0..=d {
            let (x, y, zz) = (d * d, p * p, p * d);
            let v2 = pairing(&VALS2, k2, &|k, a, b| ev(&tab2c(k.2, a, b), &[x, y, zz]));
            assert_eq!(v2, 512 * (3 * x - y - 4 * zz));
            assert_eq!(v2 >= 0, two_run_cap(d, p));
            let atoms = [d * d * d, d * d * p, d * p * p, p * p * p];
            let v3 = pairing(&VALS3, k3, &|k, a, b| ev(&tab3c(k.2, a, b), &atoms));
            assert_eq!(v3, 128 * (2 * atoms[0] - 3 * atoms[1] - atoms[3]));
            assert_eq!(v3 >= 0, three_run_cap(d, p));
        }
    }
}

#[test]
fn symmetric_families_reproduce_the_two_run_tables() {
    let g = grid(&VALS2);
    for (name, fam) in [("A", fam_a as fn(&Z4) -> [i64; 3]), ("B", fam_b)] {
        let total: [i64; 3] = g.iter().map(fam).fold([0; 3], |s, c| [s[0] + c[0], s[1] + c[1], s[2] + c[2]]);
        assert_eq!(total, [256, 0, 0], "family {name} total mass is 256 X");
        for k in CTXS {
            for &a in &VALS2 {
                for &b in &VALS2 {
                    for i in 0..3 {
                        assert_eq!(cell(&g, &|z| fam(z)[i], k, a, b), tab2c(k.2, a, b)[i], "family {name}");
                    }
                }
            }
        }
    }
}

#[test]
fn two_run_joint_is_nonnegative_exactly_below_the_cap() {
    let g = grid(&VALS2);
    let (mut glued, mut refused) = (0, 0);
    for d in 1..=60i64 {
        for p in 0..=d {
            let atoms = [d * d, p * p, p * d];
            let fam: fn(&Z4) -> [i64; 3] = if 3 * atoms[1] <= atoms[0] { fam_a } else { fam_b };
            let nonneg = g.iter().all(|z| ev(&fam(z), &atoms) >= 0);
            assert_eq!(nonneg, two_run_cap(d, p), "d={d} p={p}");
            if nonneg {
                glued += 1;
                for k in CTXS {
                    for &a in &VALS2 {
                        for &b in &VALS2 {
                            let w = cell(&g, &|z| ev(&fam(z), &atoms), k, a, b);
                            assert_eq!(w, 16 * conv(2, d, p, k.2, a, b));
                        }
                    }
                }
            } else {
                refused += 1;
            }
        }
    }
    assert!(glued > 0 && refused > 0);
}

#[test]
fn fixtures_mark_the_two_rungs() {
    assert!(two_run_cap(2, 1) && two_run_cap(5, 3));
    assert!(!two_run_cap(20, 13) && 2 * 13 * 13 < 20 * 20);
    assert!(!three_run_cap(5, 3) && three_run_cap(100, 59));
    // the single-run rung of DER-9161 is 2p <= d; both higher rungs sit strictly between it and 2p^2 <= d^2
    for d in 1..=200i64 {
        for p in 0..=d {
            if 2 * p <= d {
                assert!(two_run_cap(d, p) && three_run_cap(d, p));
            }
            if two_run_cap(d, p) || three_run_cap(d, p) {
                assert!(2 * p * p < d * d);
            }
            if three_run_cap(d, p) {
                assert!(two_run_cap(d, p), "c_3 < c_2 at d={d} p={p}");
            }
        }
    }
}
