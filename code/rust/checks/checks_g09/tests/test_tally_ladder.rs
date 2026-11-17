//! DER-11100. Replays `WitnessedDifference.TallyLadder` in exact integers: the two- and
//! three-run pair tables of the isotropic report `c, c, c, -c` (`c = p/d`) are the N-fold
//! convolutions of the single-run table; the two certificates are nonnegative on every
//! assignment of tallies and, paired with the tables, give the two caps; the two symmetric
//! joint families reproduce the two-run tables and are nonnegative exactly on
//! `p^2 + 4pd <= 3d^2`; the two three-run families, spread over the orbits of the sixteen
//! CHSH relabelings, reproduce eight times the three-run tables and are nonnegative exactly on
//! `p^3 + 3pd^2 <= 2d^3`; the n-run moments satisfy `M = (4d)^n`, `R = nM` and
//! `d P_s = s p R`; the n-run tables, rebuilt from run lists, extend the two- and three-run
//! tables and are 0 on wrong-parity cells; the square is the sum of two squares on every
//! assignment and pairs with the n-run tables to `2R(d^2 - 2p^2)`; the two- and three-run
//! joints extend by zero to joints of the n-run tables at `(4d, 4p)` and `(2d, 2p)`; and
//! `d^2 = 2p^2` has no solution for `d` up to 20000.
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
    // the single-run rung of DER-9161 is 2p <= d; both higher caps contain it and lie inside
    // 2p^2 < d^2, and the three-run cap lies inside the two-run cap (strictness: the fixtures above)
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

// ---------------------------------------------------------------------------------------
// Three runs: the converse. Two joints constant on the orbits of the sixteen relabelings
// that keep the CHSH sum; per-point weights are coefficient vectors on (d^3, d^2 p, d p^2, p^3)
// and reproduce eight times the three-run tables.

/// orbit representative, per-point coefficients (same numbers as `famLowTab` in Lean)
const FAM_LOW: [(Z4, [i64; 4]); 13] = [
    ([-3, -3, -3, -3], [0, 0, 4, 0]),
    ([-3, -3, -3, -1], [0, 6, 0, 0]),
    ([-3, -3, -1, -1], [3, 0, 0, 0]),
    ([-3, -3, 1, -3], [1, -2, 0, 0]),
    ([-3, -1, -3, -1], [2, 6, 36, -16]),
    ([-3, -1, -1, -1], [0, 15, -30, 0]),
    ([-3, -1, -1, 1], [0, 5, -20, 20]),
    ([-3, -1, -1, 3], [2, -10, 16, -8]),
    ([-3, -1, 1, -3], [4, -2, -24, 24]),
    ([-3, -1, 1, -1], [11, -16, 10, -20]),
    ([-3, -1, 1, 3], [0, 3, -6, 0]),
    ([-3, -1, 3, 1], [4, -16, 16, 0]),
    ([-1, -1, -1, -1], [22, 0, 44, 0]),
];
/// same for `famHighTab`
const FAM_HIGH: [(Z4, [i64; 4]); 9] = [
    ([-3, -3, -3, -1], [4, -2, -4, 12]),
    ([-3, -3, -1, -3], [4, -12, 12, -4]),
    ([-3, -3, -1, -1], [0, 30, -60, 20]),
    ([-3, -1, -3, -1], [-20, 72, 0, -32]),
    ([-3, -1, -3, 1], [2, -8, 8, 0]),
    ([-3, -1, -1, -1], [6, -30, 48, -24]),
    ([-3, -1, -1, 1], [2, -20, 32, 0]),
    ([-3, -1, 1, -1], [16, -24, 0, -8]),
    ([-1, -1, -1, -1], [16, 60, -72, 40]),
];

/// The signed coordinate permutations that keep the CHSH sum, found by search.
fn chsh_group() -> Vec<([usize; 4], [i64; 4])> {
    let mut out = Vec::new();
    let probe = grid(&[-1, 0, 1, 2]);
    let perms: Vec<[usize; 4]> = (0..4)
        .flat_map(|a| (0..4).flat_map(move |b| (0..4).flat_map(move |c| (0..4).map(move |d| [a, b, c, d]))))
        .filter(|p| {
            let mut s = *p;
            s.sort();
            s == [0, 1, 2, 3]
        })
        .collect();
    for perm in perms {
        for m in 0..16 {
            let sg: [i64; 4] = std::array::from_fn(|i| if m >> i & 1 == 1 { -1 } else { 1 });
            let act = |z: &Z4| -> Z4 { std::array::from_fn(|i| sg[i] * z[perm[i]]) };
            if probe.iter().all(|z| chsh(&act(z), |x| x) == chsh(z, |x| x)) {
                out.push((perm, sg));
            }
        }
    }
    out
}

/// Per-point weights of a family on the three-run grid.
fn spread(fam: &[(Z4, [i64; 4])]) -> std::collections::BTreeMap<Z4, [i64; 4]> {
    let group = chsh_group();
    assert_eq!(group.len(), 16);
    let mut w = std::collections::BTreeMap::new();
    for (rep, c) in fam {
        for (perm, sg) in &group {
            let z: Z4 = std::array::from_fn(|i| sg[i] * rep[perm[i]]);
            if let Some(old) = w.insert(z, *c) {
                assert_eq!(old, *c, "orbits overlap at {z:?}");
            }
        }
    }
    w
}

#[test]
fn three_run_families_reproduce_eight_times_the_tables() {
    let g = grid(&VALS3);
    for (name, fam) in [("low", &FAM_LOW[..]), ("high", &FAM_HIGH[..])] {
        let w = spread(fam);
        for k in CTXS {
            for &a in &VALS3 {
                for &b in &VALS3 {
                    for i in 0..4 {
                        let c: i64 = g.iter().filter(|z| z[k.0] == a && z[k.1] == b).map(|z| w.get(z).map_or(0, |c| c[i])).sum();
                        assert_eq!(c, 8 * tab3c(k.2, a, b)[i], "family {name}");
                    }
                }
            }
        }
    }
}

#[test]
fn three_run_joint_is_nonnegative_exactly_below_the_cubic_cap() {
    let g = grid(&VALS3);
    let (low, high) = (spread(&FAM_LOW), spread(&FAM_HIGH));
    let (mut glued, mut refused) = (0, 0);
    for d in 1..=60i64 {
        for p in 0..=d {
            let atoms = [d * d * d, d * d * p, d * p * p, p * p * p];
            let fam = if 2 * p <= d { &low } else { &high };
            let nonneg = g.iter().all(|z| ev(&fam.get(z).copied().unwrap_or([0; 4]), &atoms) >= 0);
            if 2 * p <= d {
                assert!(nonneg, "low family negative at d={d} p={p}");
            }
            assert_eq!(nonneg, three_run_cap(d, p), "d={d} p={p}");
            if nonneg {
                glued += 1;
                for k in CTXS {
                    for &a in &VALS3 {
                        for &b in &VALS3 {
                            let wsum = cell(&g, &|z| ev(&fam.get(z).copied().unwrap_or([0; 4]), &atoms), k, a, b);
                            assert_eq!(wsum, 8 * conv(3, d, p, k.2, a, b));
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

// ---------------------------------------------------------------------------------------
// Every number of runs: moments of the n-run tallies and the sum-of-two-squares pairing.

/// (M, R_A, R_B, P) = sum of w, w T_A^2, w T_B^2, w T_A T_B over all 4^n run lists.
fn moments(n: u32, d: i64, p: i64, s: i64) -> (i128, i128, i128, i128) {
    let (mut m, mut ra, mut rb, mut pp) = (0i128, 0i128, 0i128, 0i128);
    for mask in 0..(1u64 << (2 * n)) {
        let (mut ta, mut tb, mut w) = (0i128, 0i128, 1i128);
        for r in 0..n {
            let a = if mask >> (2 * r) & 1 == 1 { 1 } else { -1 };
            let b = if mask >> (2 * r + 1) & 1 == 1 { 1 } else { -1 };
            ta += a as i128;
            tb += b as i128;
            w *= (d + s * a * b * p) as i128;
        }
        m += w;
        ra += w * ta * ta;
        rb += w * tb * tb;
        pp += w * ta * tb;
    }
    (m, ra, rb, pp)
}

#[test]
fn n_run_moments_follow_the_square_moment() {
    for n in 1..=6u32 {
        for d in 1..=6i64 {
            for p in -d..=d {
                let (m1, r1, rb1, p1) = moments(n, d, p, 1);
                let (m2, r2, rb2, p2) = moments(n, d, p, -1);
                let (d, p) = (d as i128, p as i128);
                assert_eq!(m1, (4 * d).pow(n));
                assert_eq!((m1, r1, rb1), (m2, r2, rb2));
                assert_eq!(r1, rb1);
                assert_eq!(r1, n as i128 * m1);
                assert!(r1 > 0);
                assert_eq!(d * p1, p * r1);
                assert_eq!(d * p2, -p * r1);
                // the pairing of (dA0 - p(B0+B1))^2 + (dA1 - p(B0-B1))^2 with the four tables
                let v = d * d * r1 + 2 * p * p * rb1 - 2 * d * p * p1 // (A0,B0)
                    + 2 * p * p * rb1 - 2 * d * p * p1 // (A0,B1)
                    + d * d * r1 - 2 * d * p * p1 // (A1,B0)
                    + 2 * d * p * p2; // (A1,B1), sign -1
                assert_eq!(d * v, 2 * d * r1 * (d * d - 2 * p * p));
                assert_eq!(v >= 0, 2 * p * p <= d * d);
            }
        }
    }
}

/// n-run pair table at scale (4d)^n by enumeration of run lists.
/// The n-run table built the way the Lean `tabN` is: every list of n single-run outcome pairs
/// (`seqs`, grown by prepending one of the four `pairs`), its weight the product of
/// d + s*a*b*p (`wt`), kept when its tallies (`ta`, `tb`) are the requested values. This walks
/// lists recursively and does not share code with the bitmask `conv`.
fn tab_n(n: u32, d: i64, p: i64, s: i64, a_tot: i64, b_tot: i64) -> i64 {
    const PAIRS: [(i64, i64); 4] = [(1, 1), (1, -1), (-1, 1), (-1, -1)];
    fn seqs(n: u32) -> Vec<Vec<(i64, i64)>> {
        if n == 0 {
            return vec![Vec::new()];
        }
        let mut out = Vec::new();
        for &q in &PAIRS {
            for tail in seqs(n - 1) {
                let mut l = vec![q];
                l.extend(tail);
                out.push(l);
            }
        }
        out
    }
    let all = seqs(n);
    assert_eq!(all.len(), 4usize.pow(n));
    all.iter()
        .filter(|l| l.iter().map(|q| q.0).sum::<i64>() == a_tot && l.iter().map(|q| q.1).sum::<i64>() == b_tot)
        .map(|l| l.iter().map(|q| d + s * q.0 * q.1 * p).product::<i64>())
        .sum()
}

#[test]
fn n_run_tables_extend_the_two_and_three_run_tables() {
    for d in 1..=7i64 {
        for p in -d..=d {
            for k in CTXS {
                for &a in &VALS2 {
                    for &b in &VALS2 {
                        assert_eq!(16 * tab_n(2, d, p, k.2, a, b), ev(&tab2c(k.2, a, b), &[d * d, p * p, p * d]));
                    }
                }
                // on the Lean value list every integer in [-n, n] occurs; wrong-parity cells are 0
                for n in 1..=4u32 {
                    let n_i = n as i64;
                    for a in -n_i..=n_i {
                        for b in -n_i..=n_i {
                            let t = tab_n(n, d, p, k.2, a, b);
                            assert_eq!(t, conv(n, d, p, k.2, a, b));
                            if (a + n_i) % 2 != 0 || (b + n_i) % 2 != 0 {
                                assert_eq!(t, 0);
                            }
                        }
                    }
                }
                for &a in &VALS3 {
                    for &b in &VALS3 {
                        let atoms = [d * d * d, d * d * p, d * p * p, p * p * p];
                        assert_eq!(tab_n(3, d, p, k.2, a, b), ev(&tab3c(k.2, a, b), &atoms));
                    }
                }
            }
        }
    }
}

#[test]
fn two_p_squared_is_never_d_squared() {
    for d in 1..=20_000i64 {
        let target = d * d;
        if target % 2 == 0 {
            let half = target / 2;
            let r = (half as f64).sqrt() as i64;
            for q in (r - 2).max(0)..=r + 2 {
                assert_ne!(q * q, half, "d={d}");
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// The square on every assignment, and its pairing with the n-run tables.

/// `(d A0 - p(B0 + B1))^2 + (d A1 - p(B0 - B1))^2` written on the pair tables, as `KN` in
/// Lean: `d^2 a^2` in the contexts with `B0`, `2p^2 b^2` in the contexts with `A0`, and
/// `-2dps ab` in every context.
fn kn(d: i64, p: i64, k: (usize, usize, i64), a: i64, b: i64) -> i64 {
    let kx = if k.1 == 2 { d * d } else { 0 };
    let ky = if k.0 == 0 { 2 * p * p } else { 0 };
    let kz = -2 * d * p * k.2;
    kx * a * a + ky * b * b + kz * a * b
}

#[test]
fn the_square_on_every_assignment_and_its_pairing_with_the_n_run_tables() {
    // `sum_sq_form`, `cellForm_KN`: read through the indicator of every cell, as `cellForm`
    // reads it, the functional is the sum of two squares on every assignment of {-n, ..., n}^4.
    for n in 1..=3i64 {
        let vs: Vec<i64> = (-n..=n).collect();
        let g = grid(&vs);
        assert_eq!(g.len() as i64, (2 * n + 1).pow(4));
        for d in 1..=4i64 {
            for p in -d..=d {
                for z in &g {
                    let mut form = 0;
                    for k in CTXS {
                        for &a in &vs {
                            for &b in &vs {
                                if z[k.0] == a && z[k.1] == b {
                                    form += kn(d, p, k, a, b);
                                }
                            }
                        }
                    }
                    let [a0, a1, b0, b1] = *z;
                    let sq = (d * a0 - p * (b0 + b1)).pow(2) + (d * a1 - p * (b0 - b1)).pow(2);
                    assert_eq!(form, sq, "n={n} d={d} p={p} z={z:?}");
                    assert!(form >= 0);
                }
            }
        }
    }
    // `table_pairing`, `mom_KN`: the functional paired with the n-run tables (rebuilt from run
    // lists by `tab_n`) is, context by context, its moment over the run lists, and the four
    // contexts together give 2R(d^2 - 2p^2) with R = n(4d)^n.
    for n in 1..=4u32 {
        let n_i = n as i64;
        for d in 1..=5i64 {
            for p in -d..=d {
                let mut total: i128 = 0;
                for k in CTXS {
                    let mut on_tables: i128 = 0;
                    for a in -n_i..=n_i {
                        for b in -n_i..=n_i {
                            on_tables += kn(d, p, k, a, b) as i128 * tab_n(n, d, p, k.2, a, b) as i128;
                        }
                    }
                    let mut on_lists: i128 = 0;
                    for mask in 0..(1u32 << (2 * n)) {
                        let (mut ta, mut tb, mut w) = (0, 0, 1);
                        for r in 0..n {
                            let a = if mask >> (2 * r) & 1 == 1 { 1 } else { -1 };
                            let b = if mask >> (2 * r + 1) & 1 == 1 { 1 } else { -1 };
                            ta += a;
                            tb += b;
                            w *= d + k.2 * a * b * p;
                        }
                        on_lists += w as i128 * kn(d, p, k, ta, tb) as i128;
                    }
                    assert_eq!(on_tables, on_lists, "n={n} d={d} p={p} k={k:?}");
                    total += on_tables;
                }
                let (m, r, _, _) = moments(n, d, p, 1);
                assert_eq!(r, n as i128 * m);
                let (d, p) = (d as i128, p as i128);
                assert_eq!(total, 2 * r * (d * d - 2 * p * p), "n={n} d={d} p={p}");
                assert_eq!(total >= 0, 2 * p * p <= d * d);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// The two- and three-run rungs in the form of `all_runs_cap`: a joint on the right-parity
// grid extends by zero to {-n, ..., n}^4, with the tables `tabN` at (4d, 4p) and (2d, 2p).

#[test]
fn the_two_and_three_run_joints_extend_by_zero_to_n_run_joints() {
    // `zero_runs_glue`: at zero runs the only list is empty, so every table is 1 at (0, 0)
    // and the weight 1 on (0, 0, 0, 0) glues at every c, c = 1 included.
    for d in 1..=5i64 {
        for p in -d..=d {
            for k in CTXS {
                assert_eq!(tab_n(0, d, p, k.2, 0, 0), 1);
            }
        }
    }
    let on = |vs: &[i64], z: &Z4| z.iter().all(|x| vs.contains(x));
    // two runs
    let big2 = grid(&[-2, -1, 0, 1, 2]);
    let kept: Vec<Z4> = big2.iter().filter(|z| on(&VALS2, z)).copied().collect();
    assert_eq!(kept, grid(&VALS2), "the right-parity part of {{-2..2}}^4 is grid2, in order");
    let (mut glued_a, mut glued_b) = (0, 0);
    for d in 1..=8i64 {
        for p in 0..=d {
            if !two_run_cap(d, p) {
                continue;
            }
            let atoms = [d * d, p * p, p * d];
            let use_a = 3 * atoms[1] <= atoms[0];
            if use_a {
                glued_a += 1;
            } else {
                glued_b += 1;
            }
            let fam: fn(&Z4) -> [i64; 3] = if use_a { fam_a } else { fam_b };
            let w = |z: &Z4| if on(&VALS2, z) { ev(&fam(z), &atoms) } else { 0 };
            assert!(big2.iter().all(|z| w(z) >= 0));
            for k in CTXS {
                for a in -2..=2i64 {
                    for b in -2..=2i64 {
                        let t = tab_n(2, 4 * d, 4 * p, k.2, a, b);
                        assert_eq!(t, 16 * tab_n(2, d, p, k.2, a, b), "tabN_scale");
                        assert_eq!(cell(&big2, &w, k, a, b), t, "d={d} p={p} k={k:?} a={a} b={b}");
                    }
                }
            }
        }
    }
    // three runs
    let big3 = grid(&[-3, -2, -1, 0, 1, 2, 3]);
    let kept: Vec<Z4> = big3.iter().filter(|z| on(&VALS3, z)).copied().collect();
    assert_eq!(kept, grid(&VALS3), "the right-parity part of {{-3..3}}^4 is grid3, in order");
    let (low, high) = (spread(&FAM_LOW), spread(&FAM_HIGH));
    // the high family first occurs at (d, p) = (7, 4); d <= 9 also reaches (9, 5)
    let (mut glued_low, mut glued_high) = (0, 0);
    for d in 1..=9i64 {
        for p in 0..=d {
            if !three_run_cap(d, p) {
                continue;
            }
            let atoms = [d * d * d, d * d * p, d * p * p, p * p * p];
            let use_low = 2 * p <= d;
            if use_low {
                glued_low += 1;
            } else {
                glued_high += 1;
            }
            let fam = if use_low { &low } else { &high };
            let w = |z: &Z4| if on(&VALS3, z) { ev(&fam.get(z).copied().unwrap_or([0; 4]), &atoms) } else { 0 };
            assert!(big3.iter().all(|z| w(z) >= 0));
            for k in CTXS {
                for a in -3..=3i64 {
                    for b in -3..=3i64 {
                        let t = tab_n(3, 2 * d, 2 * p, k.2, a, b);
                        assert_eq!(t, 8 * tab_n(3, d, p, k.2, a, b), "tabN_scale");
                        assert_eq!(cell(&big3, &w, k, a, b), t, "d={d} p={p} k={k:?} a={a} b={b}");
                    }
                }
            }
        }
    }
    // every one of the four families is exercised
    assert!(glued_a > 0 && glued_b > 0, "famA {glued_a}, famB {glued_b}");
    assert_eq!((glued_low, glued_high), (29, 2), "famLow and famHigh");
}
