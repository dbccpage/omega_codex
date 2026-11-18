// Census and plane-wave check for the quadratic mass-keeping node. Integers only.
//
// An element of Z[z]/(z^p - 1) is a count vector n[j] = number of terms z^j.
// For p prime, the sum is zero in Z[z of exact order p] iff all n[j] are equal
// (the kernel of Z[x]/(x^p - 1) -> Z[z] is the multiples of 1 + x + ... + x^(p-1)).

use std::collections::HashSet;

fn md(a: i64, p: i64) -> usize {
    (((a % p) + p) % p) as usize
}

/// K(y, x) = z^(c(x - y)). By shift invariance, K K^dagger = p I iff for every s != 0
/// the pairing of row s with row 0, sum_x z^(c(x - s) - c(x)), has all counts equal.
fn mass_keeping(c: &[usize], p: usize) -> bool {
    let pi = p as i64;
    for s in 1..p {
        let mut n = vec![0u32; p];
        for x in 0..p {
            let e = c[md(x as i64 - s as i64, pi)] as i64 - c[x] as i64;
            n[md(e, pi)] += 1;
        }
        if n.iter().any(|&v| v != n[0]) {
            return false;
        }
    }
    true
}

fn quadratic_tables(p: usize) -> HashSet<Vec<usize>> {
    let pi = p as i64;
    let mut set = HashSet::new();
    for a in 1..pi {
        for b in 0..pi {
            for e in 0..pi {
                let t: Vec<usize> = (0..pi).map(|d| md(a * d * d + b * d + e, pi)).collect();
                set.insert(t);
            }
        }
    }
    set
}

/// Returns (all costs, mass keeping, quadratic, mass keeping and not quadratic,
/// quadratic and not mass keeping).
fn census(p: usize) -> (usize, usize, usize, usize, usize) {
    let quad = quadratic_tables(p);
    let total = p.pow(p as u32);
    let mut keep = 0;
    let mut keep_not_quad = 0;
    let mut c = vec![0usize; p];
    for code in 0..total {
        let mut r = code;
        for i in 0..p {
            c[i] = r % p;
            r /= p;
        }
        if mass_keeping(&c, p) {
            keep += 1;
            if !quad.contains(&c) {
                keep_not_quad += 1;
            }
        }
    }
    let quad_not_keep = quad.iter().filter(|t| !mass_keeping(t, p)).count();
    (total, keep, quad.len(), keep_not_quad, quad_not_keep)
}

fn rotate(v: &[u32], r: usize) -> Vec<u32> {
    let p = v.len();
    (0..p).map(|j| v[(j + p - r) % p]).collect()
}

/// Plane-wave law as an identity of count vectors in Z[x]/(x^p - 1):
/// sum_x z^(a(x-y)^2 + kx) = G(a) * z^(ky - w k^2), with 4aw = 1 mod p.
fn plane_wave_holds(p: usize) -> usize {
    let pi = p as i64;
    let mut checked = 0;
    for a in 1..pi {
        let w = (1..pi).find(|&w| md(4 * a * w, pi) == 1).unwrap();
        let mut g = vec![0u32; p];
        for x in 0..pi {
            g[md(a * x * x, pi)] += 1;
        }
        for k in 0..pi {
            for y in 0..pi {
                let mut lhs = vec![0u32; p];
                for x in 0..pi {
                    lhs[md(a * (x - y) * (x - y) + k * x, pi)] += 1;
                }
                let rhs = rotate(&g, md(k * y - w * k * k, pi));
                assert_eq!(lhs, rhs, "p={} a={} k={} y={}", p, a, k, y);
                checked += 1;
            }
        }
    }
    checked
}

#[test]
fn census_p3_p5_p7_mass_keeping_iff_quadratic() {
    assert_eq!(census(3), (27, 18, 18, 0, 0));
    assert_eq!(census(5), (3125, 100, 100, 0, 0));
    assert_eq!(census(7), (823543, 294, 294, 0, 0));
}

#[test]
fn quadratic_count_is_p_squared_times_p_minus_one() {
    for p in [3usize, 5, 7, 11, 13] {
        let q = quadratic_tables(p);
        assert_eq!(q.len(), p * p * (p - 1));
        // every quadratic cost keeps mass (the Lean theorem, spot-checked to p = 13)
        assert!(q.iter().all(|t| mass_keeping(t, p)));
    }
}

#[test]
fn plane_wave_law_p3_p5_p7_p11() {
    assert_eq!(plane_wave_holds(3), 2 * 9);
    assert_eq!(plane_wave_holds(5), 4 * 25);
    assert_eq!(plane_wave_holds(7), 6 * 49);
    assert_eq!(plane_wave_holds(11), 10 * 121);
}

/// Equality in Z[z] (z of exact order p, characteristic zero): the difference of the
/// count vectors is a constant vector.
fn zeq32(u: &[u32], v: &[u32]) -> bool {
    let d: Vec<i64> = u.iter().zip(v).map(|(&a, &b)| a as i64 - b as i64).collect();
    d.iter().all(|&t| t == d[0])
}

/// General cost c(d) = a d^2 + b d + e, component form, exact as count vectors:
/// (K e_k)(y) = sum_x z^(c(x - y) + kx) = G(a) * z^(ky + e - w(k + b)^2), 4aw = 1 mod p.
/// The vector form is K e_k = G(a) z^(e - w(k + b)^2) e_k; b = e = 0 gives z^(-wk^2).
fn plane_wave_general_holds(p: usize) -> usize {
    let pi = p as i64;
    let mut checked = 0;
    for a in 1..pi {
        let w = (1..pi).find(|&w| md(4 * a * w, pi) == 1).unwrap();
        let mut g = vec![0u32; p];
        for x in 0..pi { g[md(a * x * x, pi)] += 1; }
        for b in 0..pi { for e in 0..pi { for k in 0..pi { for y in 0..pi {
            let mut lhs = vec![0u32; p];
            for x in 0..pi {
                let d = x - y;
                lhs[md(a * d * d + b * d + e + k * x, pi)] += 1;
            }
            let rhs = rotate(&g, md(k * y + e - w * (k + b) * (k + b), pi));
            assert_eq!(lhs, rhs, "p={} a={} b={} e={} k={} y={}", p, a, b, e, k, y);
            checked += 1;
        }}}}
    }
    checked
}

#[test]
fn plane_wave_law_general_cost_p3_p5_p7() {
    assert_eq!(plane_wave_general_holds(3), 2 * 81);
    assert_eq!(plane_wave_general_holds(5), 4 * 625);
    assert_eq!(plane_wave_general_holds(7), 6 * 2401);
}

#[test]
fn doubled_spatial_factor_is_wrong() {
    // An earlier draft of the note printed K e_k = G(a) z^(ky - wk^2) e_k, which puts the
    // spatial factor in twice: component G(a) z^(2ky - wk^2). In Z[z] that disagrees with the
    // true component exactly when p does not divide ky. At p = 3, a = k = y = 1 the true
    // value is 1 + 2z and the doubled one is z(1 + 2z) = -2 - z.
    for &p in &[3usize, 5, 7] {
        let pi = p as i64;
        for a in 1..pi {
            let w = (1..pi).find(|&w| md(4 * a * w, pi) == 1).unwrap();
            let mut g = vec![0u32; p];
            for x in 0..pi { g[md(a * x * x, pi)] += 1; }
            for k in 0..pi { for y in 0..pi {
                let mut lhs = vec![0u32; p];
                for x in 0..pi { lhs[md(a * (x - y) * (x - y) + k * x, pi)] += 1; }
                let doubled = rotate(&g, md(2 * k * y - w * k * k, pi));
                assert_eq!(zeq32(&lhs, &doubled), md(k * y, pi) == 0, "p={} a={} k={} y={}", p, a, k, y);
            }}
        }
    }
    let mut lhs = vec![0u32; 3];
    for x in 0..3i64 { lhs[md((x - 1) * (x - 1) + x, 3)] += 1; }
    assert_eq!(lhs, vec![1, 2, 0]); // 1 + 2z
}

#[test]
fn rival_cubic_fails_at_p7() {
    // c(d) = d^3 on Z/7: not quadratic, and the census rejects it.
    let c: Vec<usize> = (0..7i64).map(|d| md(d * d * d, 7)).collect();
    assert!(!mass_keeping(&c, 7));
    // c(d) = d^2 keeps mass.
    let q: Vec<usize> = (0..7i64).map(|d| md(d * d, 7)).collect();
    assert!(mass_keeping(&q, 7));
}

/// At N = 9, z of exact order 9: a count vector sums to 0 iff it reduces to 0 mod
/// Phi_9 = 1 + x^3 + x^6 (kernel of Z[x]/(x^9 - 1) -> Z[z]).
fn is_zero9(n: &[i64]) -> bool {
    let mut v = n.to_vec();
    for j in (6..9).rev() {
        let c = v[j];
        v[j] -= c;
        v[j - 3] -= c;
        v[j - 6] -= c;
    }
    v.iter().all(|&t| t == 0)
}

fn keeps9(alpha: i64, beta: i64) -> bool {
    for s in 1..9i64 {
        let mut n = vec![0i64; 9];
        for x in 0..9i64 {
            let c = |d: i64| alpha * d * d + beta * d;
            n[md(c(x - s) - c(x), 9)] += 1;
        }
        if !is_zero9(&n) {
            return false;
        }
    }
    true
}

#[test]
fn n9_keeps_mass_iff_3_does_not_divide_alpha() {
    // Composite N = 9 does NOT by itself break mass keeping: what breaks it is 3 | 2 alpha.
    for alpha in 0..9i64 {
        for beta in 0..9i64 {
            assert_eq!(keeps9(alpha, beta), alpha % 3 != 0, "alpha={} beta={}", alpha, beta);
        }
    }
}

#[test]
fn n9_alpha_3_rows_0_3_pair_to_9() {
    // At N = 9 with alpha = 3 (3 | alpha): rows 0 and 3 pair to
    // sum_x z^(3(x-3)^2 - 3x^2) = sum_x z^(27 - 18x) = nine terms z^0 = 9, not 0.
    let mut n = vec![0u32; 9];
    for x in 0..9i64 {
        n[md(3 * (x - 3) * (x - 3) - 3 * x * x, 9)] += 1;
    }
    assert_eq!(n, vec![9, 0, 0, 0, 0, 0, 0, 0, 0]);
}
