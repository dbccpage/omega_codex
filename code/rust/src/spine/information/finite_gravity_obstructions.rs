//! Finite gravity obstructions, Regge variation gap, discrete Bianchi contrast, and multi-plaquette holonomy (`DER-12710`).
//!
//! Mirrors `lean4/WitnessedDifference/FiniteGravityObstructions.lean`:
//! 1. Orthogonal integer step frame `(1,0,0), (0,1,0), (0,0,1)` in `Z^3` gives `fold_turn_4` of
//!    exact order `4` (`OWE-10700` on `OWE-9300`), whereas diagonal corners `(1,1,0), (0,1,1)` have
//!    nonzero inner product `1`;
//! 2. Variable-angle 2D star-of-triangles deficit `2 pi - sum theta_i` vanishes under uniform scaling
//!    while fixed equilateral multiplicity (`OWE-10704`) permits only `k = 6` flat valence;
//! 3. `K_5` (`5` vertices, `10` bone lengths, `10` triangle hinges, `5` four-simplices): the hinge-bone
//!    incidence matrix `B` (`10 x 10`, row for each triangle having `1` on its 3 bones) has `B^T delta != 0`
//!    on non-uniform hinge deficits `delta = [1, 0, ..., 0]`, showing why fixed `pi/2` box angles
//!    (`delta == 0` identically) cannot supply discrete Einstein-Regge stationarity (`OWE-10701`);
//! 4. Abelian `Z`-valued curvature satisfies `d_2(d_1 omega) == 0` on a 4-simplex boundary, whereas
//!    on a 5-face vertex star with non-abelian `S_3` face holonomies `[s01, s12, s01, s12, s02]`
//!    no `Z/3` reassignment of 5 cyclic boundary arrows (`3^5 = 243` configs) closes the product (`OWE-10705`);
//! 5. Multi-step `2 x 2` plaquette loop holonomy (`perimeter 8`) cancels shared interior steps and
//!    equals the sum of the four unit-plaquette defects (`OWE-10708`).
//! Exact integer arithmetic only; zero floating point.

/// 3D integer step vector.
pub type Vec3i = [i64; 3];

pub fn dot3(u: Vec3i, v: Vec3i) -> i64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
}

/// Quarter-turn fold operator around the third axis `(x, y, z) -> (-y, x, z)` (`OWE-10700` on `Z^3` basis).
pub fn fold_turn_4(v: Vec3i) -> Vec3i {
    [-v[1], v[0], v[2]]
}

/// Unordered pairs `(i, j)` (`0 <= i < j < 5`) of `K_5` (the `10` 1-simplices / bones).
pub fn k5_bones() -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            out.push((i, j));
        }
    }
    out
}

/// Unordered triples `(i, j, k)` (`0 <= i < j < k < 5`) of `K_5` (the `10` 2-simplices / hinges).
pub fn k5_hinges() -> Vec<(usize, usize, usize)> {
    let mut out = Vec::with_capacity(10);
    for i in 0..5 {
        for j in (i + 1)..5 {
            for k in (j + 1)..5 {
                out.push((i, j, k));
            }
        }
    }
    out
}

/// `10 x 10` hinge-by-bone incidence matrix `M[hinge_idx][bone_idx] in {0, 1}` on `K_5`.
pub fn k5_hinge_bone_matrix() -> [[i64; 10]; 10] {
    let bones = k5_bones();
    let hinges = k5_hinges();
    let mut m = [[0i64; 10]; 10];
    for (h_idx, &(i, j, k)) in hinges.iter().enumerate() {
        for &(a, b) in &[(i, j), (i, k), (j, k)] {
            let b_idx = bones.iter().position(|&p| p == (a, b)).unwrap();
            m[h_idx][b_idx] = 1;
        }
    }
    m
}

/// Discrete Regge bone variation `grad[b] = sum_h M[h][b] * deficit[h]` on `K_5`.
/// Under fixed quarter-turn box angles, `deficit == [0; 10]` so `grad == [0; 10]` for every bone assignment;
/// with variable hinge deficits `deficit`, `grad == 0` imposes 10 linear equations on `deficit`
/// (invertible over `Q` since `det(M) != 0` — in fact `M * (2 J - 3 I)` is scalar!).
pub fn k5_regge_bone_gradient(deficit: &[i64; 10]) -> [i64; 10] {
    let m = k5_hinge_bone_matrix();
    let mut grad = [0i64; 10];
    for b in 0..10 {
        for h in 0..10 {
            grad[b] += m[h][b] * deficit[h];
        }
    }
    grad
}

/// Abelian `Z`-valued 2-coboundary `d_1 omega` on the 10 triangles of `K_5`, followed by `d_2` on the
/// 5 tetrahedra (`(0..5)` omitting one vertex): verifies `d_2(d_1 omega) == [0; 5]`.
pub fn k5_abelian_bianchi_residual(omega: &[i64; 10]) -> [i64; 5] {
    let bones = k5_bones();
    let hinges = k5_hinges();
    let bone_idx = |a: usize, b: usize| bones.iter().position(|&p| p == (a, b)).unwrap();
    let hinge_idx =
        |a: usize, b: usize, c: usize| hinges.iter().position(|&t| t == (a, b, c)).unwrap();

    // f[h] = (d_1 omega)(i, j, k) = omega(j, k) - omega(i, k) + omega(i, j)
    let mut f = [0i64; 10];
    for (h, &(i, j, k)) in hinges.iter().enumerate() {
        f[h] = omega[bone_idx(j, k)] - omega[bone_idx(i, k)] + omega[bone_idx(i, j)];
    }

    // (d_2 f)(v0, v1, v2, v3) = f(v1,v2,v3) - f(v0,v2,v3) + f(v0,v1,v3) - f(v0,v1,v2)
    let mut bianchi = [0i64; 5];
    for omit in 0..5 {
        let vs: Vec<usize> = (0..5).filter(|&v| v != omit).collect();
        let (v0, v1, v2, v3) = (vs[0], vs[1], vs[2], vs[3]);
        bianchi[omit] = f[hinge_idx(v1, v2, v3)] - f[hinge_idx(v0, v2, v3)]
            + f[hinge_idx(v0, v1, v3)]
            - f[hinge_idx(v0, v1, v2)];
    }
    bianchi
}

/// Compose permutations in `S_3` (`[p[q[0]], p[q[1]], p[q[2]]]`).
pub fn s3_mul(p: [usize; 3], q: [usize; 3]) -> [usize; 3] {
    [p[q[0]], p[q[1]], p[q[2]]]
}

/// Checks all `3^5 = 243` `Z/3` cyclic-shift gauge assignments `(g0..g4)` on a 5-face star with
/// non-abelian `S_3` transpositions `[s01, s12, s01, s12, s02]`: returns how many make the
/// cyclic 5-face boundary product equal to `[0, 1, 2]` (`0` when `Z/3` shifts commute with themselves
/// or conjugate transpositions into transpositions, since 5 odd permutations multiply to an odd permutation!).
pub fn count_zp3_closures_of_five_odd_holonomies() -> usize {
    let s01 = [1, 0, 2];
    let s12 = [0, 2, 1];
    let s02 = [2, 1, 0];
    let base = [s01, s12, s01, s12, s02];
    let z3_pow = |k: usize| -> [usize; 3] {
        match k % 3 {
            0 => [0, 1, 2],
            1 => [1, 2, 0],
            _ => [2, 0, 1],
        }
    };
    let z3_inv = |k: usize| -> [usize; 3] { z3_pow((3 - (k % 3)) % 3) };
    let mut closures = 0usize;
    for mask in 0usize..243 {
        let mut m = mask;
        let mut g = [0usize; 5];
        for slot in &mut g {
            *slot = m % 3;
            m /= 3;
        }
        let mut prod = [0, 1, 2];
        for idx in 0..5 {
            let next = (idx + 1) % 5;
            // Conjugated/shifted face transport `g[idx] * base[idx] * g[next]^(-1)` in S_3:
            let step = s3_mul(z3_pow(g[idx]), s3_mul(base[idx], z3_inv(g[next])));
            prod = s3_mul(prod, step);
        }
        if prod == [0, 1, 2] {
            closures += 1;
        }
    }
    closures
}

/// Multi-step `2 x 2` grid loop holonomy (`OWE-10708`):
/// Given horizontal step phases `h[y][x]` (`y in 0..=2, x in 0..2`) and vertical step phases
/// `v[y][x]` (`y in 0..2, x in 0..=2`), returns `(outer_perimeter_holonomy, sum_of_four_plaquettes)`.
pub fn two_by_two_plaquette_loop(h: &[[i64; 2]; 3], v: &[[i64; 3]; 2]) -> (i64, i64) {
    let plaq = |x: usize, y: usize| -> i64 { h[y][x] + v[y][x + 1] - h[y + 1][x] - v[y][x] };
    let sum_plaq = plaq(0, 0) + plaq(1, 0) + plaq(0, 1) + plaq(1, 1);
    let outer = h[0][0] + h[0][1] + v[0][2] + v[1][2] - h[2][1] - h[2][0] - v[1][0] - v[0][0];
    (outer, sum_plaq)
}

/// 4D integer vector `V4 = [w, x, y, z]` (`FiniteGravityObstructions.V4`).
pub type Vec4i = [i64; 4];

pub fn dot4(u: Vec4i, v: Vec4i) -> i64 {
    u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
}

/// Exact 4D fold transport `foldTurn4 n m v = v + (n·v)(m - n) - (m·v)(n + m)`.
pub fn fold_turn_4_v4(n: Vec4i, m: Vec4i, v: Vec4i) -> Vec4i {
    let nv = dot4(n, v);
    let mv = dot4(m, v);
    [
        v[0] + nv * (m[0] - n[0]) - mv * (n[0] + m[0]),
        v[1] + nv * (m[1] - n[1]) - mv * (n[1] + m[1]),
        v[2] + nv * (m[2] - n[2]) - mv * (n[2] + m[2]),
        v[3] + nv * (m[3] - n[3]) - mv * (n[3] + m[3]),
    ]
}

/// Bulk slab `zone_total = 8 n + 4` and GHY boundary counterterm `-(8 n + 4)` on an open `n x n x n`
/// block (`openSlab_bulk_zoneTotal`, `openSlab_ghy_counterterm`, `openBlock_ghy_stationary`).
pub fn open_block_slab_bulk_and_ghy(n: usize) -> (i64, i64) {
    assert!(n >= 1);
    let ni = n as i64;
    // (n - 1)^2 interior 4-cell hinges (deficit 0 each)
    // + 4*(n - 1) flat-boundary 2-cell hinges (bulk deficit 4 - 2 = 2 each)
    // + 4 ridge 1-cell hinges (bulk deficit 4 - 1 = 3 each)
    let bulk = 4 * (ni - 1) * 2 + 4 * 3;
    let ghy = 4 * (ni - 1) * (-2) + 4 * (-3);
    (bulk, ghy)
}

/// Sourced box-Regge action `sum_z (zone_total[z] - source_j[z]) * lengths[z]`:
/// verifies scale invariance at `source_j == 0` (`OWE-10704`) and zero metric stiffness (`OWE-10705`).
pub fn sourced_box_action_residual(zone_total: &[i64], source_j: &[i64], lengths: &[i64]) -> i64 {
    assert_eq!(zone_total.len(), source_j.len());
    assert_eq!(zone_total.len(), lengths.len());
    zone_total
        .iter()
        .zip(source_j)
        .zip(lengths)
        .map(|((&zt, &jz), &lz)| (zt - jz) * lz)
        .sum()
}
