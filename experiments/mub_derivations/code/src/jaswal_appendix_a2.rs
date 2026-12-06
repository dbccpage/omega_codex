//! Independent exact zero-float `Q(zeta_24)` verifier for Jaswal Appendix A.2
//! Exception #3 (the computation after Proposition 9.9 on the second triplet of
//! McNulty–Weigert [34, Theorem 3], equivalent to Noah Erlwein's `alpha = 0`
//! Szöllősi two-circulant triplet `T_1`).
//!
//! Verifies in exact `Cyc24` arithmetic (zero floats):
//! 1. Exact MUB triplet validity for `T_{MW,2}`, `T_{MW,1}`, and `T_Sz(alpha = 0)`.
//! 2. Exhaustive `36 × 5! = 4,320` dephasing classification of all three cyclic
//!    transitions `M01, M12, M20` against `F^T(x, y)` and `F(x, y)` (confirming
//!    `M01 = F_6`, `M12` matches `F^T` at exactly the 24 points `x, y in mu_6, xy != ±1`
//!    and `F` at 0 points, `M20` matches `F` at those exact 24 points and `F^T` at 0 points,
//!    with ZERO matches to `(1, 1)` for `M12` and `M20`, even though all 3 Haagerup sets
//!    equal `mu_6`).
//! 3. Explicit monomial witnesses to `F^T(e^{i pi/3}, 1)` / `F(e^{i pi/3}, 1)` and to
//!    Jaswal Eq. (1.3)/(1.4) signed-adjoint two-circulant matrices (Property P).
//! 4. Explicit permutational unitary equivalence `T_Sz(alpha = 0) ~ T_{MW,2}` via
//!    `U = diag(1, -i) tensor I_3`.
//! 5. Strict antiunitary non-equivalence `T_{MW,2} !~ T_{MW,1}` via the `F_6`-transition
//!    count invariant (`1` vs `3`), together with the honest 216-entry Hadamard cube check
//!    recording that ALL 216 entries of BOTH `T_{MW,1}` and `T_{MW,2}` satisfy `w_{jkl}^{24} = 6^{12}`.
//!
//! AuthorityEffect: None.

use crate::arithmetic::cyclotomic::Cyc24;
use crate::arithmetic::enumeration::next_permutation;
use crate::arithmetic::rational::rq;
use serde::Serialize;
use std::collections::HashSet;

/// AuthorityEffect constant carried by all report structs in this module.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Exact `6x6` matrix over `Q(zeta_24)`.
pub type Mat6 = [[Cyc24; 6]; 6];

/// Summary of exhaustive `F^T(x, y)` / `F(x, y)` dephasing matches and Haagerup set
/// for a single `6x6` cyclic transition matrix.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TransitionFourierMatches {
    pub ft_match_count: usize,
    pub f_match_count: usize,
    pub matches_f6: bool,
    pub matches_expected_24_mu6_ft: bool,
    pub matches_expected_24_mu6_f: bool,
    pub haagerup_set_size: usize,
    pub haagerup_subset_mu6: bool,
}

/// Complete exact verification report for Jaswal Appendix A.2 Exception #3.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JaswalAppendixA2Report {
    pub authority_effect: &'static str,
    pub mw2_triplet_valid: bool,
    pub mw1_triplet_valid: bool,
    pub szollosi_alpha0_triplet_valid: bool,
    pub mw2_m01: TransitionFourierMatches,
    pub mw2_m12: TransitionFourierMatches,
    pub mw2_m20: TransitionFourierMatches,
    pub mw2_f6_transition_count: usize,
    pub mw1_f6_transition_count: usize,
    pub mw2_m12_matches_ft_e_ipi3_1: bool,
    pub mw2_m20_matches_f_e_ipi3_1: bool,
    pub mw2_m12_two_circulant_13_14_verified: bool,
    pub mw2_m20_two_circulant_13_14_verified: bool,
    pub mw2_has_property_p: bool,
    pub mw2_unitarily_equivalent_to_szollosi_alpha0: bool,
    pub mw2_antiunitarily_inequivalent_to_mw1: bool,
    pub mw1_cube_24th_roots_count: usize,
    pub mw2_cube_24th_roots_count: usize,
    pub accepted: bool,
}

fn sqrt6() -> Cyc24 {
    Cyc24::sqrt2().mul(&Cyc24::sqrt3())
}

fn inv_sqrt6() -> Cyc24 {
    sqrt6().scale_rat(&rq(1, 6))
}

fn norm_sq(z: &Cyc24) -> Cyc24 {
    z.mul(&z.conj())
}

fn is_unimodular(z: &Cyc24) -> bool {
    norm_sq(z) == Cyc24::one()
}

fn is_valid_perm6(p: &[usize; 6]) -> bool {
    let mut seen = [false; 6];
    for &idx in p {
        if idx >= 6 || seen[idx] {
            return false;
        }
        seen[idx] = true;
    }
    true
}

fn is_unimodular_matrix(m: &Mat6) -> bool {
    m.iter().all(|row| row.iter().all(is_unimodular))
}

fn pow_u32(base: &Cyc24, mut exp: u32) -> Cyc24 {
    let mut acc = Cyc24::one();
    let mut cur = base.clone();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&cur);
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.mul(&cur);
        }
    }
    acc
}

fn mat_adj(m: &Mat6) -> Mat6 {
    std::array::from_fn(|i| std::array::from_fn(|j| m[j][i].conj()))
}

fn mat_transpose(m: &Mat6) -> Mat6 {
    std::array::from_fn(|i| std::array::from_fn(|j| m[j][i].clone()))
}

fn mat_mul(a: &Mat6, b: &Mat6) -> Mat6 {
    std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            let mut acc = Cyc24::zero();
            for k in 0..6 {
                acc = acc.add(&a[i][k].mul(&b[k][j]));
            }
            acc
        })
    })
}

fn mat_scale(m: &Mat6, scalar: &Cyc24) -> Mat6 {
    std::array::from_fn(|i| std::array::from_fn(|j| m[i][j].mul(scalar)))
}

/// Exact complex Hadamard verification: every entry unimodular and `M^* M = 6 I_6`.
pub fn is_complex_hadamard_6(m: &Mat6) -> bool {
    for row in m {
        for entry in row {
            if !is_unimodular(entry) {
                return false;
            }
        }
    }
    let gram = mat_mul(&mat_adj(m), m);
    let six = Cyc24::from_int(6);
    for (i, row) in gram.iter().enumerate() {
        for (j, entry) in row.iter().enumerate() {
            let expected = if i == j { &six } else { &Cyc24::zero() };
            if entry != expected {
                return false;
            }
        }
    }
    true
}

/// Compute cyclic transition `M_{12} = (1/sqrt(6)) B1^* B2` for unnormalized Hadamards `B1, B2`.
pub fn transition_matrix(b1: &Mat6, b2: &Mat6) -> Mat6 {
    mat_scale(&mat_mul(&mat_adj(b1), b2), &inv_sqrt6())
}

/// Verify `(I_6, B1/sqrt(6), B2/sqrt(6))` is an exact 3-MUB triplet in `Q(zeta_24)`.
pub fn is_valid_mub_triplet(b1: &Mat6, b2: &Mat6) -> bool {
    is_complex_hadamard_6(b1)
        && is_complex_hadamard_6(b2)
        && is_complex_hadamard_6(&transition_matrix(b1, b2))
}

/// Standard Fourier matrix `F_6 = F^T(1, 1)` with entry `(3a+b, 3c+k) = (-1)^{ac} omega^{-bk}`.
pub fn f6_matrix() -> Mat6 {
    fourier_transpose_matrix(&Cyc24::one(), &Cyc24::one())
}

/// Tensor Fourier matrix `H_0 = F_2 tensor F_3` with entry `(3a+b, 3c+k) = (-1)^{ac} omega^{+bk}`.
pub fn h0_matrix() -> Mat6 {
    std::array::from_fn(|r| {
        let a = (r / 3) as i32;
        let b = (r % 3) as i32;
        std::array::from_fn(|c| {
            let cc = (c / 3) as i32;
            let k = (c % 3) as i32;
            Cyc24::zeta24(12 * a * cc + 8 * b * k)
        })
    })
}

/// Parametric Fourier family `F^T(x, y)` (Jaswal Eq. (1.1)).
pub fn fourier_transpose_matrix(x: &Cyc24, y: &Cyc24) -> Mat6 {
    let e = [Cyc24::one(), x.clone(), y.clone()];
    std::array::from_fn(|r| {
        let a = (r / 3) as i32;
        let b = r % 3;
        std::array::from_fn(|c| {
            let cc = (c / 3) as i32;
            let k = (c % 3) as i32;
            let base = Cyc24::zeta24(12 * a * cc - 8 * (b as i32) * k);
            if cc == 1 {
                base.mul(&e[b])
            } else {
                base
            }
        })
    })
}

/// Parametric Fourier transpose family `F(x, y) = (F^T(x, y))^T`.
pub fn fourier_matrix(x: &Cyc24, y: &Cyc24) -> Mat6 {
    mat_transpose(&fourier_transpose_matrix(x, y))
}

fn hy_entry(r: usize, c: usize) -> Cyc24 {
    // H_y = diag(1, omega, omega) * F_3
    let diag_exp = if r == 0 { 0 } else { 8 };
    Cyc24::zeta24(diag_exp + 8 * (r as i32) * (c as i32))
}

fn hw_entry(r: usize, c: usize) -> Cyc24 {
    // H_w = diag(1, omega^2, omega^2) * F_3
    let diag_exp = if r == 0 { 0 } else { 16 };
    Cyc24::zeta24(diag_exp + 8 * (r as i32) * (c as i32))
}

/// First McNulty–Weigert third basis `K_{MW,1} = Y_2 tensor H_y` (Noah's `T_0`, Jaswal's `T_3`).
pub fn k_mw1_matrix() -> Mat6 {
    let i_unit = Cyc24::i();
    let neg_i = i_unit.neg();
    std::array::from_fn(|r| {
        let rb = r / 3;
        let rt = r % 3;
        std::array::from_fn(|c| {
            let cb = c / 3;
            let ct = c % 3;
            let qutrit = hy_entry(rt, ct);
            match (rb, cb) {
                (0, _) => qutrit,
                (1, 0) => i_unit.mul(&qutrit),
                _ => neg_i.mul(&qutrit),
            }
        })
    })
}

/// Second McNulty–Weigert third basis `K_{MW,2}` (`|0_y> tensor H_y`, `|1_y> tensor H_w`;
/// Jaswal Appendix A.2 Exception #3 / Noah's `T_1`).
pub fn k_mw2_matrix() -> Mat6 {
    let i_unit = Cyc24::i();
    let neg_i = i_unit.neg();
    std::array::from_fn(|r| {
        let rb = r / 3;
        let rt = r % 3;
        std::array::from_fn(|c| {
            let cb = c / 3;
            let ct = c % 3;
            let qutrit = if cb == 0 {
                hy_entry(rt, ct)
            } else {
                hw_entry(rt, ct)
            };
            match (rb, cb) {
                (0, _) => qutrit,
                (1, 0) => i_unit.mul(&qutrit),
                _ => neg_i.mul(&qutrit),
            }
        })
    })
}

/// Build a signed-adjoint two-circulant `6x6` matrix `[[A, B], [B^*, -A^*]]`
/// from first rows `a_row` and `b_row` (`circ(v)[r, c] = v[(c + 3 - r) % 3]`).
pub fn signed_adjoint_two_circulant(a_row: &[Cyc24; 3], b_row: &[Cyc24; 3]) -> Mat6 {
    std::array::from_fn(|r| {
        std::array::from_fn(|c| match (r < 3, c < 3) {
            (true, true) => a_row[(c + 3 - r) % 3].clone(),
            (true, false) => b_row[((c - 3) + 3 - r) % 3].clone(),
            (false, true) => b_row[((r - 3) + 3 - c) % 3].conj(),
            (false, false) => a_row[((r - 3) + 3 - (c - 3)) % 3].conj().neg(),
        })
    })
}

/// Noah's `alpha = 0` Szöllősi two-circulant basis `S_sz` (`A = circ(1, w^2, w^2)`, `C = A^*`).
pub fn szollosi_alpha0_s_matrix() -> Mat6 {
    let one = Cyc24::one();
    let w = Cyc24::zeta3();
    let w2 = Cyc24::zeta3_pow(2);
    let a_row = [one.clone(), w2.clone(), w2];
    let c_row = [one, w.clone(), w];
    signed_adjoint_two_circulant(&a_row, &c_row)
}

/// Noah's `alpha = 0` Szöllősi companion basis `B_{2, sz} = Y_2 tensor F_3`.
pub fn szollosi_alpha0_b2_matrix() -> Mat6 {
    let i_unit = Cyc24::i();
    let neg_i = i_unit.neg();
    std::array::from_fn(|r| {
        let rb = r / 3;
        let rt = r % 3;
        std::array::from_fn(|c| {
            let cb = c / 3;
            let ct = c % 3;
            let f3 = Cyc24::zeta24(8 * (rt as i32) * (ct as i32));
            match (rb, cb) {
                (0, _) => f3,
                (1, 0) => i_unit.mul(&f3),
                _ => neg_i.mul(&f3),
            }
        })
    })
}

/// Exact Haagerup set `{ M_{ij} M_{kl} conj(M_{il}) conj(M_{kj}) }`.
pub fn haagerup_set(m: &Mat6) -> HashSet<Cyc24> {
    let mut set = HashSet::new();
    for i in 0..6 {
        for j in 0..6 {
            for k in 0..6 {
                for l in 0..6 {
                    let val = m[i][j]
                        .mul(&m[k][l])
                        .mul(&m[i][l].conj())
                        .mul(&m[k][j].conj());
                    set.insert(val);
                }
            }
        }
    }
    set
}

fn mu6_set() -> HashSet<Cyc24> {
    (0..6).map(|k| Cyc24::zeta24(4 * k)).collect()
}

fn expected_24_mu6_pairs() -> HashSet<(Cyc24, Cyc24)> {
    let one = Cyc24::one();
    let neg_one = one.neg();
    let mut out = HashSet::new();
    for a in 0..6 {
        let x = Cyc24::zeta24(4 * a);
        for b in 0..6 {
            let y = Cyc24::zeta24(4 * b);
            let xy = x.mul(&y);
            if xy != one && xy != neg_one {
                out.insert((x.clone(), y));
            }
        }
    }
    out
}

/// Exhaustive `36 × 5! = 4,320` dephasing search returning EVERY exact pair `(x, y)`
/// for which `M` is monomially equivalent to `F^T(x, y)`.
pub fn exhaustive_ft_matches(m: &Mat6) -> HashSet<(Cyc24, Cyc24)> {
    if !is_unimodular_matrix(m) {
        return HashSet::new();
    }
    let one = Cyc24::one();
    let neg_one = one.neg();
    let w = Cyc24::zeta3();
    let w2 = Cyc24::zeta3_pow(2);
    let mut matches = HashSet::new();

    for r0 in 0..6 {
        let rem_rows: [usize; 5] = {
            let mut arr = [0usize; 5];
            let mut idx = 0;
            for r in 0..6 {
                if r != r0 {
                    arr[idx] = r;
                    idx += 1;
                }
            }
            arr
        };
        for c0 in 0..6 {
            // Dephase M with anchor (r0, c0) so row r0 and col c0 become all-ones.
            let m_r0_c0 = &m[r0][c0];
            let n: Mat6 = std::array::from_fn(|i| {
                let conj_i_c0 = m[i][c0].conj();
                std::array::from_fn(|j| m[i][j].mul(m_r0_c0).mul(&conj_i_c0).mul(&m[r0][j].conj()))
            });

            let mut rem_cols: [usize; 5] = {
                let mut arr = [0usize; 5];
                let mut idx = 0;
                for c in 0..6 {
                    if c != c0 {
                        arr[idx] = c;
                        idx += 1;
                    }
                }
                arr
            };

            loop {
                let [c1, c2, c3, c4, c5] = rem_cols;
                let mut has_r3 = false;
                let mut x_rows: [usize; 2] = [0, 0];
                let mut x_count = 0usize;
                let mut y_rows: [usize; 2] = [0, 0];
                let mut y_count = 0usize;
                let mut ok = true;

                for &r in &rem_rows {
                    let v1 = &n[r][c1];
                    let v2 = &n[r][c2];
                    if v1 == &one && v2 == &one {
                        if !has_r3
                            && n[r][c3] == neg_one
                            && n[r][c4] == neg_one
                            && n[r][c5] == neg_one
                        {
                            has_r3 = true;
                        } else {
                            ok = false;
                            break;
                        }
                    } else if v1 == &w2 && v2 == &w {
                        if x_count < 2 {
                            x_rows[x_count] = r;
                            x_count += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    } else if v1 == &w && v2 == &w2 {
                        if y_count < 2 {
                            y_rows[y_count] = r;
                            y_count += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    } else {
                        ok = false;
                        break;
                    }
                }

                if ok && has_r3 && x_count == 2 && y_count == 2 {
                    let rx0 = x_rows[0];
                    let rx1 = x_rows[1];
                    let x = n[rx0][c3].clone();
                    let neg_x = x.neg();
                    let x_valid = n[rx0][c4] == x.mul(&w2)
                        && n[rx0][c5] == x.mul(&w)
                        && n[rx1][c3] == neg_x
                        && n[rx1][c4] == neg_x.mul(&w2)
                        && n[rx1][c5] == neg_x.mul(&w);

                    if x_valid {
                        let ry0 = y_rows[0];
                        let ry1 = y_rows[1];
                        let y = n[ry0][c3].clone();
                        let neg_y = y.neg();
                        let y_valid = n[ry0][c4] == y.mul(&w)
                            && n[ry0][c5] == y.mul(&w2)
                            && n[ry1][c3] == neg_y
                            && n[ry1][c4] == neg_y.mul(&w)
                            && n[ry1][c5] == neg_y.mul(&w2);

                        if y_valid {
                            matches.insert((x.clone(), y.clone()));
                            matches.insert((neg_x.clone(), y.clone()));
                            matches.insert((x, neg_y.clone()));
                            matches.insert((neg_x, neg_y));
                        }
                    }
                }

                if !next_permutation(&mut rem_cols) {
                    break;
                }
            }
        }
    }

    matches
}

/// Classify a transition matrix exhaustively against `F^T(x, y)`, `F(x, y)`, `F_6`, and `mu_6`.
pub fn classify_transition(m: &Mat6) -> TransitionFourierMatches {
    let ft_matches = exhaustive_ft_matches(m);
    let f_matches = exhaustive_ft_matches(&mat_transpose(m));
    let f6_key = (Cyc24::one(), Cyc24::one());
    let expected_24 = expected_24_mu6_pairs();
    let hset = haagerup_set(m);
    let mu6 = mu6_set();
    let haagerup_subset_mu6 = hset.is_subset(&mu6);

    TransitionFourierMatches {
        ft_match_count: ft_matches.len(),
        f_match_count: f_matches.len(),
        matches_f6: ft_matches.contains(&f6_key) || f_matches.contains(&f6_key),
        matches_expected_24_mu6_ft: ft_matches == expected_24,
        matches_expected_24_mu6_f: f_matches == expected_24,
        haagerup_set_size: hset.len(),
        haagerup_subset_mu6,
    }
}

/// Check exact monomial equivalence `D1 * M[rp, cp] * D2 == target` using `zeta_24` diagonal phases.
pub fn verify_monomial_witness_z24(
    m: &Mat6,
    target: &Mat6,
    row_perm: [usize; 6],
    col_perm: [usize; 6],
    d1_z24: [i32; 6],
    d2_z24: [i32; 6],
) -> bool {
    if !is_valid_perm6(&row_perm) || !is_valid_perm6(&col_perm) {
        return false;
    }
    for r in 0..6 {
        let d1 = Cyc24::zeta24(d1_z24[r]);
        for c in 0..6 {
            let d2 = Cyc24::zeta24(d2_z24[c]);
            let lhs = d1.mul(&m[row_perm[r]][col_perm[c]]).mul(&d2);
            if lhs != target[r][c] {
                return false;
            }
        }
    }
    true
}

/// Verify that dephasing `M[row_perm, col_perm]` (normalizing row 0 and col 0 to 1)
/// equals `target` entry-for-entry.
/// Fails closed unless `row_perm` and `col_perm` are bijections on `0..6` and
/// both `m` and `target` are entrywise unimodular.
pub fn verify_dephased_permutation_witness(
    m: &Mat6,
    target: &Mat6,
    row_perm: [usize; 6],
    col_perm: [usize; 6],
) -> bool {
    if !is_valid_perm6(&row_perm)
        || !is_valid_perm6(&col_perm)
        || !is_unimodular_matrix(m)
        || !is_unimodular_matrix(target)
    {
        return false;
    }
    let r0 = row_perm[0];
    let c0 = col_perm[0];
    let anchor = &m[r0][c0];
    for r in 0..6 {
        let rr = row_perm[r];
        let conj_r_c0 = m[rr][c0].conj();
        for c in 0..6 {
            let cc = col_perm[c];
            let lhs = m[rr][cc].mul(anchor).mul(&conj_r_c0).mul(&m[r0][cc].conj());
            if lhs != target[r][c] {
                return false;
            }
        }
    }
    true
}

/// Check if `src` is monomially equivalent to `target` over ALL `36 × 5!` dephasings.
/// Fails closed unless both `src` and `target` are entrywise unimodular and `target`
/// is dephased (row `0` and column `0` all equal to `1`).
pub fn is_monomially_equivalent_to_dephased_target(src: &Mat6, target: &Mat6) -> bool {
    let one = Cyc24::one();
    if !is_unimodular_matrix(src)
        || !is_unimodular_matrix(target)
        || (0..6).any(|j| target[0][j] != one)
        || (0..6).any(|i| target[i][0] != one)
    {
        return false;
    }
    for r0 in 0..6 {
        let mut rem_rows = [0usize; 5];
        let mut ri = 0;
        for r in 0..6 {
            if r != r0 {
                rem_rows[ri] = r;
                ri += 1;
            }
        }
        for c0 in 0..6 {
            let anchor = &src[r0][c0];
            let dep: Mat6 = std::array::from_fn(|i| {
                let conj_i_c0 = src[i][c0].conj();
                std::array::from_fn(|j| {
                    src[i][j]
                        .mul(anchor)
                        .mul(&conj_i_c0)
                        .mul(&src[r0][j].conj())
                })
            });

            let mut rem_cols = [0usize; 5];
            let mut ci = 0;
            for c in 0..6 {
                if c != c0 {
                    rem_cols[ci] = c;
                    ci += 1;
                }
            }

            loop {
                let c_perm = [
                    c0,
                    rem_cols[0],
                    rem_cols[1],
                    rem_cols[2],
                    rem_cols[3],
                    rem_cols[4],
                ];
                let mut used = [false; 5];
                let mut all_matched = true;
                for tr in 1..6 {
                    let mut found = false;
                    for (idx, &sr) in rem_rows.iter().enumerate() {
                        if used[idx] {
                            continue;
                        }
                        if (1..6).all(|tc| dep[sr][c_perm[tc]] == target[tr][tc]) {
                            used[idx] = true;
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        all_matched = false;
                        break;
                    }
                }
                if all_matched {
                    return true;
                }
                if !next_permutation(&mut rem_cols) {
                    break;
                }
            }
        }
    }
    false
}

/// Count how many of the `6^3 = 216` Hadamard cube entries
/// `w_{jkl} = sqrt(6) * (M01)_{jk} (M12)_{kl} (M20)_{lj}` satisfy `w_{jkl}^{24} = 6^{12}`.
pub fn count_hadamard_cube_24th_roots(m01: &Mat6, m12: &Mat6, m20: &Mat6) -> usize {
    let s6 = sqrt6();
    let six_pow_12 = Cyc24::from_int(2_176_782_336);
    let mut count = 0usize;
    for j in 0..6 {
        for k in 0..6 {
            let a = &m01[j][k];
            for l in 0..6 {
                let w = s6.mul(a).mul(&m12[k][l]).mul(&m20[l][j]);
                if pow_u32(&w, 24) == six_pow_12 {
                    count += 1;
                }
            }
        }
    }
    count
}

/// Verify explicit diagonal unitary equivalence `U = diag(1, 1, 1, phase_bot, phase_bot, phase_bot)`
/// mapping `T_Sz(alpha = 0) = (I_6, S_sz/sqrt(6), B2_sz/sqrt(6))` to `T_{MW,2} = (I_6, F_6/sqrt(6), K_{MW,2}/sqrt(6))`
/// (swapping bases 1 and 2, preserving standard basis lines `I_6`).
pub fn verify_szollosi_to_mw2_unitary_equivalence(bottom_phase: &Cyc24) -> bool {
    if !is_unimodular(bottom_phase) {
        return false;
    }
    let f6 = f6_matrix();
    let k_mw2 = k_mw2_matrix();
    let s_sz = szollosi_alpha0_s_matrix();
    let b2_sz = szollosi_alpha0_b2_matrix();

    let apply_u = |m: &Mat6| -> Mat6 {
        std::array::from_fn(|r| {
            std::array::from_fn(|c| {
                if r < 3 {
                    m[r][c].clone()
                } else {
                    bottom_phase.mul(&m[r][c])
                }
            })
        })
    };

    let u_b2 = apply_u(&b2_sz);
    let u_s = apply_u(&s_sz);

    // 1. U * B2_sz matches F_6 via column permutation [0, 2, 1, 3, 5, 4] with unit phase 1.
    let f6_col_perm = [0usize, 2, 1, 3, 5, 4];
    for r in 0..6 {
        for c in 0..6 {
            if u_b2[r][f6_col_perm[c]] != f6[r][c] {
                return false;
            }
        }
    }

    // 2. U * S_sz[:, j] == K_{MW,2}[:, q[j]] * phase[j] for q = [3, 5, 4, 0, 1, 2],
    //    phase = zeta_24([0, 16, 16, 0, 8, 8]).
    let q = [3usize, 5, 4, 0, 1, 2];
    let phase_exps = [0i32, 16, 16, 0, 8, 8];
    for j in 0..6 {
        let ph = Cyc24::zeta24(phase_exps[j]);
        for r in 0..6 {
            if u_s[r][j] != k_mw2[r][q[j]].mul(&ph) {
                return false;
            }
        }
    }

    true
}

/// Run the complete exact `Q(zeta_24)` verification of Jaswal Appendix A.2 Exception #3.
pub fn verify_jaswal_appendix_a2_exception3() -> Result<JaswalAppendixA2Report, String> {
    let f6 = f6_matrix();
    let k_mw2 = k_mw2_matrix();
    let k_mw1 = k_mw1_matrix();
    let s_sz = szollosi_alpha0_s_matrix();
    let b2_sz = szollosi_alpha0_b2_matrix();

    let mw2_triplet_valid = is_valid_mub_triplet(&f6, &k_mw2);
    let mw1_triplet_valid = is_valid_mub_triplet(&f6, &k_mw1);
    let szollosi_alpha0_triplet_valid = is_valid_mub_triplet(&s_sz, &b2_sz);
    if !mw2_triplet_valid || !mw1_triplet_valid || !szollosi_alpha0_triplet_valid {
        return Err(format!(
            "triplet validity failed: mw2={mw2_triplet_valid}, mw1={mw1_triplet_valid}, sz={szollosi_alpha0_triplet_valid}"
        ));
    }

    // Cyclic transitions of T_{MW,2}.
    let m01_2 = f6.clone();
    let m12_2 = transition_matrix(&f6, &k_mw2);
    let m20_2 = mat_adj(&k_mw2);

    // Cross-check exact closed-form zeta_24 exponents of M_{12} for T_{MW,2}.
    let expected_m12_exps: [[i32; 6]; 6] = [
        [9, 1, 1, 15, 23, 23],
        [1, 1, 9, 23, 23, 15],
        [1, 9, 1, 23, 15, 23],
        [3, 19, 19, 21, 5, 5],
        [19, 19, 3, 5, 5, 21],
        [19, 3, 19, 5, 21, 5],
    ];
    for r in 0..6 {
        for c in 0..6 {
            if m12_2[r][c] != Cyc24::zeta24(expected_m12_exps[r][c]) {
                return Err(format!("M12 exact zeta_24 entry mismatch at ({r}, {c})"));
            }
        }
    }

    let mw2_m01 = classify_transition(&m01_2);
    let mw2_m12 = classify_transition(&m12_2);
    let mw2_m20 = classify_transition(&m20_2);

    if !mw2_m01.matches_f6 || mw2_m01.ft_match_count != 12 || mw2_m01.f_match_count != 12 {
        return Err(format!("unexpected M01 classification: {mw2_m01:?}"));
    }
    if mw2_m12.matches_f6
        || !mw2_m12.matches_expected_24_mu6_ft
        || mw2_m12.f_match_count != 0
        || mw2_m12.haagerup_set_size != 6
        || !mw2_m12.haagerup_subset_mu6
    {
        return Err(format!("unexpected M12 classification: {mw2_m12:?}"));
    }
    if mw2_m20.matches_f6
        || !mw2_m20.matches_expected_24_mu6_f
        || mw2_m20.ft_match_count != 0
        || mw2_m20.haagerup_set_size != 6
        || !mw2_m20.haagerup_subset_mu6
    {
        return Err(format!("unexpected M20 classification: {mw2_m20:?}"));
    }

    let mw2_f6_transition_count = usize::from(mw2_m01.matches_f6)
        + usize::from(mw2_m12.matches_f6)
        + usize::from(mw2_m20.matches_f6);

    // Cyclic transitions of T_{MW,1} (all 3 equivalent to F_6).
    let m01_1 = f6.clone();
    let m12_1 = transition_matrix(&f6, &k_mw1);
    let m20_1 = mat_adj(&k_mw1);
    let mw1_m01_f6 = true;
    let mw1_m12_f6 = verify_monomial_witness_z24(
        &m12_1,
        &f6,
        [0, 2, 1, 3, 5, 4],
        [0, 1, 2, 3, 4, 5],
        [0, 8, 8, 6, 14, 14],
        [15, 23, 23, 21, 5, 5],
    );
    let mw1_m20_f6 = verify_monomial_witness_z24(
        &m20_1,
        &f6,
        [0, 1, 2, 3, 4, 5],
        [0, 1, 2, 3, 4, 5],
        [0, 0, 0, 0, 0, 0],
        [0, 8, 8, 6, 14, 14],
    );
    let mw1_f6_transition_count =
        usize::from(mw1_m01_f6) + usize::from(mw1_m12_f6) + usize::from(mw1_m20_f6);
    if mw1_f6_transition_count != 3 {
        return Err(format!(
            "T_{{MW,1}} expected 3 F_6 transitions, got {mw1_f6_transition_count}"
        ));
    }

    // Explicit monomial witnesses for M12 ~ F^T(e^{i pi/3}, 1) and M20 ~ F(e^{i pi/3}, 1).
    let ft_zeta6_1 = fourier_transpose_matrix(&Cyc24::zeta24(4), &Cyc24::one());
    let mw2_m12_matches_ft_e_ipi3_1 = verify_dephased_permutation_witness(
        &m12_2,
        &ft_zeta6_1,
        [0, 4, 2, 3, 1, 5],
        [3, 4, 5, 1, 0, 2],
    );
    let mw2_m20_matches_f_e_ipi3_1 = verify_dephased_permutation_witness(
        &mat_transpose(&m20_2),
        &ft_zeta6_1,
        [0, 4, 2, 3, 1, 5],
        [3, 4, 5, 2, 0, 1],
    );
    if !mw2_m12_matches_ft_e_ipi3_1 || !mw2_m20_matches_f_e_ipi3_1 {
        return Err(format!(
            "explicit sixth-root Fourier witnesses failed: m12={mw2_m12_matches_ft_e_ipi3_1}, m20={mw2_m20_matches_f_e_ipi3_1}"
        ));
    }

    // Explicit Jaswal Eq. (1.3)/(1.4) signed-adjoint two-circulant witnesses.
    let one = Cyc24::one();
    let w = Cyc24::zeta3();
    let w2 = Cyc24::zeta3_pow(2);

    let s13_m12 = signed_adjoint_two_circulant(
        &[one.clone(), w.clone(), one.clone()],
        &[one.clone(), w2.clone(), one.clone()],
    );
    let s13_m20 = signed_adjoint_two_circulant(
        &[one.clone(), one.clone(), w.clone()],
        &[one.clone(), w2.clone(), w2.clone()],
    );
    if !is_complex_hadamard_6(&s13_m12) || !is_complex_hadamard_6(&s13_m20) {
        return Err("Jaswal Eq. (1.3)/(1.4) target matrices failed Hadamard check".to_string());
    }

    let mw2_m12_two_circulant_13_14_verified = verify_monomial_witness_z24(
        &m12_2,
        &s13_m12,
        [0, 2, 1, 5, 4, 3],
        [0, 1, 2, 4, 5, 3],
        [0, 8, 16, 14, 22, 6],
        [15, 7, 23, 1, 17, 9],
    );
    let mw2_m20_two_circulant_13_14_verified = verify_monomial_witness_z24(
        &m20_2,
        &s13_m20,
        [0, 1, 2, 4, 3, 5],
        [0, 1, 2, 5, 3, 4],
        [0, 8, 0, 0, 8, 8],
        [0, 8, 16, 14, 22, 6],
    );
    if !mw2_m12_two_circulant_13_14_verified || !mw2_m20_two_circulant_13_14_verified {
        return Err(format!(
            "Jaswal Eq. (1.3)/(1.4) witnesses failed: m12={mw2_m12_two_circulant_13_14_verified}, m20={mw2_m20_two_circulant_13_14_verified}"
        ));
    }

    let mw2_has_property_p = mw2_m01.matches_f6
        && mw2_m12_matches_ft_e_ipi3_1
        && mw2_m20_matches_f_e_ipi3_1
        && mw2_m12_two_circulant_13_14_verified
        && mw2_m20_two_circulant_13_14_verified;

    let mw2_unitarily_equivalent_to_szollosi_alpha0 =
        verify_szollosi_to_mw2_unitary_equivalence(&Cyc24::i().neg());
    if !mw2_unitarily_equivalent_to_szollosi_alpha0 {
        return Err("unitary equivalence T_Sz(alpha=0) ~ T_{MW,2} failed".to_string());
    }

    let mw2_antiunitarily_inequivalent_to_mw1 = mw2_f6_transition_count != mw1_f6_transition_count;

    // Honest 216-entry Hadamard cube check: BOTH T_{MW,1} and T_{MW,2} satisfy w_{jkl}^{24} = 6^{12}.
    let mw1_cube_24th_roots_count = count_hadamard_cube_24th_roots(&m01_1, &m12_1, &m20_1);
    let mw2_cube_24th_roots_count = count_hadamard_cube_24th_roots(&m01_2, &m12_2, &m20_2);
    if mw1_cube_24th_roots_count != 216 || mw2_cube_24th_roots_count != 216 {
        return Err(format!(
            "Hadamard cube 24th-root count mismatch: mw1={mw1_cube_24th_roots_count}, mw2={mw2_cube_24th_roots_count}"
        ));
    }

    Ok(JaswalAppendixA2Report {
        authority_effect: AUTHORITY_EFFECT_NONE,
        mw2_triplet_valid,
        mw1_triplet_valid,
        szollosi_alpha0_triplet_valid,
        mw2_m01,
        mw2_m12,
        mw2_m20,
        mw2_f6_transition_count,
        mw1_f6_transition_count,
        mw2_m12_matches_ft_e_ipi3_1,
        mw2_m20_matches_f_e_ipi3_1,
        mw2_m12_two_circulant_13_14_verified,
        mw2_m20_two_circulant_13_14_verified,
        mw2_has_property_p,
        mw2_unitarily_equivalent_to_szollosi_alpha0,
        mw2_antiunitarily_inequivalent_to_mw1,
        mw1_cube_24th_roots_count,
        mw2_cube_24th_roots_count,
        accepted: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dephase_top_left(m: &Mat6) -> Mat6 {
        let anchor = &m[0][0];
        std::array::from_fn(|i| {
            let conj_i_0 = m[i][0].conj();
            std::array::from_fn(|j| m[i][j].mul(anchor).mul(&conj_i_0).mul(&m[0][j].conj()))
        })
    }

    #[test]
    fn verify_jaswal_appendix_a2_exception3_full_exact_report() {
        let report = verify_jaswal_appendix_a2_exception3()
            .expect("Jaswal Appendix A.2 Exception #3 verification must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert!(report.mw2_triplet_valid);
        assert!(report.mw1_triplet_valid);
        assert!(report.szollosi_alpha0_triplet_valid);
        assert_eq!(report.mw2_f6_transition_count, 1);
        assert_eq!(report.mw1_f6_transition_count, 3);
        assert!(report.mw2_m01.matches_f6);
        assert!(!report.mw2_m12.matches_f6);
        assert!(!report.mw2_m20.matches_f6);
        assert_eq!(report.mw2_m12.ft_match_count, 24);
        assert_eq!(report.mw2_m12.f_match_count, 0);
        assert_eq!(report.mw2_m20.ft_match_count, 0);
        assert_eq!(report.mw2_m20.f_match_count, 24);
        assert_eq!(report.mw2_m01.haagerup_set_size, 6);
        assert_eq!(report.mw2_m12.haagerup_set_size, 6);
        assert_eq!(report.mw2_m20.haagerup_set_size, 6);
        assert!(report.mw2_m12_matches_ft_e_ipi3_1);
        assert!(report.mw2_m20_matches_f_e_ipi3_1);
        assert!(report.mw2_m12_two_circulant_13_14_verified);
        assert!(report.mw2_m20_two_circulant_13_14_verified);
        assert!(report.mw2_has_property_p);
        assert!(report.mw2_unitarily_equivalent_to_szollosi_alpha0);
        assert!(report.mw2_antiunitarily_inequivalent_to_mw1);
        // Honest check: 216/216 for BOTH T_{MW,1} and T_{MW,2}.
        assert_eq!(report.mw1_cube_24th_roots_count, 216);
        assert_eq!(report.mw2_cube_24th_roots_count, 216);
    }

    #[test]
    fn negative_control_1_replacing_hw_with_hy_collapses_mw2_to_mw1() {
        let f6 = f6_matrix();
        let k_mw1 = k_mw1_matrix();
        let m12_1 = transition_matrix(&f6, &k_mw1);
        let m20_1 = mat_adj(&k_mw1);
        let c01 = classify_transition(&f6);
        let c12 = classify_transition(&m12_1);
        let c20 = classify_transition(&m20_1);
        let f6_count =
            usize::from(c01.matches_f6) + usize::from(c12.matches_f6) + usize::from(c20.matches_f6);
        assert_eq!(f6_count, 3);
        assert!(!c12.matches_expected_24_mu6_ft);
        assert!(!c20.matches_expected_24_mu6_f);
    }

    #[test]
    fn negative_control_2_single_entry_phase_perturbation_breaks_triplet() {
        let f6 = f6_matrix();
        let mut perturbed = k_mw2_matrix();
        perturbed[0][0] = perturbed[0][0].mul(&Cyc24::zeta3());
        assert!(!is_complex_hadamard_6(&perturbed));
        assert!(!is_valid_mub_triplet(&f6, &perturbed));
    }

    #[test]
    fn negative_control_3_swapped_fourier_transpose_expectation_has_zero_matches() {
        let f6 = f6_matrix();
        let k_mw2 = k_mw2_matrix();
        let m12 = transition_matrix(&f6, &k_mw2);
        let m20 = mat_adj(&k_mw2);
        assert_eq!(exhaustive_ft_matches(&mat_transpose(&m12)).len(), 0);
        assert_eq!(exhaustive_ft_matches(&m20).len(), 0);
    }

    #[test]
    fn negative_control_4_f6_not_monomially_equivalent_to_eq13_14_two_circulants() {
        let f6 = f6_matrix();
        let one = Cyc24::one();
        let w = Cyc24::zeta3();
        let w2 = Cyc24::zeta3_pow(2);
        let s13_a = signed_adjoint_two_circulant(
            &[one.clone(), w.clone(), one.clone()],
            &[one.clone(), w2.clone(), one.clone()],
        );
        let s13_b =
            signed_adjoint_two_circulant(&[one.clone(), one.clone(), w], &[one, w2.clone(), w2]);
        assert!(!is_monomially_equivalent_to_dephased_target(
            &f6,
            &dephase_top_left(&s13_a)
        ));
        assert!(!is_monomially_equivalent_to_dephased_target(
            &f6,
            &dephase_top_left(&s13_b)
        ));
    }

    #[test]
    fn negative_control_5_wrong_sign_unitary_fails_szollosi_equivalence() {
        // U = diag(1, +i) tensor I_3 (wrong sign vs -i) fails exact equivalence.
        assert!(!verify_szollosi_to_mw2_unitary_equivalence(&Cyc24::i()));
        assert!(!verify_szollosi_to_mw2_unitary_equivalence(&Cyc24::one()));
    }

    #[test]
    fn negative_control_6_dephased_witness_rejects_non_bijection_oob_and_non_unimodular() {
        let f6 = f6_matrix();
        let all_ones: Mat6 = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::one()));
        let all_zeros: Mat6 = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));

        // Non-bijection [0; 6] must never certify F_6 ~ all-ones.
        assert!(!verify_dephased_permutation_witness(
            &f6, &all_ones, [0; 6], [0; 6]
        ));
        // Out-of-bounds row/col permutation must return false without panicking.
        assert!(!verify_dephased_permutation_witness(
            &f6,
            &f6,
            [6, 0, 1, 2, 3, 4],
            [0, 1, 2, 3, 4, 5],
        ));
        assert!(!verify_dephased_permutation_witness(
            &f6,
            &f6,
            [0, 1, 2, 3, 4, 5],
            [0, 1, 2, 3, 4, 6],
        ));
        // Non-unimodular source or target must fail closed.
        assert!(!verify_dephased_permutation_witness(
            &all_zeros,
            &all_zeros,
            [0, 1, 2, 3, 4, 5],
            [0, 1, 2, 3, 4, 5],
        ));
        let mut non_unimodular_target = f6.clone();
        non_unimodular_target[0][0] = Cyc24::from_int(2);
        assert!(!verify_dephased_permutation_witness(
            &f6,
            &non_unimodular_target,
            [0, 1, 2, 3, 4, 5],
            [0, 1, 2, 3, 4, 5],
        ));
    }

    #[test]
    fn negative_control_7_exhaustive_ft_and_dephased_target_reject_non_unimodular_and_non_dephased()
    {
        let f6 = f6_matrix();
        // Exact Challenger counterexample: row 0 = 1s, col 0 (i > 0) = 2, interior = (1/2) * F_6.
        let half = rq(1, 2);
        let non_unimodular: Mat6 = std::array::from_fn(|i| {
            std::array::from_fn(|j| {
                if i == 0 {
                    Cyc24::one()
                } else if j == 0 {
                    Cyc24::from_int(2)
                } else {
                    f6[i][j].scale_rat(&half)
                }
            })
        });
        assert!(exhaustive_ft_matches(&non_unimodular).is_empty());
        assert!(!is_monomially_equivalent_to_dephased_target(
            &non_unimodular,
            &f6
        ));

        // Mutated target[0][0] = 999 (neither unimodular nor dephased) must return false.
        let mut mutated_999 = f6.clone();
        mutated_999[0][0] = Cyc24::from_int(999);
        assert!(!is_monomially_equivalent_to_dephased_target(
            &f6,
            &mutated_999
        ));

        // Unimodular but non-dephased target (target[1][0] = omega != 1) must return false.
        let mut non_dephased = f6.clone();
        non_dephased[1][0] = Cyc24::zeta3();
        assert!(!is_monomially_equivalent_to_dephased_target(
            &f6,
            &non_dephased
        ));
    }
}
