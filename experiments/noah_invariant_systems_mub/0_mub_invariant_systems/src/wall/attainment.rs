// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `python/mub6_d6_wall_attainment_exact.py` (modified per Apache-2.0 License section 4(b)).
//! EXACT attainment of the d=6 wall: `f(v*) = W = (88 + 3*sqrt6)/100` is a theorem.
//!
//! Verifies, in exact field arithmetic over `K = Q(zeta_24)(sqrt5)` (degree 16),
//! that an explicit algebraic vector v* attains feasibility `W` after the
//! canonical triple `{Z2xZ3, X2xQ0, Y2xQ1}`. With Lemma 1 of the product-ceiling
//! law this proves `max_v f(v) >= (88 + 3*sqrt6)/100` (the lower-bound half; the
//! matching upper bound is certified by a later increment).
//!
//! This is the exact stage only; the upstream numeric cross-check (which needs
//! the float room modules) and the evidence-JSON emission are out of scope — the
//! passing test is the verification artifact.

use crate::exact::cyclotomic::{c1, icyc, pos_quad, ri, rq, sqrt2, sqrt3, sqrt6, Cyc, L1};

// --- witness data (exact constants over K) --------------------------------

// n_a = (13 + 2*sqrt30 - 3*sqrt5 - 2*sqrt6)/40 ; n_b is its sqrt5-conjugate ; n_c in Q(sqrt6)
fn n_a() -> L1 {
    L1::new(
        Cyc::rat(rq(13, 40)).sub(&sqrt6().mul_rat(&rq(2, 40))),
        sqrt6().mul_rat(&rq(2, 40)).sub(&Cyc::rat(rq(3, 40))),
    )
}
fn n_b() -> L1 {
    let a = n_a();
    L1::new(a.p, a.q.neg())
}
fn n_c() -> L1 {
    L1::from_cyc(Cyc::rat(rq(7, 20)).add(&sqrt6().mul_rat(&rq(2, 20))))
}

// profile values (in Q(sqrt2,sqrt3) subset Q(zeta_24))
fn a_val() -> Cyc {
    Cyc::rat(ri(21))
        .add(&sqrt2().mul_rat(&ri(6)))
        .sub(&sqrt3().mul_rat(&ri(3)))
        .add(&sqrt6())
        .mul_rat(&rq(1, 120))
}
fn b_val() -> Cyc {
    Cyc::rat(ri(21))
        .sub(&sqrt2().mul_rat(&ri(6)))
        .add(&sqrt3().mul_rat(&ri(3)))
        .add(&sqrt6())
        .mul_rat(&rq(1, 120))
}
fn c_val() -> Cyc {
    Cyc::rat(ri(9)).sub(&sqrt6()).mul_rat(&rq(1, 60))
}
fn w_exact() -> Cyc {
    Cyc::rat(ri(88))
        .add(&sqrt6().mul_rat(&ri(3)))
        .mul_rat(&rq(1, 100))
}

// eigenbasis norms: N0 = N2 = 3(3+sqrt3), N1 = 3(3-sqrt3)
fn n0() -> Cyc {
    Cyc::rat(ri(9)).add(&sqrt3().mul_rat(&ri(3)))
}
fn n1() -> Cyc {
    Cyc::rat(ri(9)).sub(&sqrt3().mul_rat(&ri(3)))
}
fn n2() -> Cyc {
    n0()
}

// denested pairwise square roots (verified by exact squaring in verify_attainment)
fn sqrt_na_nc() -> L1 {
    L1::new(
        sqrt2()
            .neg()
            .add(&sqrt3().mul_rat(&ri(3)))
            .mul_rat(&rq(1, 40)),
        sqrt2().mul_rat(&ri(3)).add(&sqrt3()).mul_rat(&rq(1, 40)),
    )
}
fn sqrt_nb_nc() -> L1 {
    L1::new(
        sqrt2().sub(&sqrt3().mul_rat(&ri(3))).mul_rat(&rq(1, 40)),
        sqrt2().mul_rat(&ri(3)).add(&sqrt3()).mul_rat(&rq(1, 40)),
    )
}
fn sqrt_na_nb() -> L1 {
    L1::from_cyc(c1().add(&sqrt6()).mul_rat(&rq(1, 20)))
}

// joint (U, g)-eigenbasis inside the e^{-i pi/12}-eigenspace of U.
fn z(terms: &[(i64, i32)]) -> Cyc {
    let mut out = Cyc::zero();
    for &(coeff, p) in terms {
        out = out.add(&Cyc::zeta(p).mul_rat(&ri(coeff)));
    }
    out
}
fn w0() -> Vec<Cyc> {
    vec![
        z(&[(1, 0), (-1, 4), (-1, 6)]),
        z(&[(1, 0), (-1, 4), (-1, 6)]),
        z(&[(1, 2), (1, 4)]),
        z(&[(-1, 4)]),
        z(&[(-1, 4)]),
        z(&[(1, 0)]),
    ]
}
fn w1() -> Vec<Cyc> {
    vec![
        z(&[(1, 4), (-1, 6)]),
        z(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
        z(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
        z(&[(-1, 0), (1, 4)]),
        z(&[(1, 0)]),
        z(&[(1, 0)]),
    ]
}
fn w2() -> Vec<Cyc> {
    vec![
        z(&[(1, 2), (1, 4)]),
        z(&[(-1, 0), (-1, 2), (1, 6)]),
        z(&[(1, 2), (1, 4)]),
        z(&[(1, 0)]),
        z(&[(-1, 0), (1, 4)]),
        z(&[(1, 0)]),
    ]
}

/// The three MUBs of C^6 as exact column lists: Z2xZ3, X2xQ0, Y2xQ1.
pub fn build_triple() -> Vec<Vec<Vec<Cyc>>> {
    let inv_s2 = sqrt2().inv();
    let inv_s3 = sqrt3().inv();
    let zero = Cyc::zero();
    let icyc_v = icyc();

    // 2x2 bases as [row][col]
    let z2: Vec<Vec<Cyc>> = vec![vec![c1(), zero.clone()], vec![zero.clone(), c1()]];
    let x2: Vec<Vec<Cyc>> = vec![
        vec![inv_s2.clone(), inv_s2.clone()],
        vec![inv_s2.clone(), inv_s2.neg()],
    ];
    let y2: Vec<Vec<Cyc>> = vec![
        vec![inv_s2.clone(), inv_s2.clone()],
        vec![icyc_v.mul(&inv_s2), icyc_v.mul(&inv_s2).neg()],
    ];
    // 3x3 bases [row j][col m]
    let z3: Vec<Vec<Cyc>> = (0..3)
        .map(|j| {
            (0..3)
                .map(|m| if j == m { c1() } else { zero.clone() })
                .collect()
        })
        .collect();
    let q0: Vec<Vec<Cyc>> = (0..3)
        .map(|j| {
            (0..3)
                .map(|m| Cyc::zeta(8 * (((j * m) % 3) as i32)).mul(&inv_s3))
                .collect()
        })
        .collect();
    let q1: Vec<Vec<Cyc>> = (0..3)
        .map(|j| {
            (0..3)
                .map(|m| Cyc::zeta(8 * (((j * j + m * j) % 3) as i32)).mul(&inv_s3))
                .collect()
        })
        .collect();

    let pairs = [(z2, z3), (x2, q0), (y2, q1)];
    let mut out = Vec::new();
    for (b2, b3) in &pairs {
        let mut cols = Vec::new();
        for m2 in 0..2 {
            for m3 in 0..3 {
                let c2: Vec<Cyc> = (0..2).map(|j| b2[j][m2].clone()).collect();
                let c3: Vec<Cyc> = (0..3).map(|j| b3[j][m3].clone()).collect();
                let mut col = Vec::with_capacity(6);
                for u in &c2 {
                    for w in &c3 {
                        col.push(u.mul(w));
                    }
                }
                cols.push(col);
            }
        }
        out.push(cols);
    }
    out
}

/// The rank-1 coefficient Gram Lambda_kl = conj(lambda_k) lambda_l.
pub fn coefficient_gram() -> [[L1; 3]; 3] {
    let inv_3s6 = L1::from_cyc(sqrt6().mul_rat(&ri(3)).inv());
    let inv_n0 = L1::from_cyc(n0().inv());
    let z4 = L1::from_cyc(Cyc::zeta(4));
    let z8 = L1::from_cyc(Cyc::zeta(8));
    let z4c = L1::from_cyc(Cyc::zeta(-4));
    let z8c = L1::from_cyc(Cyc::zeta(-8));
    let (na, nb, nc) = (n_a(), n_b(), n_c());
    let (snanb, snanc, snbnc) = (sqrt_na_nb(), sqrt_na_nc(), sqrt_nb_nc());

    let mut lam: [[L1; 3]; 3] = std::array::from_fn(|_| std::array::from_fn(|_| L1::rat(ri(0))));
    lam[0][0] = nb.mul(&L1::from_cyc(n0().inv()));
    lam[1][1] = nc.mul(&L1::from_cyc(n1().inv()));
    lam[2][2] = na.mul(&L1::from_cyc(n2().inv()));
    lam[0][1] = z8.mul(&snbnc).mul(&inv_3s6);
    lam[1][0] = z8c.mul(&snbnc).mul(&inv_3s6);
    lam[0][2] = z4.mul(&snanb).mul(&inv_n0);
    lam[2][0] = z4c.mul(&snanb).mul(&inv_n0);
    lam[1][2] = z4c.mul(&snanc).mul(&inv_3s6);
    lam[2][1] = z4.mul(&snanc).mul(&inv_3s6);
    lam
}

/// inner product `sum_k conj(u_k) v_k` over Cyc vectors.
fn cyc_ip(u: &[Cyc], v: &[Cyc]) -> Cyc {
    let mut ip = Cyc::zero();
    for (x, y) in u.iter().zip(v.iter()) {
        ip = ip.add(&x.conj().mul(y));
    }
    ip
}

/// Summary of the verified attainment theorem.
#[derive(Debug)]
pub struct Attainment {
    pub f_exact: Cyc,
    pub w_exact: Cyc,
    pub democratic_counts: Vec<[usize; 3]>,
    pub overlaps_checked: usize,
}

/// Verify, in exact arithmetic, that v* attains `f(v*) = W = (88+3sqrt6)/100`.
/// Returns the summary on success, or the first failed identity as `Err`.
pub fn verify_attainment() -> Result<Attainment, String> {
    macro_rules! check {
        ($cond:expr, $msg:expr) => {
            if !($cond) {
                return Err($msg.to_string());
            }
        };
    }

    let triple = build_triple();
    let eig = [w0(), w1(), w2()];
    let lam = coefficient_gram();

    // 0) Lemma-1 hypotheses for the triple: each basis orthonormal; every
    //    cross-basis |overlap|^2 = 1/6.
    let sixth_c = Cyc::rat(rq(1, 6));
    for cols in &triple {
        for m in 0..6 {
            for mm in m..6 {
                let ip = cyc_ip(&cols[m], &cols[mm]);
                let want = if m == mm { c1() } else { Cyc::zero() };
                check!(ip == want, "basis not orthonormal");
            }
        }
    }
    for b1 in 0..3 {
        for b2 in (b1 + 1)..3 {
            for m in 0..6 {
                for mm in 0..6 {
                    let ip = cyc_ip(&triple[b1][m], &triple[b2][mm]);
                    check!(
                        ip.mul(&ip.conj()) == sixth_c,
                        "triple not mutually unbiased"
                    );
                }
            }
        }
    }

    // 0b) eigenbasis norms, orthogonality, sum n_k = 1.
    for (w, n_claim) in [(&eig[0], n0()), (&eig[1], n1()), (&eig[2], n2())] {
        let mut norm = Cyc::zero();
        for x in w.iter() {
            norm = norm.add(&x.conj().mul(x));
        }
        check!(norm == n_claim, "eigenvector norm mismatch");
    }
    for i in 0..3 {
        for j in (i + 1)..3 {
            check!(
                cyc_ip(&eig[i], &eig[j]).is_zero(),
                "eigenvectors not orthogonal"
            );
        }
    }
    let (na, nb, nc) = (n_a(), n_b(), n_c());
    check!(
        na.add(&nb).add(&nc) == L1::rat(ri(1)),
        "n_a + n_b + n_c != 1"
    );

    // denesting checks: claimed pairwise roots square to the products.
    let (snanb, snanc, snbnc) = (sqrt_na_nb(), sqrt_na_nc(), sqrt_nb_nc());
    check!(
        snanb.mul(&snanb).sub(&na.mul(&nb)).is_zero(),
        "sqrt(n_a n_b) wrong"
    );
    check!(
        snanc.mul(&snanc).sub(&na.mul(&nc)).is_zero(),
        "sqrt(n_a n_c) wrong"
    );
    check!(
        snbnc.mul(&snbnc).sub(&nb.mul(&nc)).is_zero(),
        "sqrt(n_b n_c) wrong"
    );
    let prod = snanb.mul(&snanc).mul(&snbnc);
    check!(
        prod.sub(&na.mul(&nb).mul(&nc)).is_zero(),
        "root sign combination wrong"
    );

    // Lambda is the Gram of a real coefficient vector:
    // (i) Hermitian
    for k in 0..3 {
        for l in 0..3 {
            check!(
                lam[k][l].conj().sub(&lam[l][k]).is_zero(),
                "Lambda not Hermitian"
            );
        }
    }
    // (ii) real positive diagonal (exact ordered-field arguments)
    for k in 0..3 {
        check!(
            lam[k][k].conj().sub(&lam[k][k]).is_zero(),
            "Lambda diagonal not real"
        );
    }
    check!(
        n0() == Cyc::rat(ri(9)).add(&Cyc::rat(ri(3)).mul(&sqrt3())) && pos_quad(&ri(9), &ri(3), 3),
        "N0 not positive"
    );
    check!(
        n1() == Cyc::rat(ri(9)).sub(&Cyc::rat(ri(3)).mul(&sqrt3())) && pos_quad(&ri(9), &ri(-3), 3),
        "N1 not positive"
    );
    let one_plus = L1::from_cyc(c1().add(&sqrt6()).mul(&Cyc::rat(rq(1, 20)))); // (1+sqrt6)/20
    check!(
        !one_plus.is_zero() && one_plus.conj().sub(&one_plus).is_zero(),
        "(1+sqrt6)/20 not real nonzero"
    );
    check!(
        nc.sub(&one_plus.mul(&one_plus).mul(&L1::rat(ri(20))))
            .is_zero(),
        "n_c != (1+sqrt6)^2/20"
    );
    check!(
        na.mul(&nb).sub(&one_plus.mul(&one_plus)).is_zero(),
        "n_a n_b != ((1+sqrt6)/20)^2"
    );
    check!(
        na.conj().sub(&na).is_zero() && nb.conj().sub(&nb).is_zero(),
        "n_a, n_b not real"
    );
    let na_nb_form = L1::from_cyc(Cyc::rat(rq(13, 20)).sub(&Cyc::rat(rq(1, 10)).mul(&sqrt6())));
    check!(na.add(&nb) == na_nb_form, "n_a+n_b form");
    check!(
        pos_quad(&rq(13, 20), &rq(-1, 10), 6),
        "n_a+n_b not positive"
    );
    // (iii) vanishing 2x2 minors and (iv) phase coherence, off-diagonals nonzero
    for k in 0..3 {
        for l in (k + 1)..3 {
            check!(
                lam[k][l]
                    .mul(&lam[k][l].conj())
                    .sub(&lam[k][k].mul(&lam[l][l]))
                    .is_zero(),
                "2x2 minor nonzero"
            );
        }
    }
    check!(
        lam[0][1]
            .mul(&lam[1][2])
            .sub(&lam[0][2].mul(&lam[1][1]))
            .is_zero(),
        "phase incoherent"
    );
    check!(
        !lam[0][1].is_zero() && !lam[0][2].is_zero(),
        "off-diagonal vanishes"
    );

    // 1) the 18 exact overlap identities
    let claimed = [a_val(), b_val(), c_val()];
    let mut democratic_counts: Vec<[usize; 3]> = Vec::new();
    let mut overlaps_checked = 0usize;
    for cols in &triple {
        let mut counts = [0usize; 3];
        for col in cols {
            let s: Vec<L1> = eig.iter().map(|w| L1::from_cyc(cyc_ip(col, w))).collect();
            let mut p = L1::rat(ri(0));
            for k in 0..3 {
                for l in 0..3 {
                    p = p.add(&lam[k][l].mul(&s[k].conj()).mul(&s[l]));
                }
            }
            let mut matched: Option<usize> = None;
            for (key, val) in claimed.iter().enumerate() {
                if p.sub(&L1::from_cyc(val.clone())).is_zero() {
                    matched = Some(key);
                    break;
                }
            }
            let key = matched.ok_or("overlap not in {a,b,c}")?;
            counts[key] += 1;
            overlaps_checked += 1;
        }
        check!(counts == [2, 2, 2], "basis profile not democratic");
        democratic_counts.push(counts);
    }

    // 2) Lemma-1 closed form: f = 1 - (36/5) sum (x - 1/6)^2 over {a,b,c} == W
    let sixth = Cyc::rat(rq(1, 6));
    let mut ssum = Cyc::zero();
    for val in [a_val(), b_val(), c_val()] {
        let d = val.sub(&sixth);
        ssum = ssum.add(&d.mul(&d));
    }
    let f_exact = Cyc::rat(ri(1)).sub(&Cyc::rat(rq(36, 5)).mul(&ssum));
    let w = w_exact();
    check!(f_exact == w, "Lemma-1 sum != (88+3sqrt6)/100");

    // 2b) bonus: each joint eigenvector w_k/sqrt(N_k) sits at feasibility 4/5.
    let four_fifths = Cyc::rat(rq(4, 5));
    let inv_n = [n0().inv(), n1().inv(), n2().inv()];
    for k in 0..3 {
        let mut ssum_k = Cyc::zero();
        for cols in &triple {
            for col in cols {
                let ip = cyc_ip(col, &eig[k]);
                let p = ip.mul(&ip.conj()).mul(&inv_n[k]);
                let dlt = p.sub(&sixth_c);
                ssum_k = ssum_k.add(&dlt.mul(&dlt));
            }
        }
        let f_k = Cyc::rat(ri(1)).sub(&Cyc::rat(rq(6, 5)).mul(&ssum_k));
        check!(f_k == four_fifths, "eigenvector feasibility != 4/5");
    }

    // 3) symmetric functions of the profile (exact corollaries)
    let (av, bv, cv) = (a_val(), b_val(), c_val());
    let e1 = av.add(&bv).add(&cv);
    let e2 = av.mul(&bv).add(&av.mul(&cv)).add(&bv.mul(&cv));
    let e3 = av.mul(&bv).mul(&cv);
    check!(e1 == Cyc::rat(rq(1, 2)), "e1 != 1/2");
    check!(
        e2 == Cyc::rat(ri(36)).add(&sqrt6()).mul(&Cyc::rat(rq(1, 480))),
        "e2 wrong"
    );
    check!(
        e3 == Cyc::rat(ri(444))
            .add(&Cyc::rat(ri(59)).mul(&sqrt6()))
            .mul(&Cyc::rat(rq(1, 144000))),
        "e3 wrong"
    );

    Ok(Attainment {
        f_exact,
        w_exact: w,
        democratic_counts,
        overlaps_checked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn attainment_lower_bound_holds() {
        let att = verify_attainment().expect("exact attainment verification");
        // f(v*) = W = (88 + 3 sqrt6)/100, exactly
        assert_eq!(att.f_exact, att.w_exact);
        // threefold democracy: every basis sees {a,a,b,b,c,c}
        assert_eq!(att.democratic_counts, vec![[2, 2, 2], [2, 2, 2], [2, 2, 2]]);
        // 3 bases x 6 columns
        assert_eq!(att.overlaps_checked, 18);
    }
}
