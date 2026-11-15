//! Exact rational bound calculator and dyadic Riemann-sum oracle for the F2
//! activation score `S(x) = C(x)(1 - D(x))` and Horner polynomial curves on `[0, 1]`.
//!
//! Mirrors `dag/derivations/09_information/f2_score_bounds/ScoreBounds.lean`
//! using independent power-sum evaluation and explicit binomial remainder
//! formulas (`sum_{k >= 2} (2^k - k - 1) |c_k|`), cross-checked against
//! recursive Horner bounds.

use crate::spine::information::ordered_field_calculus::{Polynomial, Q, coefficients, rational};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScoreBoundRefusal {
    OutsideUnitInterval,
    NegativeBound,
    UnorderedEndpoints,
}

pub fn in_unit_interval(x: &Q) -> bool {
    x >= &Q::zero() && x <= &Q::one()
}

pub fn check_unit_point(x: &Q) -> Result<(), ScoreBoundRefusal> {
    if in_unit_interval(x) {
        Ok(())
    } else {
        Err(ScoreBoundRefusal::OutsideUnitInterval)
    }
}

/// Explicit sum `sum_{k >= 0} |c_k|` bounding `|P(x)|` for `x in [0, 1]`.
pub fn poly_unit_bound(poly: &Polynomial) -> Q {
    poly.0.iter().fold(Q::zero(), |acc, c| acc + c.abs())
}

/// Explicit sum `sum_{k >= 1} k |c_k|` bounding `|P'(x)|` for `x in [0, 1]`.
pub fn poly_deriv_unit_bound(poly: &Polynomial) -> Q {
    poly.0
        .iter()
        .enumerate()
        .skip(1)
        .fold(Q::zero(), |acc, (k, c)| {
            acc + Q::from_integer(BigInt::from(k)) * c.abs()
        })
}

/// Explicit binomial Lipschitz constant `sum_{k >= 2} (2^k - k - 1) |c_k|` for the
/// linear-approximation remainder modulus `w(t) = L * t` on `[0, 1]`, computed
/// independently of Lean's recursive Horner `polyRemLip`.
pub fn poly_rem_lip(poly: &Polynomial) -> Q {
    poly.0
        .iter()
        .enumerate()
        .skip(2)
        .fold(Q::zero(), |acc, (k, c)| {
            let two_pow_k = BigInt::one() << k;
            let weight = two_pow_k - BigInt::from(k) - BigInt::one();
            acc + Q::from_integer(weight) * c.abs()
        })
}

/// Recursive Horner calculation of `(unit_bound, deriv_unit_bound, rem_lip)` for
/// internal cross-checking against the explicit closed-form sums above.
pub fn poly_bounds_horner_recursive(coeffs: &[Q]) -> (Q, Q, Q) {
    match coeffs.split_first() {
        None => (Q::zero(), Q::zero(), Q::zero()),
        Some((c, rest)) => {
            let (ub, db, rl) = poly_bounds_horner_recursive(rest);
            let unit_b = c.abs() + &ub;
            let deriv_b = &ub + &db;
            let rem_l = &db + &rl + &rl;
            (unit_b, deriv_b, rem_l)
        }
    }
}

/// Increment Lipschitz constant `Bg + w(1)` for `LinearControl F g w` on `[0, 1]`.
pub fn lip_const(slope_bound: &Q, modulus_at_one: &Q) -> Result<Q, ScoreBoundRefusal> {
    if slope_bound < &Q::zero() || modulus_at_one < &Q::zero() {
        return Err(ScoreBoundRefusal::NegativeBound);
    }
    Ok(slope_bound + modulus_at_one)
}

/// Product remainder modulus `(BG * w(t) + BF * v(t)) + (lipF * lipG) * t` at `t >= 0`.
#[allow(clippy::too_many_arguments)]
pub fn product_modulus_at(
    bound_f: &Q,
    bound_g: &Q,
    slope_bound_f: &Q,
    slope_bound_g: &Q,
    w_at_one: &Q,
    v_at_one: &Q,
    w_at_t: &Q,
    v_at_t: &Q,
    t: &Q,
) -> Result<Q, ScoreBoundRefusal> {
    if bound_f < &Q::zero()
        || bound_g < &Q::zero()
        || w_at_t < &Q::zero()
        || v_at_t < &Q::zero()
        || t < &Q::zero()
    {
        return Err(ScoreBoundRefusal::NegativeBound);
    }
    let lf = lip_const(slope_bound_f, w_at_one)?;
    let lg = lip_const(slope_bound_g, v_at_one)?;
    Ok((bound_g * w_at_t + bound_f * v_at_t) + (lf * lg) * t)
}

/// General F2 score modulus `((1 + BD) * w(t) + BC * v(t)) + (lipC * lipD) * t`.
#[allow(clippy::too_many_arguments)]
pub fn score_modulus_at(
    bound_c: &Q,
    bound_d: &Q,
    slope_bound_c: &Q,
    slope_bound_d: &Q,
    w_at_one: &Q,
    v_at_one: &Q,
    w_at_t: &Q,
    v_at_t: &Q,
    t: &Q,
) -> Result<Q, ScoreBoundRefusal> {
    if bound_d < &Q::zero() {
        return Err(ScoreBoundRefusal::NegativeBound);
    }
    let one_plus_bd = Q::one() + bound_d;
    product_modulus_at(
        bound_c,
        &one_plus_bd,
        slope_bound_c,
        slope_bound_d,
        w_at_one,
        v_at_one,
        w_at_t,
        v_at_t,
        t,
    )
}

/// Unit-defect (`0 <= D <= 1`) F2 score modulus `(w(t) + BC * v(t)) + (lipC * lipD) * t`.
#[allow(clippy::too_many_arguments)]
pub fn score_unit_defect_modulus_at(
    bound_c: &Q,
    slope_bound_c: &Q,
    slope_bound_d: &Q,
    w_at_one: &Q,
    v_at_one: &Q,
    w_at_t: &Q,
    v_at_t: &Q,
    t: &Q,
) -> Result<Q, ScoreBoundRefusal> {
    product_modulus_at(
        bound_c,
        &Q::one(),
        slope_bound_c,
        slope_bound_d,
        w_at_one,
        v_at_one,
        w_at_t,
        v_at_t,
        t,
    )
}

/// General Lipschitz modulus constant for `score (horner C) (horner D)` on `[0, 1]`.
pub fn poly_score_lip(cap: &Polynomial, def: &Polynomial) -> Q {
    let bc = poly_unit_bound(cap);
    let bd = poly_unit_bound(def);
    let dc = poly_deriv_unit_bound(cap);
    let dd = poly_deriv_unit_bound(def);
    let lc = poly_rem_lip(cap);
    let ld = poly_rem_lip(def);
    (Q::one() + bd) * &lc + bc * &ld + (dc + &lc) * (dd + &ld)
}

/// Unit-defect (`0 <= D <= 1`) Lipschitz modulus constant for `score (horner C) (horner D)`.
pub fn poly_score_unit_defect_lip(cap: &Polynomial, def: &Polynomial) -> Q {
    let bc = poly_unit_bound(cap);
    let dc = poly_deriv_unit_bound(cap);
    let dd = poly_deriv_unit_bound(def);
    let lc = poly_rem_lip(cap);
    let ld = poly_rem_lip(def);
    (&lc + bc * &ld) + (dc + &lc) * (dd + &ld)
}

pub fn score_value(cap: &Polynomial, def: &Polynomial, x: &Q) -> Q {
    cap.value(x) * (Q::one() - def.value(x))
}

pub fn score_slope(cap: &Polynomial, def: &Polynomial, x: &Q) -> Q {
    let c = cap.value(x);
    let d = def.value(x);
    let cp = cap.derivative().value(x);
    let dp = def.derivative().value(x);
    cp * (Q::one() - d) - c * dp
}

pub fn linear_remainder<F, G>(f: F, slope: G, x: &Q, y: &Q) -> Q
where
    F: Fn(&Q) -> Q,
    G: Fn(&Q) -> Q,
{
    (f(y) - f(x)) - slope(x) * (y - x)
}

pub fn dyadic_order(level: usize) -> Q {
    Q::from_integer(BigInt::one() << level)
}

pub fn dyadic_grid_point(a: &Q, b: &Q, level: usize, k: usize) -> Q {
    let ord = BigInt::one() << level;
    a + &(b - a) * Q::new(BigInt::from(k), ord)
}

/// Left-endpoint dyadic Riemann sum matching `dyadicPartition a b hle n`:
/// `0` cells when `a == b`, and `2^n` cells when `a < b`.
pub fn dyadic_linear_sum<G>(slope: G, a: &Q, b: &Q, level: usize) -> Result<Q, ScoreBoundRefusal>
where
    G: Fn(&Q) -> Q,
{
    check_unit_point(a)?;
    check_unit_point(b)?;
    if a > b {
        return Err(ScoreBoundRefusal::UnorderedEndpoints);
    }
    if a == b {
        return Ok(Q::zero());
    }
    let cells = 1usize << level;
    let mut acc = Q::zero();
    for k in 0..cells {
        let x0 = dyadic_grid_point(a, b, level, k);
        let x1 = dyadic_grid_point(a, b, level, k + 1);
        acc += slope(&x0) * (x1 - x0);
    }
    Ok(acc)
}

pub fn dyadic_remainder_sum<F, G>(
    f: F,
    slope: G,
    a: &Q,
    b: &Q,
    level: usize,
) -> Result<Q, ScoreBoundRefusal>
where
    F: Fn(&Q) -> Q,
    G: Fn(&Q) -> Q,
{
    check_unit_point(a)?;
    check_unit_point(b)?;
    if a > b {
        return Err(ScoreBoundRefusal::UnorderedEndpoints);
    }
    if a == b {
        return Ok(Q::zero());
    }
    let cells = 1usize << level;
    let mut acc = Q::zero();
    for k in 0..cells {
        let x0 = dyadic_grid_point(a, b, level, k);
        let x1 = dyadic_grid_point(a, b, level, k + 1);
        acc += linear_remainder(&f, &slope, &x0, &x1);
    }
    Ok(acc)
}

/// Signed oriented dyadic Riemann sum matching `orientedDyadicSum`.
pub fn oriented_dyadic_linear_sum<G>(
    slope: G,
    x: &Q,
    y: &Q,
    level: usize,
) -> Result<Q, ScoreBoundRefusal>
where
    G: Fn(&Q) -> Q,
{
    check_unit_point(x)?;
    check_unit_point(y)?;
    if x <= y {
        dyadic_linear_sum(slope, x, y, level)
    } else {
        Ok(-dyadic_linear_sum(slope, y, x, level)?)
    }
}

pub fn certified_dyadic_lip_error_bound(lip: &Q, x: &Q, y: &Q, level: usize) -> Q {
    let dist = (y - x).abs();
    lip * ((&dist * &dist) / dyadic_order(level))
}

pub fn quad_cap_poly() -> Polynomial {
    Polynomial(vec![rational(1, 5), rational(4, 5), rational(-1, 4)])
}

pub fn quad_def_poly() -> Polynomial {
    Polynomial(vec![rational(1, 10), rational(1, 5), rational(3, 10)])
}

pub fn balanced_cap_poly() -> Polynomial {
    Polynomial(vec![rational(1, 4), rational(1, 2), rational(1, 4)])
}

pub fn balanced_def_poly() -> Polynomial {
    Polynomial(vec![rational(0, 1), rational(1, 1), rational(-1, 4)])
}

pub fn cubic_cap_poly() -> Polynomial {
    Polynomial(vec![
        rational(1, 8),
        rational(1, 2),
        rational(1, 4),
        rational(1, 8),
    ])
}

pub fn cubic_def_poly() -> Polynomial {
    Polynomial(vec![
        rational(1, 8),
        rational(1, 4),
        rational(1, 8),
        rational(1, 8),
    ])
}

fn catalog_poly(idx: usize) -> Polynomial {
    match idx {
        0 => Polynomial(vec![rational(1, 2)]),
        1 => Polynomial(vec![rational(1, 4), rational(1, 2)]),
        2 => quad_cap_poly(),
        3 => quad_def_poly(),
        4 => balanced_cap_poly(),
        5 => balanced_def_poly(),
        6 => cubic_cap_poly(),
        7 => cubic_def_poly(),
        _ => panic!("unknown catalog polynomial {idx}"),
    }
}

fn named_score_pair(sc: usize) -> (Polynomial, Polynomial) {
    match sc {
        0 => (quad_cap_poly(), quad_def_poly()),
        1 => (balanced_cap_poly(), balanced_def_poly()),
        2 => (cubic_cap_poly(), cubic_def_poly()),
        _ => panic!("unknown named score pair {sc}"),
    }
}

fn qtext(q: &Q) -> String {
    format!("{}/{}", q.numer(), q.denom())
}

/// Canonical 643-row TSV table checked against Lean's `F2ScoreBounds` definitions:
/// - `121` `"H"` rows: Horner polynomial bounds & remainders across `len in 0..=4`
/// - `192` `"P"` rows: `8 x 8` polynomial pairs on 3 step pairs (forward, interior, backward)
/// - `105` `"S"` rows: 3 concrete scores x 5 intervals x levels `0..=6`
/// - `225` `"R"` rows: 3 concrete scores x `5 x 5` endpoint reversals x levels `{0, 3, 6}`
pub fn score_comparison_text() -> String {
    let mut lines = Vec::with_capacity(643);
    let mid = rational(1, 2);
    let right = rational(1, 1);
    let half_step = &right - &mid;

    for len in 0..=4 {
        for code in 0..3usize.pow(len as u32) {
            let p = coefficients(code, len);
            let dp = p.derivative();
            let ub = poly_unit_bound(&p);
            let db = poly_deriv_unit_bound(&p);
            let rl = poly_rem_lip(&p);
            let vm = p.value(&mid);
            let sm = dp.value(&mid);
            let rem = linear_remainder(|x| p.value(x), |x| dp.value(x), &mid, &right);
            let bnd = &half_step * (&rl * &half_step);
            lines.push(format!(
                "H {len} {code} {} {} {} {} {} {} {}",
                qtext(&ub),
                qtext(&db),
                qtext(&rl),
                qtext(&vm),
                qtext(&sm),
                qtext(&rem),
                qtext(&bnd),
            ));
        }
    }

    let step_pairs = [
        (rational(0, 1), rational(1, 2)),
        (rational(1, 4), rational(3, 4)),
        (rational(4, 5), rational(1, 5)),
    ];
    for ic in 0..8 {
        let cap = catalog_poly(ic);
        for id in 0..8 {
            let def = catalog_poly(id);
            let glip = poly_score_lip(&cap, &def);
            for (sid, (x, y)) in step_pairs.iter().enumerate() {
                let sx = score_value(&cap, &def, x);
                let sy = score_value(&cap, &def, y);
                let slx = score_slope(&cap, &def, x);
                let srem = linear_remainder(
                    |t| score_value(&cap, &def, t),
                    |t| score_slope(&cap, &def, t),
                    x,
                    y,
                );
                let dist = (y - x).abs();
                let gbnd = &dist * (&glip * &dist);
                lines.push(format!(
                    "P {ic} {id} {sid} {} {} {} {} {} {}",
                    qtext(&sx),
                    qtext(&sy),
                    qtext(&slx),
                    qtext(&srem),
                    qtext(&glip),
                    qtext(&gbnd),
                ));
            }
        }
    }

    let intervals = [
        (rational(0, 1), rational(1, 1)),
        (rational(1, 5), rational(4, 5)),
        (rational(0, 1), rational(1, 2)),
        (rational(1, 2), rational(1, 1)),
        (rational(1, 2), rational(1, 2)),
    ];
    for sc in 0..3 {
        let (cap, def) = named_score_pair(sc);
        let ulip = poly_score_unit_defect_lip(&cap, &def);
        let glip = poly_score_lip(&cap, &def);
        for (iv, (a, b)) in intervals.iter().enumerate() {
            for n in 0..=6 {
                let inc = score_value(&cap, &def, b) - score_value(&cap, &def, a);
                let dsum =
                    dyadic_linear_sum(|t| score_slope(&cap, &def, t), a, b, n).unwrap();
                let rsum = dyadic_remainder_sum(
                    |t| score_value(&cap, &def, t),
                    |t| score_slope(&cap, &def, t),
                    a,
                    b,
                    n,
                )
                .unwrap();
                let err = (&inc - &dsum).abs();
                let ubnd = certified_dyadic_lip_error_bound(&ulip, a, b, n);
                let gbnd = certified_dyadic_lip_error_bound(&glip, a, b, n);
                lines.push(format!(
                    "S {sc} {iv} {n} {} {} {} {} {} {}",
                    qtext(&inc),
                    qtext(&dsum),
                    qtext(&rsum),
                    qtext(&err),
                    qtext(&ubnd),
                    qtext(&gbnd),
                ));
            }
        }
    }

    let pts = [
        rational(0, 1),
        rational(1, 4),
        rational(1, 2),
        rational(4, 5),
        rational(1, 1),
    ];
    for sc in 0..3 {
        let (cap, def) = named_score_pair(sc);
        let ulip = poly_score_unit_defect_lip(&cap, &def);
        for (ix, x) in pts.iter().enumerate() {
            for (iy, y) in pts.iter().enumerate() {
                for n in [0usize, 3, 6] {
                    let inc = score_value(&cap, &def, y) - score_value(&cap, &def, x);
                    let oxy =
                        oriented_dyadic_linear_sum(|t| score_slope(&cap, &def, t), x, y, n)
                            .unwrap();
                    let oyx =
                        oriented_dyadic_linear_sum(|t| score_slope(&cap, &def, t), y, x, n)
                            .unwrap();
                    let err = (&inc - &oxy).abs();
                    let ubnd = certified_dyadic_lip_error_bound(&ulip, x, y, n);
                    lines.push(format!(
                        "R {sc} {ix} {iy} {n} {} {} {} {} {}",
                        qtext(&inc),
                        qtext(&oxy),
                        qtext(&oyx),
                        qtext(&err),
                        qtext(&ubnd),
                    ));
                }
            }
        }
    }

    assert_eq!(lines.len(), 643);
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closed_form_binomial_matches_horner_recursion() {
        let mut checked = 0usize;
        for len in 0..=5 {
            for code in 0..3usize.pow(len as u32) {
                let p = coefficients(code, len);
                let (ub, db, rl) = poly_bounds_horner_recursive(&p.0);
                assert_eq!(poly_unit_bound(&p), ub);
                assert_eq!(poly_deriv_unit_bound(&p), db);
                assert_eq!(poly_rem_lip(&p), rl);
                if len <= 2 {
                    assert_eq!(rl, Q::zero());
                }
                checked += 1;
            }
        }
        assert_eq!(checked, 364);
    }

    #[test]
    fn concrete_score_curves_both_terms_active_and_monotone_decay() {
        let qc = quad_cap_poly();
        let qd = quad_def_poly();
        assert_eq!(poly_score_lip(&qc, &qd), rational(62, 25));
        assert_eq!(poly_score_unit_defect_lip(&qc, &qd), rational(233, 100));

        let bc = balanced_cap_poly();
        let bd = balanced_def_poly();
        assert_eq!(poly_score_unit_defect_lip(&bc, &bd), rational(43, 16));
        let mid = rational(1, 2);
        assert_eq!(score_slope(&bc, &bd, &mid), Q::zero());
        assert_eq!(
            bc.derivative().value(&mid) * (Q::one() - bd.value(&mid)),
            rational(27, 64)
        );
        assert_eq!(bc.value(&mid) * bd.derivative().value(&mid), rational(27, 64));

        let cc = cubic_cap_poly();
        let cd = cubic_def_poly();
        assert_eq!(poly_rem_lip(&cc), rational(3, 4));
        assert_eq!(poly_rem_lip(&cd), rational(5, 8));
        assert_eq!(poly_score_unit_defect_lip(&cc, &cd), rational(73, 16));

        for sc in 0..3 {
            let (cap, def) = named_score_pair(sc);
            let ulip = poly_score_unit_defect_lip(&cap, &def);
            let a = rational(0, 1);
            let b = rational(1, 1);
            let inc = score_value(&cap, &def, &b) - score_value(&cap, &def, &a);
            let mut prev_bound = certified_dyadic_lip_error_bound(&ulip, &a, &b, 0);
            for n in 0..=6 {
                let dsum =
                    dyadic_linear_sum(|t| score_slope(&cap, &def, t), &a, &b, n).unwrap();
                let rsum = dyadic_remainder_sum(
                    |t| score_value(&cap, &def, t),
                    |t| score_slope(&cap, &def, t),
                    &a,
                    &b,
                    n,
                )
                .unwrap();
                assert_eq!(&dsum + &rsum, inc);
                let bound = certified_dyadic_lip_error_bound(&ulip, &a, &b, n);
                assert!(rsum.abs() <= bound);
                if n > 0 {
                    assert_eq!(&bound * rational(2, 1), prev_bound);
                }
                prev_bound = bound;
            }
        }
    }

    #[test]
    fn domain_and_bound_refusals() {
        assert_eq!(
            dyadic_linear_sum(|_| Q::one(), &rational(-1, 4), &rational(1, 2), 2),
            Err(ScoreBoundRefusal::OutsideUnitInterval)
        );
        assert_eq!(
            dyadic_linear_sum(|_| Q::one(), &rational(3, 4), &rational(1, 4), 2),
            Err(ScoreBoundRefusal::UnorderedEndpoints)
        );
        assert_eq!(
            lip_const(&rational(-1, 1), &Q::zero()),
            Err(ScoreBoundRefusal::NegativeBound)
        );
        assert_eq!(score_comparison_text().lines().count(), 643);
    }
}
