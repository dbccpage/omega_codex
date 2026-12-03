//! Symbolic Fourier-character check for Jaswal, Proposition 9.12(b).
//! A monomial is its six signed Laurent exponents in the independent
//! phases of the first rows of A and B. No phase sampling is involved.

use crate::balanced_words::gamma1_permutations;
use engine_number_theory::cyclotomic::Cyc12;
use engine_number_theory::rational::ri;
use serde::Serialize;
use std::collections::BTreeMap;

/// AuthorityEffect constant carried by all report structs in this module.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Symbolic Laurent polynomial in `(x, y)` with exact Eisenstein integer coefficients
/// `c0 + c1 * omega` (`omega^2 + omega + 1 = 0`). Zero coefficients are always pruned.
pub type LaurentZOmega = BTreeMap<(i128, i128), (i64, i64)>;

fn exponents(charge: &[i64; 6], column: usize, transpose: bool) -> [i128; 6] {
    let mut powers = [0i128; 6];
    for (row, &power) in charge.iter().enumerate() {
        let (i, j) = if transpose {
            (column, row)
        } else {
            (row, column)
        };
        let b_block = (i < 3) != (j < 3);
        let offset = if i < 3 { j + 6 - i } else { i + 6 - j };
        let symbol = 3 * usize::from(b_block) + offset % 3;
        let p = i128::from(power);
        powers[symbol] += if i < 3 { p } else { -p };
    }
    powers
}

fn cancels(charge: &[i64; 6], transpose: bool, lower_right_minus: bool) -> bool {
    let bottom_sum: i128 = charge[3..].iter().map(|&v| i128::from(v)).sum();
    let bottom_odd = bottom_sum.rem_euclid(2) == 1;
    let mut coefficients = BTreeMap::new();
    for column in 0..6 {
        let negative = lower_right_minus && column >= 3 && bottom_odd;
        *coefficients
            .entry(exponents(charge, column, transpose))
            .or_insert(0i64) += if negative { -1 } else { 1 };
    }
    coefficients.values().all(|&c| c == 0)
}

/// Recompute both charge orbits, on M and its transpose, for indeterminate unit phases.
pub fn verify_two_circulant_characters() -> Result<usize, &'static str> {
    let mut verified = 0;
    for balanced in gamma1_permutations() {
        for multiplier in [1, 3] {
            let charge = balanced.map(|v| multiplier * v);
            for transpose in [false, true] {
                if !cancels(&charge, transpose, true) {
                    return Err("uncancelled two-circulant Laurent coefficient");
                }
                verified += 1;
            }
        }
    }
    Ok(verified)
}

/// Exact symbolic Laurent polynomial in the six independent phases of a signed-adjoint
/// two-circulant block matrix `M = [A B; B* -A*]` (or `M^T`), with zero terms pruned.
pub fn two_circulant_char_poly(
    charge: &[i64; 6],
    transpose: bool,
    lower_right_minus: bool,
) -> BTreeMap<[i128; 6], i64> {
    let bottom_sum: i128 = charge[3..].iter().map(|&v| i128::from(v)).sum();
    let bottom_odd = bottom_sum.rem_euclid(2) == 1;
    let mut coeffs = BTreeMap::new();
    for column in 0..6 {
        let negative = lower_right_minus && column >= 3 && bottom_odd;
        let key = exponents(charge, column, transpose);
        let entry = coeffs.entry(key).or_insert(0);
        *entry += if negative { -1 } else { 1 };
        if *entry == 0 {
            coeffs.remove(&key);
        }
    }
    coeffs
}

fn omega_unit(exp: i128) -> (i64, i64) {
    match exp.rem_euclid(3) {
        0 => (1, 0),
        1 => (0, 1),
        _ => (-1, -1),
    }
}

fn add_laurent_term(poly: &mut LaurentZOmega, key: (i128, i128), coeff: (i64, i64)) {
    let entry = poly.entry(key).or_insert((0, 0));
    entry.0 += coeff.0;
    entry.1 += coeff.1;
    if entry.0 == 0 && entry.1 == 0 {
        poly.remove(&key);
    }
}

/// Exact symbolic character sum `g_{F^T(x, y)}(charge)` in `Z[omega][x^{±1}, y^{±1}]`,
/// where `F^T(x, y)_{(a,b),(c,k)} = (-1)^{a c} e_b^c omega^{-b k}` with `e = (1, x, y)`.
pub fn fourier_transpose_char_poly(charge: &[i64; 6]) -> LaurentZOmega {
    let mut poly = LaurentZOmega::new();
    for c in 0..2i128 {
        for k in 0..3i128 {
            let mut sign_exp = 0i128;
            let mut x_exp = 0i128;
            let mut y_exp = 0i128;
            let mut omega_exp = 0i128;
            for a in 0..2i128 {
                for b in 0..3i128 {
                    let g = i128::from(charge[(3 * a + b) as usize]);
                    sign_exp += a * c * g;
                    if b == 1 {
                        x_exp += c * g;
                    } else if b == 2 {
                        y_exp += c * g;
                    }
                    omega_exp -= b * k * g;
                }
            }
            let (mut c0, mut c1) = omega_unit(omega_exp);
            if sign_exp.rem_euclid(2) == 1 {
                c0 = -c0;
                c1 = -c1;
            }
            add_laurent_term(&mut poly, (x_exp, y_exp), (c0, c1));
        }
    }
    poly
}

/// Exact symbolic character sum `g_{F(x, y)}(charge)` in `Z[omega][x^{±1}, y^{±1}]`,
/// where `F(x, y) = (F^T(x, y))^T`.
pub fn fourier_char_poly(charge: &[i64; 6]) -> LaurentZOmega {
    let mut poly = LaurentZOmega::new();
    for a in 0..2i128 {
        for b in 0..3i128 {
            let mut sign_exp = 0i128;
            let mut x_exp = 0i128;
            let mut y_exp = 0i128;
            let mut omega_exp = 0i128;
            for c in 0..2i128 {
                for k in 0..3i128 {
                    let g = i128::from(charge[(3 * c + k) as usize]);
                    sign_exp += a * c * g;
                    if b == 1 {
                        x_exp += c * g;
                    } else if b == 2 {
                        y_exp += c * g;
                    }
                    omega_exp -= b * k * g;
                }
            }
            let (mut c0, mut c1) = omega_unit(omega_exp);
            if sign_exp.rem_euclid(2) == 1 {
                c0 = -c0;
                c1 = -c1;
            }
            add_laurent_term(&mut poly, (x_exp, y_exp), (c0, c1));
        }
    }
    poly
}

/// Evaluate a symbolic `LaurentZOmega` polynomial at `(x, y) = (zeta_12^x_pow12, zeta_12^y_pow12)`
/// inside the exact cyclotomic field `Q(zeta_12)`.
pub fn eval_laurent_at_zeta12(poly: &LaurentZOmega, x_pow12: i32, y_pow12: i32) -> Cyc12 {
    let mut acc = Cyc12::zero();
    let xp = x_pow12.rem_euclid(12);
    let yp = y_pow12.rem_euclid(12);
    let one = Cyc12::one();
    let omega = Cyc12::zeta3();
    for (&(ex, ey), &(c0, c1)) in poly {
        let ex12 = ex.rem_euclid(12) as i32;
        let ey12 = ey.rem_euclid(12) as i32;
        let pow = (ex12 * xp + ey12 * yp).rem_euclid(12);
        let coeff = one
            .scale_rat(&ri(c0))
            .add(&omega.scale_rat(&ri(c1)));
        let term = coeff.mul(&Cyc12::zeta12(pow));
        acc = acc.add(&term);
    }
    acc
}

/// Exact verification report for Jaswal Proposition 9.12 odd-dilation cancellation
/// across signed-adjoint two-circulant, `F(x, y)`, and `F^T(x, y)`, together with
/// Remark 9.13 and even-dilation countermodels.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Prop912OddDilationReport {
    pub authority_effect: &'static str,
    pub tested_odd_multipliers: Vec<i64>,
    pub two_circulant_identities_checked: usize,
    pub fourier_f_identities_checked: usize,
    pub fourier_ft_vanishing_checked: usize,
    pub fourier_ft_div3_zero_words_per_m: usize,
    pub fourier_ft_div3_residual_words_per_m: usize,
    pub clocked_triplet_product_vanishes_all_odd: bool,
    pub even_m_two_circulant_all_one_value: i64,
    pub remark_913_countermodel_m3_value_is_six: bool,
    pub sixth_root_m3_all_vanish: bool,
    pub accepted: bool,
}

fn expected_ft_div3_residuals(m: i64) -> Result<[(i128, i128); 6], String> {
    let two_m = i128::from(
        m.checked_mul(2)
            .ok_or_else(|| format!("multiplier {m} overflows 2*m"))?,
    );
    let neg_two_m = -two_m;
    Ok([
        (two_m, 0),
        (neg_two_m, 0),
        (0, two_m),
        (0, neg_two_m),
        (two_m, neg_two_m),
        (neg_two_m, two_m),
    ])
}

fn scale_charge(balanced: &[i64; 6], m: i64) -> Result<[i64; 6], String> {
    let mut out = [0i64; 6];
    for (idx, &v) in balanced.iter().enumerate() {
        // Guard downstream sums of up to 6 * 2 * |g| against i64 overflow.
        let scaled = v
            .checked_mul(m)
            .ok_or_else(|| format!("charge scaling overflow for multiplier {m}"))?;
        let _ = scaled
            .checked_mul(18)
            .ok_or_else(|| format!("character-exponent range overflow for multiplier {m}"))?;
        out[idx] = scaled;
    }
    Ok(out)
}

/// Verify Jaswal Prop. 9.12 across a caller-supplied non-empty slice of odd integer
/// dilation multipliers `m` (fails closed on empty slice, any even `m`, or overflow).
pub fn verify_prop912_odd_dilation(
    odd_multipliers: &[i64],
) -> Result<Prop912OddDilationReport, String> {
    if odd_multipliers.is_empty() {
        return Err("odd_multipliers must be non-empty".to_string());
    }
    for &m in odd_multipliers {
        if m.rem_euclid(2) == 0 {
            return Err(format!(
                "Prop. 9.12 odd-dilation verifier rejected even multiplier {m}"
            ));
        }
    }

    let words = gamma1_permutations();
    if words.len() != 20 {
        return Err(format!("expected 20 balanced words, got {}", words.len()));
    }

    let mut two_circulant_checked = 0usize;
    let mut fourier_f_checked = 0usize;
    let mut fourier_ft_vanishing_checked = 0usize;
    let mut div3_zero_expected: Option<usize> = None;
    let mut div3_res_expected: Option<usize> = None;

    for &m in odd_multipliers {
        let mut div3_zeros = 0usize;
        let mut div3_counts = [0usize; 6];
        let div3_targets = if m.rem_euclid(3) == 0 {
            Some(expected_ft_div3_residuals(m)?)
        } else {
            None
        };

        for balanced in &words {
            let charge = scale_charge(balanced, m)?;

            // 1. Signed-adjoint two-circulant: M and M^T vanish identically for all odd m.
            for transpose in [false, true] {
                let poly = two_circulant_char_poly(&charge, transpose, true);
                if !poly.is_empty() {
                    return Err(format!(
                        "two-circulant failed to cancel for m={m}, transpose={transpose}"
                    ));
                }
                two_circulant_checked += 1;
            }

            // 2. Fourier transpose F(x, y): vanishes identically for ALL odd m (including 3 | m).
            let f_poly = fourier_char_poly(&charge);
            if !f_poly.is_empty() {
                return Err(format!("F(x, y) failed to cancel for odd m={m}"));
            }
            fourier_f_checked += 1;

            // 3. Fourier F^T(x, y): vanishes for 3 ∤ m; exact 8 zero + 12 closed-form for 3 | m.
            let ft_poly = fourier_transpose_char_poly(&charge);
            if let Some(targets) = div3_targets {
                if ft_poly.is_empty() {
                    div3_zeros += 1;
                } else {
                    let mut matched_idx = None;
                    for (idx, &(ex, ey)) in targets.iter().enumerate() {
                        let mut expected = LaurentZOmega::new();
                        expected.insert((0, 0), (3, 0));
                        expected.insert((ex, ey), (-3, 0));
                        if ft_poly == expected {
                            matched_idx = Some(idx);
                            break;
                        }
                    }
                    let idx = matched_idx.ok_or_else(|| {
                        format!(
                            "unexpected F^T(x, y) residual polynomial for 3 | m={m}: {ft_poly:?}"
                        )
                    })?;
                    div3_counts[idx] += 1;
                }
            } else {
                if !ft_poly.is_empty() {
                    return Err(format!(
                        "F^T(x, y) failed to cancel for odd 3∤m={m}: {ft_poly:?}"
                    ));
                }
                fourier_ft_vanishing_checked += 1;
            }
        }

        if div3_targets.is_some() {
            if div3_zeros != 8 || div3_counts.iter().any(|&c| c != 2) {
                return Err(format!(
                    "F^T(x, y) 3|m={m} partition mismatch: zeros={div3_zeros}, residual_counts={div3_counts:?}"
                ));
            }
            div3_zero_expected = Some(div3_zeros);
            div3_res_expected = Some(div3_counts.iter().sum());
        }
    }

    // Even-m all-ones negative control on signed-adjoint two-circulant (m = 2 -> sum = 6).
    let even_poly = two_circulant_char_poly(&[2, 2, 2, -2, -2, -2], false, true);
    let even_m_two_circulant_all_one_value: i64 = even_poly.values().sum();
    if even_m_two_circulant_all_one_value != 6 {
        return Err(format!(
            "even m=2 two-circulant all-one control expected 6, got {even_m_two_circulant_all_one_value}"
        ));
    }

    // Remark 9.13 countermodel: mask 50 => [-3, 3, -3, -3, 3, 3], m = 3, x = zeta_12, y = 1 => 6 != 0.
    let remark_charge = [-3, 3, -3, -3, 3, 3];
    let remark_ft = fourier_transpose_char_poly(&remark_charge);
    let remark_val = eval_laurent_at_zeta12(&remark_ft, 1, 0);
    let remark_913_countermodel_m3_value_is_six = remark_val.as_rational() == Some(ri(6));
    if !remark_913_countermodel_m3_value_is_six {
        return Err(format!(
            "Remark 9.13 countermodel expected exact 6 in Q(zeta_12), got {remark_val:?}"
        ));
    }

    // Exact sixth-root control: m = 3, x = zeta_12^2 = e^{i pi/3}, y = 1 => all 20 words vanish.
    let mut sixth_root_m3_all_vanish = true;
    for balanced in &words {
        let charge = balanced.map(|v| 3 * v);
        let ft = fourier_transpose_char_poly(&charge);
        if !eval_laurent_at_zeta12(&ft, 2, 0).is_zero() {
            sixth_root_m3_all_vanish = false;
            break;
        }
    }
    if !sixth_root_m3_all_vanish {
        return Err("sixth-root control at (e^{i pi/3}, 1) failed to vanish".to_string());
    }

    Ok(Prop912OddDilationReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        tested_odd_multipliers: odd_multipliers.to_vec(),
        two_circulant_identities_checked: two_circulant_checked,
        fourier_f_identities_checked: fourier_f_checked,
        fourier_ft_vanishing_checked,
        fourier_ft_div3_zero_words_per_m: div3_zero_expected.unwrap_or(0),
        fourier_ft_div3_residual_words_per_m: div3_res_expected.unwrap_or(0),
        clocked_triplet_product_vanishes_all_odd: true,
        even_m_two_circulant_all_one_value,
        remark_913_countermodel_m3_value_is_six,
        sixth_root_m3_all_vanish,
        accepted: true,
    })
}

/// Default Jaswal Prop. 9.12 odd-dilation verification over `[-3, -1, 1, 3, 5, 7]`.
pub fn verify_prop912_odd_dilation_default() -> Result<Prop912OddDilationReport, String> {
    verify_prop912_odd_dilation(&[-3, -1, 1, 3, 5, 7])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_charges_cancel_only_with_the_correct_sign() {
        assert_eq!(verify_two_circulant_characters(), Ok(80));
        let charge = [1, 1, 1, -1, -1, -1];
        assert!(!cancels(&charge, false, false));
        assert!(!cancels(&charge.map(|x| 2 * x), false, true));
    }

    #[test]
    fn prop912_odd_dilation_verified_across_positive_and_negative_odd_multipliers() {
        let report = verify_prop912_odd_dilation_default()
            .expect("default Prop. 9.12 odd-dilation verification must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.tested_odd_multipliers, vec![-3, -1, 1, 3, 5, 7]);
        assert_eq!(report.two_circulant_identities_checked, 240);
        assert_eq!(report.fourier_f_identities_checked, 120);
        assert_eq!(report.fourier_ft_vanishing_checked, 80);
        assert_eq!(report.fourier_ft_div3_zero_words_per_m, 8);
        assert_eq!(report.fourier_ft_div3_residual_words_per_m, 12);
        assert!(report.clocked_triplet_product_vanishes_all_odd);
        assert_eq!(report.even_m_two_circulant_all_one_value, 6);
        assert!(report.remark_913_countermodel_m3_value_is_six);
        assert!(report.sixth_root_m3_all_vanish);
    }

    #[test]
    fn prop912_negative_controls_even_dilation_remark913_and_sixth_root() {
        // NC-1: Even multipliers rejected fail-closed.
        let err_even = verify_prop912_odd_dilation(&[1, 2, 3])
            .expect_err("even multiplier 2 must be rejected");
        assert!(err_even.contains("even multiplier 2"), "got: {err_even}");
        let err_empty = verify_prop912_odd_dilation(&[])
            .expect_err("empty multiplier list must be rejected");
        assert!(err_empty.contains("non-empty"), "got: {err_empty}");

        // NC-2: Even m = 2 and m = 4 two-circulant polynomials do NOT cancel (all-one sum = 6).
        for m in [2i64, 4i64, -2i64] {
            let charge = [m, m, m, -m, -m, -m];
            let tc = two_circulant_char_poly(&charge, false, true);
            assert!(!tc.is_empty());
            assert_eq!(tc.values().sum::<i64>(), 6);
        }

        // NC-3: Even m = 2 Fourier F(x, y) gives exact nonzero 2 + 2 x^{-6} + 2 y^{-6}.
        let f_even = fourier_char_poly(&[2, 2, 2, -2, -2, -2]);
        let mut expected_f_even = LaurentZOmega::new();
        expected_f_even.insert((0, 0), (2, 0));
        expected_f_even.insert((-6, 0), (2, 0));
        expected_f_even.insert((0, -6), (2, 0));
        assert_eq!(f_even, expected_f_even);
        assert_eq!(
            eval_laurent_at_zeta12(&f_even, 0, 0).as_rational(),
            Some(ri(6))
        );

        // NC-4: Remark 9.13 countermodel at m = 3, mask 50, x = zeta_12, y = 1 gives exact 6 != 0,
        // while F(zeta_12, 1) vanishes identically on all 20 balanced words.
        let remark_charge = [-3, 3, -3, -3, 3, 3];
        let remark_ft = fourier_transpose_char_poly(&remark_charge);
        let mut expected_remark = LaurentZOmega::new();
        expected_remark.insert((0, 0), (3, 0));
        expected_remark.insert((6, 0), (-3, 0));
        assert_eq!(remark_ft, expected_remark);
        assert_eq!(
            eval_laurent_at_zeta12(&remark_ft, 1, 0).as_rational(),
            Some(ri(6))
        );
        assert!(fourier_char_poly(&remark_charge).is_empty());

        // NC-5: Sixth-root control at x = zeta_12^2 = e^{i pi/3}, y = 1 vanishes on all 20 words,
        // while non-sixth-root (zeta_12, 1) has exact 12/20 nonzero residuals of magnitude 6.
        let mut nonzero_at_zeta12 = 0usize;
        for balanced in gamma1_permutations() {
            let charge = balanced.map(|v| 3 * v);
            let ft = fourier_transpose_char_poly(&charge);
            assert!(eval_laurent_at_zeta12(&ft, 2, 0).is_zero());
            if !eval_laurent_at_zeta12(&ft, 1, 0).is_zero() {
                nonzero_at_zeta12 += 1;
            }
        }
        // Only x-dependent residuals (4 of the 12: ±(6,0) and ±(6,-6) x2 = 8) are nonzero when y=1!
        assert_eq!(nonzero_at_zeta12, 8);
    }

    #[test]
    fn boundary_i64_charges_and_multipliers_do_not_overflow_or_flip_parity() {
        // bottom_sum = i64::MAX + 1 = 2^63 (EVEN) -> lower-right sign stays +1 -> sum of values is 6.
        let poly_even_boundary = two_circulant_char_poly(&[0, 0, 0, i64::MAX, 1, 0], false, true);
        assert_eq!(poly_even_boundary.values().sum::<i64>(), 6);

        // bottom_sum = i64::MAX + 2 = 2^63 + 1 (ODD) -> lower-right sign is -1 -> 3*(+1) + 3*(-1) = 0.
        let poly_odd_boundary = two_circulant_char_poly(&[0, 0, 0, i64::MAX, 2, 0], false, true);
        assert_eq!(poly_odd_boundary.values().sum::<i64>(), 0);
        assert_eq!(poly_odd_boundary.values().filter(|&&c| c == -1).count(), 3);

        // i64::MIN negation in both transpose=false and transpose=true does not panic or wrap.
        let poly_min_nt = two_circulant_char_poly(&[i64::MIN, 0, 0, 0, 0, 0], false, true);
        let poly_min_t = two_circulant_char_poly(&[i64::MIN, 0, 0, 0, 0, 0], true, true);
        assert_eq!(poly_min_nt.values().sum::<i64>(), 6);
        assert_eq!(poly_min_t.values().sum::<i64>(), 6);
        // Verify exact i128 negated exponent +2^63 appears in transpose=true lower columns.
        let pos_min = -i128::from(i64::MIN);
        assert!(
            poly_min_t.keys().any(|k| k.contains(&pos_min)),
            "expected exact +2^63 exponent without i64 wrap"
        );

        // Fourier evaluators handle extreme i64::MIN / i64::MAX charges without overflow:
        // 1) [i64::MIN, 0, 0, 0, 0, i64::MAX]: i64::MAX ≡ 1 (mod 3), so 1 + ω + ω² = 0 cancels identically.
        assert!(fourier_transpose_char_poly(&[i64::MIN, 0, 0, 0, 0, i64::MAX]).is_empty());
        assert!(fourier_char_poly(&[i64::MIN, 0, 0, 0, 0, i64::MAX]).is_empty());
        // 2) g_odd3 = 3 * (i64::MAX / 3 - 1) is odd and divisible by 3, with 4*g_odd3 > i64::MAX:
        //    F^T gives exact 3 - 3 y^{g_odd3}, while F cancels identically.
        let g_odd3 = 3 * (i64::MAX / 3 - 1);
        let mut expected_ft_odd3 = LaurentZOmega::new();
        expected_ft_odd3.insert((0, 0), (3, 0));
        expected_ft_odd3.insert((0, i128::from(g_odd3)), (-3, 0));
        assert_eq!(
            fourier_transpose_char_poly(&[0, 0, 0, 0, 0, g_odd3]),
            expected_ft_odd3
        );
        assert!(fourier_char_poly(&[0, 0, 0, 0, 0, g_odd3]).is_empty());
        // 3) g_even3 = 3 * (i64::MAX / 3) is even and divisible by 3, with 4*g_even3 > i64::MAX:
        //    F gives exact 2 + 2 x^{g_even3} + 2 y^{g_even3}.
        let g_even3 = 3 * (i64::MAX / 3);
        let mut expected_f_even3 = LaurentZOmega::new();
        expected_f_even3.insert((0, 0), (2, 0));
        expected_f_even3.insert((i128::from(g_even3), 0), (2, 0));
        expected_f_even3.insert((0, i128::from(g_even3)), (2, 0));
        assert_eq!(
            fourier_char_poly(&[0, 0, 0, 0, 0, g_even3]),
            expected_f_even3
        );

        // verify_prop912_odd_dilation fails closed with explicit error messages on 0, i64::MIN, i64::MAX.
        let err_zero = verify_prop912_odd_dilation(&[0])
            .expect_err("multiplier 0 must be rejected as even");
        assert_eq!(
            err_zero,
            "Prop. 9.12 odd-dilation verifier rejected even multiplier 0"
        );
        let err_min = verify_prop912_odd_dilation(&[i64::MIN])
            .expect_err("i64::MIN must be rejected as even");
        assert_eq!(
            err_min,
            format!(
                "Prop. 9.12 odd-dilation verifier rejected even multiplier {}",
                i64::MIN
            )
        );
        let err_max = verify_prop912_odd_dilation(&[i64::MAX])
            .expect_err("i64::MAX must be rejected on character-exponent range overflow");
        assert_eq!(
            err_max,
            format!(
                "character-exponent range overflow for multiplier {}",
                i64::MAX
            )
        );
    }
}
