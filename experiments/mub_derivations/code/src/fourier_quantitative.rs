//! Quantitative 4-basis selector near the Fourier–Diţă family.
//!
//! Exact rationals only. Stage 0 records the live collar constants. Stage 1 is
//! monomial phase flattening in `apply_unit_phases`: unit signs preserve
//! `norm_sq`. FOURIER-TRANSPORT is that equality, so a deviation already above
//! `η_Fourier = 1/40_000` remains above `ε_Fourier = 1/1_000_000`.
//!
//! This module does not build a cover. The collar slack `1/4_000_000` compares
//! radii. The recorded global leaf margin `15/2^39` is below `ε_Fourier`. The
//! squared enclosure of the `1/√6` model still contains `1/6`, so a midpoint
//! residue is not a gap of an exact Fourier entry.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

pub const SCALE_EXP: u32 = 28;

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Certified collar radius `eps_cert = 3/2000`.
pub fn eps_cert() -> BigRational {
    rat(3, 2000)
}

/// Transported box radius `eps_target = 1/1000`.
pub fn eps_target() -> BigRational {
    rat(1, 1000)
}

/// Selector threshold `ε_Fourier = 1/1_000_000`.
pub fn eps_fourier() -> BigRational {
    rat(1, 1_000_000)
}

/// Audited Fourier separation `η_Fourier = 1/40_000`.
///
/// Callers that already hold a deviation above this value may transport it.
/// This constant is not derived from `dita_torus_global_cover.json`.
pub fn eta_fourier() -> BigRational {
    rat(1, 40_000)
}

/// Declared global-cover leaf margin `15/549755813888 = 15/2^39`.
pub fn global_leaf_margin() -> BigRational {
    rat(15, 549_755_813_888)
}

/// `(3/2000)^2 - 2(1/1000)^2`.
pub fn collar_slack() -> BigRational {
    let cert = eps_cert();
    let target = eps_target();
    &cert * &cert - (rat(2, 1) * &target * &target)
}

/// Greatest multiple of `2^{-scale}` that does not exceed `value`, in units of that quantum.
pub fn dyadic_lower_units(value: &BigRational, scale_exp: u32) -> BigInt {
    let scaled_num = value.numer() * (BigInt::from(1u32) << scale_exp);
    scaled_num.div_floor(value.denom())
}

/// A positive rational clears zero at this scale when its dyadic lower bound is at least one unit.
pub fn clears_zero_at_scale(value: &BigRational, scale_exp: u32) -> bool {
    value.is_positive() && dyadic_lower_units(value, scale_exp) >= BigInt::from(1u32)
}

/// Normalized overlap `1/2` of `(1,0,…)` and `(1,1,0,…)`, a non-`ortho_edge` sample.
pub fn sample_non_ortho_overlap() -> BigRational {
    rat(1, 2)
}

pub fn sample_non_ortho_clears_zero() -> bool {
    clears_zero_at_scale(&sample_non_ortho_overlap(), SCALE_EXP)
}

/// `(2449/6000)^2 < 1/6 < (2450/6000)^2`.
///
/// The rational tube around `1/√6` still contains the exact Fourier value.
pub fn near_fourier_square_enclosure_contains_sixth() -> bool {
    let lo = rat(2449, 6000);
    let hi = rat(2450, 6000);
    let sixth = rat(1, 6);
    &lo * &lo < sixth && sixth < &hi * &hi
}

/// A deviation already above `η_Fourier` is above `ε_Fourier`.
pub fn transport_audited_gap(deviation: &BigRational) -> bool {
    deviation > &eta_fourier() && deviation > &eps_fourier()
}

/// Stage 0: collar slack, `η_Fourier`, the leaf-margin comparison, and the scale-`2^28` sample.
pub fn stage0_identities_hold() -> bool {
    let slack = collar_slack();
    slack == rat(1, 4_000_000)
        && slack.is_positive()
        && slack < eps_fourier()
        && eta_fourier() == rat(25, 1_000_000)
        && eta_fourier() > rat(14, 1_000_000)
        && eta_fourier() > eps_fourier()
        && global_leaf_margin().is_positive()
        && global_leaf_margin() < eps_fourier()
        && near_fourier_square_enclosure_contains_sixth()
        && sample_non_ortho_clears_zero()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatComplex {
    pub re: BigRational,
    pub im: BigRational,
}

impl RatComplex {
    pub fn new(re: BigRational, im: BigRational) -> Self {
        Self { re, im }
    }

    pub fn real(re: BigRational) -> Self {
        Self {
            re,
            im: BigRational::zero(),
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: -self.im.clone(),
        }
    }

    pub fn norm_sq(&self) -> BigRational {
        &self.re * &self.re + &self.im * &self.im
    }
}

/// Column-major basis: `columns[j][k]` is coordinate `k` of column `j`.
pub type Basis6 = [[RatComplex; 6]; 6];

pub fn column_inner(left: &Basis6, right: &Basis6, i: usize, j: usize) -> RatComplex {
    let mut re = BigRational::zero();
    let mut im = BigRational::zero();
    for k in 0..6 {
        let u = left[i][k].conj();
        let v = &right[j][k];
        re += &u.re * &v.re - &u.im * &v.im;
        im += &u.re * &v.im + &u.im * &v.re;
    }
    RatComplex::new(re, im)
}

pub fn squared_overlap_deviation(left: &Basis6, right: &Basis6, i: usize, j: usize) -> BigRational {
    (column_inner(left, right, i, j).norm_sq() - rat(1, 6)).abs()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourierSelection {
    pub r: u8,
    pub s: u8,
    pub i: u8,
    pub j: u8,
    pub deviation: BigRational,
}

/// Deterministic argmax of `||⟨b_r,i, b_s,j⟩|^2 - 1/6|` over the six basis pairs.
pub fn select_quantitative_gap(bases: &[Basis6; 4]) -> FourierSelection {
    let mut best: Option<FourierSelection> = None;
    for r in 0..4 {
        for s in (r + 1)..4 {
            for i in 0..6 {
                for j in 0..6 {
                    let deviation = squared_overlap_deviation(&bases[r], &bases[s], i, j);
                    let replace = match &best {
                        None => true,
                        Some(cur) => deviation > cur.deviation,
                    };
                    if replace {
                        best = Some(FourierSelection {
                            r: r as u8,
                            s: s as u8,
                            i: i as u8,
                            j: j as u8,
                            deviation,
                        });
                    }
                }
            }
        }
    }
    best.expect("a four-basis tuple has a pair")
}

pub fn identity_basis() -> Basis6 {
    let zero = RatComplex::real(BigRational::zero());
    let mut columns: Basis6 = std::array::from_fn(|_| std::array::from_fn(|_| zero.clone()));
    for k in 0..6 {
        columns[k][k] = RatComplex::real(rat(1, 1));
    }
    columns
}

pub fn swap01_basis() -> Basis6 {
    let mut basis = identity_basis();
    basis.swap(0, 1);
    basis
}

fn rc(re_n: i64, re_d: i64, im_n: i64, im_d: i64) -> RatComplex {
    RatComplex::new(rat(re_n, re_d), rat(im_n, im_d))
}

/// Rational midpoint model of normalized `F^T(0,0)`.
pub fn rational_fourier_dita_00() -> Basis6 {
    let one = rc(4899, 12000, 0, 1);
    let omega = rc(-4899, 24000, 2829, 8000);
    let omega2 = rc(-4899, 24000, -2829, 8000);
    let block = [
        [one.clone(), one.clone(), one.clone()],
        [one.clone(), omega.clone(), omega2.clone()],
        [one, omega2, omega],
    ];
    let zero = RatComplex::real(BigRational::zero());
    let mut columns: Basis6 = std::array::from_fn(|_| std::array::from_fn(|_| zero.clone()));
    for row in 0..3 {
        for col in 0..3 {
            let value = block[row][col].clone();
            columns[col][row] = value.clone();
            columns[col + 3][row] = value.clone();
            columns[col][row + 3] = value.clone();
            columns[col + 3][row + 3] = RatComplex::new(-value.re, -value.im);
        }
    }
    columns
}

/// Integer evidence that `2449/1000 < √6 < 2450/1000` and `1414/1000 < √2 < 1415/1000`.
pub fn sqrt_integer_bounds_hold() -> bool {
    let six_lo = BigInt::from(2449i32) * BigInt::from(2449i32);
    let six_hi = BigInt::from(2450i32) * BigInt::from(2450i32);
    let two_lo = BigInt::from(1414i32) * BigInt::from(1414i32);
    let two_hi = BigInt::from(1415i32) * BigInt::from(1415i32);
    let million = BigInt::from(1_000_000i32);
    six_lo < BigInt::from(6i32) * &million
        && six_hi > BigInt::from(6i32) * &million
        && two_lo < BigInt::from(2i32) * &million
        && two_hi > BigInt::from(2i32) * million
}

fn in_closed(value: &BigRational, lo: BigRational, hi: BigRational, tol: &BigRational) -> bool {
    lo <= *value && *value <= hi && &hi - &lo <= *tol
}

/// Each real and imaginary part lies in a certified enclosure of width at most `1/1000`.
pub fn fourier_model_within_target(model: &Basis6) -> bool {
    if !sqrt_integer_bounds_hold() {
        return false;
    }
    let tol = eps_target();
    let one_lo = rat(2449, 6000);
    let one_hi = rat(2450, 6000);
    let half_lo = rat(-2450, 12000);
    let half_hi = rat(-2449, 12000);
    let imag_lo = rat(1414, 4000);
    let imag_hi = rat(1415, 4000);
    let zero = BigRational::zero();
    for row in 0..6 {
        for col in 0..6 {
            let entry = &model[col][row];
            let br = row % 3;
            let bc = col % 3;
            let neg = row >= 3 && col >= 3;
            let (re_lo, re_hi, im_lo, im_hi) = match (br, bc, neg) {
                (1, 1, false) | (2, 2, false) => (
                    half_lo.clone(),
                    half_hi.clone(),
                    imag_lo.clone(),
                    imag_hi.clone(),
                ),
                (1, 2, false) | (2, 1, false) => (
                    half_lo.clone(),
                    half_hi.clone(),
                    -imag_hi.clone(),
                    -imag_lo.clone(),
                ),
                (1, 1, true) | (2, 2, true) => (
                    -half_hi.clone(),
                    -half_lo.clone(),
                    -imag_hi.clone(),
                    -imag_lo.clone(),
                ),
                (1, 2, true) | (2, 1, true) => (
                    -half_hi.clone(),
                    -half_lo.clone(),
                    imag_lo.clone(),
                    imag_hi.clone(),
                ),
                (_, _, false) => (one_lo.clone(), one_hi.clone(), zero.clone(), zero.clone()),
                (_, _, true) => (-one_hi.clone(), -one_lo.clone(), zero.clone(), zero.clone()),
            };
            if !in_closed(&entry.re, re_lo, re_hi, &tol)
                || !in_closed(&entry.im, im_lo, im_hi, &tol)
            {
                return false;
            }
        }
    }
    true
}

pub fn representative_quadruple() -> [Basis6; 4] {
    let fourier = rational_fourier_dita_00();
    // The fourth basis is a second copy of the identity. The Fourier model stays
    // the near-`F^T` transition, and the identity/swap pair supplies the gap.
    [identity_basis(), fourier, swap01_basis(), identity_basis()]
}

/// Right and left monomial signs. Unit signs preserve every entry's squared modulus.
pub fn apply_unit_phases(basis: &Basis6, row_sign: &[i8; 6], col_sign: &[i8; 6]) -> Option<Basis6> {
    if row_sign.iter().any(|s| *s != 1 && *s != -1) || col_sign.iter().any(|s| *s != 1 && *s != -1)
    {
        return None;
    }
    let phased = std::array::from_fn(|col| {
        std::array::from_fn(|row| {
            let sign = i64::from(row_sign[row]) * i64::from(col_sign[col]);
            let entry = &basis[col][row];
            RatComplex::new(
                &entry.re * BigRational::from_integer(BigInt::from(sign)),
                &entry.im * BigRational::from_integer(BigInt::from(sign)),
            )
        })
    });
    Some(phased)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fourier_quantitative_selector_gap() {
        assert!(stage0_identities_hold());
        assert_eq!(collar_slack(), rat(1, 4_000_000));
        assert!(collar_slack() < eps_fourier());
        assert!(global_leaf_margin() < eps_fourier());
        assert!(near_fourier_square_enclosure_contains_sixth());
        assert_eq!(eta_fourier(), rat(25, 1_000_000));
        assert!(rat(25, 1_000_000) > rat(14, 1_000_000));
        assert!(rat(1, 40_000) > rat(1, 1_000_000));
        assert!(transport_audited_gap(&rat(5, 6)));

        let mut dot = 0i64;
        let mut left_norm = 0i64;
        let mut right_norm = 0i64;
        let left = [1i64, 0, 0, 0, 0, 0];
        let right_vec = [1i64, 1, 0, 0, 0, 0];
        for k in 0..6 {
            dot += left[k] * right_vec[k];
            left_norm += left[k] * left[k];
            right_norm += right_vec[k] * right_vec[k];
        }
        let sample = rat(dot * dot, left_norm * right_norm);
        assert_eq!(sample, sample_non_ortho_overlap());
        assert!(clears_zero_at_scale(&sample, SCALE_EXP));
        assert!(dyadic_lower_units(&sample, SCALE_EXP) >= BigInt::from(1u32));

        let bases = representative_quadruple();
        assert!(fourier_model_within_target(&bases[1]));
        for col in 0..6 {
            for row in 0..6 {
                let entry = &bases[1][col][row];
                assert_eq!(entry.norm_sq(), entry.conj().norm_sq());
            }
        }
        let phased = apply_unit_phases(&bases[1], &[-1, 1, 1, 1, 1, 1], &[1, -1, 1, 1, 1, 1])
            .expect("unit signs");
        assert_eq!(
            column_inner(&bases[0], &bases[1], 0, 0).norm_sq(),
            column_inner(&bases[0], &phased, 0, 0).norm_sq()
        );

        // Midpoint residue of the rational `1/√6` model. The squared enclosure
        // still contains `1/6`, so this residue is not an exact Fourier gap.
        let fourier_entry = squared_overlap_deviation(&bases[0], &bases[1], 0, 0);
        assert!(fourier_entry > eps_fourier());
        assert!(near_fourier_square_enclosure_contains_sixth());

        let first = select_quantitative_gap(&bases);
        let second = select_quantitative_gap(&bases);
        assert_eq!(first, second);
        assert_eq!((first.r, first.s, first.i, first.j), (0, 2, 0, 1));
        let picked = squared_overlap_deviation(
            &bases[first.r as usize],
            &bases[first.s as usize],
            first.i as usize,
            first.j as usize,
        );
        assert_eq!(first.deviation, picked);
        assert!(picked > eps_fourier());
        assert!(picked > eta_fourier());
        println!(
            "selection=({}, {}, {}, {}) deviation={}/{} slack={}/{} eta={}/{} sample_units={}",
            first.r,
            first.s,
            first.i,
            first.j,
            picked.numer(),
            picked.denom(),
            collar_slack().numer(),
            collar_slack().denom(),
            eta_fourier().numer(),
            eta_fourier().denom(),
            dyadic_lower_units(&sample, SCALE_EXP)
        );
    }
}
