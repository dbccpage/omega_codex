//! Exact `Z[zeta_6]` 800-corner `R`-invariant verifier (Cárdenes Wuttig–Tindall)
//! separating `F_6` (`400 × 0`) from Tao's `S_6` (`40 × 0`, `360 × 243`),
//! plus the sixth-root transition bridge `F^T(e^{i pi/3}, 1)` (`256 × 0`,
//! `108 × 27`, `36 × 243`) and negative controls.
//!
//! Zero floating-point arithmetic anywhere in this module.
//! AuthorityEffect: None.

use serde::Serialize;
use std::collections::BTreeMap;

/// AuthorityEffect constant carried by all report structs in this module.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Standard Fourier matrix `F_6` in sixth-root exponents `t^((i*j) % 6)`.
pub const F6_SIXTH_ROOT_EXPONENTS: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 1, 2, 3, 4, 5],
    [0, 2, 4, 0, 2, 4],
    [0, 3, 0, 3, 0, 3],
    [0, 4, 2, 0, 4, 2],
    [0, 5, 4, 3, 2, 1],
];

/// Tao's isolated Hadamard matrix `S_6` in sixth-root exponents (`2 * [0, 1, 2]`).
pub const TAO_SIXTH_ROOT_EXPONENTS: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 2, 4, 4, 2],
    [0, 2, 0, 2, 4, 4],
    [0, 4, 2, 0, 2, 4],
    [0, 4, 4, 2, 0, 2],
    [0, 2, 4, 4, 2, 0],
];

/// Sixth-root transition `F^T(e^{i pi/3}, 1)` from Jaswal Appendix A.2 Exception #3 (`T_1`).
pub const FT_ZETA6_ONE_EXPONENTS: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 4, 2, 1, 5, 3],
    [0, 2, 4, 0, 2, 4],
    [0, 0, 0, 3, 3, 3],
    [0, 4, 2, 4, 2, 0],
    [0, 2, 4, 3, 5, 1],
];

/// Exact element `a + b * t` of `Z[zeta_6] = Z[t] / (t^2 - t + 1)` where `t = e^{i pi/3}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct Zeta6Int {
    pub a: i64,
    pub b: i64,
}

impl Zeta6Int {
    pub const ZERO: Self = Self { a: 0, b: 0 };

    pub const fn new(a: i64, b: i64) -> Self {
        Self { a, b }
    }

    pub const fn sixth_root(exp: u8) -> Self {
        match exp % 6 {
            0 => Self { a: 1, b: 0 },
            1 => Self { a: 0, b: 1 },
            2 => Self { a: -1, b: 1 },
            3 => Self { a: -1, b: 0 },
            4 => Self { a: 0, b: -1 },
            _ => Self { a: 1, b: -1 },
        }
    }

    pub const fn add(self, other: Self) -> Self {
        Self {
            a: self.a + other.a,
            b: self.b + other.b,
        }
    }

    pub const fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
        }
    }

    /// Multiply using `t^2 = t - 1`.
    pub const fn mul(self, other: Self) -> Self {
        Self {
            a: self.a * other.a - self.b * other.b,
            b: self.a * other.b + self.b * other.a + self.b * other.b,
        }
    }

    /// Conjugate using `conj(t) = 1 - t`.
    pub const fn conj(self) -> Self {
        Self {
            a: self.a + self.b,
            b: -self.b,
        }
    }

    /// Exact squared modulus `|a + b t|^2 = a^2 + ab + b^2`.
    pub const fn norm_sq(self) -> i128 {
        let a = self.a as i128;
        let b = self.b as i128;
        a * a + a * b + b * b
    }

    /// Exact `2 Re(a + b t) = 2a + b`.
    pub const fn two_re(self) -> i128 {
        2 * (self.a as i128) + (self.b as i128)
    }
}

/// Exact integer invariants computed for a single `3x3` corner `(rows, cols)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CornerEvaluation {
    pub rows: [usize; 3],
    pub cols: [usize; 3],
    pub x: i128,
    pub y: i128,
    pub z: i128,
    pub p: i128,
    pub j: i128,
    pub g: i128,
    pub eta: i128,
    pub chi: i128,
    pub r: i128,
}

/// Exact verification report for the 800-corner `R`-invariant (`F_6` vs Tao) and
/// the `F^T(e^{i pi/3}, 1)` bridge matrix.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExceptionalCornersReport {
    pub authority_effect: &'static str,
    pub total_corners_checked: usize,
    pub f6_is_hadamard: bool,
    pub tao_is_hadamard: bool,
    pub ft_zeta6_one_is_hadamard: bool,
    pub f6_r_census: BTreeMap<i128, usize>,
    pub tao_r_census: BTreeMap<i128, usize>,
    pub ft_zeta6_one_r_census: BTreeMap<i128, usize>,
    pub f6_separated_from_tao: bool,
    pub ft_zeta6_one_separated_from_f6_and_tao: bool,
    pub tao_zero_corner_countermodel_r: i128,
    pub tao_positive_corner_witness_r: i128,
    pub perturbed_f6_negative_corner_r: i128,
    pub accepted: bool,
}

fn strictly_increasing_triples() -> Vec<[usize; 3]> {
    let mut out = Vec::with_capacity(20);
    for i in 0..6 {
        for j in (i + 1)..6 {
            for k in (j + 1)..6 {
                out.push([i, j, k]);
            }
        }
    }
    out
}

/// Check exact complex Hadamard orthogonality `M M^* = 6 I_6` for a sixth-root matrix.
pub fn is_sixth_root_hadamard(matrix: &[[u8; 6]; 6]) -> bool {
    for i in 0..6 {
        for j in 0..6 {
            let mut sum = Zeta6Int::ZERO;
            for k in 0..6 {
                let diff = (matrix[i][k] % 6 + 6 - matrix[j][k] % 6) % 6;
                sum = sum.add(Zeta6Int::sixth_root(diff));
            }
            let expected = if i == j {
                Zeta6Int::new(6, 0)
            } else {
                Zeta6Int::ZERO
            };
            if sum != expected {
                return false;
            }
        }
    }
    true
}

fn neg_diff_sum(matrix: &[[u8; 6]; 6], r1: usize, r2: usize, cols: [usize; 3]) -> Zeta6Int {
    let mut acc = Zeta6Int::ZERO;
    for c in cols {
        let diff = (matrix[r2][c] % 6 + 6 - matrix[r1][c] % 6) % 6;
        acc = acc.add(Zeta6Int::sixth_root(diff));
    }
    acc.neg()
}

/// Evaluate the exact Cárdenes Wuttig–Tindall corner invariant `R = 4 g^2 eta - chi^2`
/// on a `3x3` corner `(rows, cols)` of a sixth-root matrix.
pub fn evaluate_corner_sixth_root(
    matrix: &[[u8; 6]; 6],
    rows: [usize; 3],
    cols: [usize; 3],
) -> CornerEvaluation {
    let s = neg_diff_sum(matrix, rows[0], rows[1], cols);
    let t0 = neg_diff_sum(matrix, rows[0], rows[2], cols);
    let r_vec = neg_diff_sum(matrix, rows[1], rows[2], cols);

    let x = s.norm_sq();
    let y = t0.norm_sq();
    let z = r_vec.norm_sq();
    let p = x + y + z;
    let j = s.mul(r_vec.mul(t0.conj())).two_re();
    let g = 27 - 3 * p + j;
    let eta = 9 - p + j;
    let chi = x * y + x * z + y * z - x * y * z - (p - 9) * (p - 18) + (p - 15) * j;
    let r = 4 * g * g * eta - chi * chi;

    CornerEvaluation {
        rows,
        cols,
        x,
        y,
        z,
        p,
        j,
        g,
        eta,
        chi,
        r,
    }
}

/// Compute the exact histogram of `R` values over all `C(6, 3)^2 = 400` corners of `matrix`.
pub fn corner_r_census(matrix: &[[u8; 6]; 6]) -> BTreeMap<i128, usize> {
    let triples = strictly_increasing_triples();
    let mut counts = BTreeMap::new();
    for &rows in &triples {
        for &cols in &triples {
            let eval = evaluate_corner_sixth_root(matrix, rows, cols);
            *counts.entry(eval.r).or_insert(0) += 1;
        }
    }
    counts
}

/// Run the full exact 800-corner `R`-invariant certification separating `F_6` from Tao's `S_6`,
/// plus the `F^T(e^{i pi/3}, 1)` bridge matrix and built-in countermodels.
pub fn verify_exceptional_corners_800() -> Result<ExceptionalCornersReport, String> {
    let f6_is_hadamard = is_sixth_root_hadamard(&F6_SIXTH_ROOT_EXPONENTS);
    if !f6_is_hadamard {
        return Err("F_6 failed sixth-root Hadamard orthogonality".to_string());
    }
    let tao_is_hadamard = is_sixth_root_hadamard(&TAO_SIXTH_ROOT_EXPONENTS);
    if !tao_is_hadamard {
        return Err("Tao S_6 failed sixth-root Hadamard orthogonality".to_string());
    }
    let ft_zeta6_one_is_hadamard = is_sixth_root_hadamard(&FT_ZETA6_ONE_EXPONENTS);
    if !ft_zeta6_one_is_hadamard {
        return Err("F^T(e^{i pi/3}, 1) failed sixth-root Hadamard orthogonality".to_string());
    }

    let f6_r_census = corner_r_census(&F6_SIXTH_ROOT_EXPONENTS);
    let tao_r_census = corner_r_census(&TAO_SIXTH_ROOT_EXPONENTS);
    let ft_zeta6_one_r_census = corner_r_census(&FT_ZETA6_ONE_EXPONENTS);

    let expected_f6 = BTreeMap::from([(0i128, 400usize)]);
    let expected_tao = BTreeMap::from([(0i128, 40usize), (243i128, 360usize)]);
    let expected_ft = BTreeMap::from([(0i128, 256usize), (27i128, 108usize), (243i128, 36usize)]);

    if f6_r_census != expected_f6 {
        return Err(format!(
            "F_6 corner R-census mismatch: got {f6_r_census:?}, expected {expected_f6:?}"
        ));
    }
    if tao_r_census != expected_tao {
        return Err(format!(
            "Tao S_6 corner R-census mismatch: got {tao_r_census:?}, expected {expected_tao:?}"
        ));
    }
    if ft_zeta6_one_r_census != expected_ft {
        return Err(format!(
            "F^T(e^{{i pi/3}}, 1) corner R-census mismatch: got {ft_zeta6_one_r_census:?}, expected {expected_ft:?}"
        ));
    }

    let tao_zero_corner_countermodel_r =
        evaluate_corner_sixth_root(&TAO_SIXTH_ROOT_EXPONENTS, [0, 1, 2], [0, 3, 5]).r;
    let tao_positive_corner_witness_r =
        evaluate_corner_sixth_root(&TAO_SIXTH_ROOT_EXPONENTS, [0, 1, 2], [0, 1, 2]).r;
    if tao_zero_corner_countermodel_r != 0 || tao_positive_corner_witness_r != 243 {
        return Err(format!(
            "Tao concrete corner witness mismatch: zero={tao_zero_corner_countermodel_r}, pos={tao_positive_corner_witness_r}"
        ));
    }

    let mut perturbed = F6_SIXTH_ROOT_EXPONENTS;
    perturbed[1][1] = 2;
    let perturbed_f6_negative_corner_r =
        evaluate_corner_sixth_root(&perturbed, [0, 1, 2], [1, 3, 4]).r;
    if is_sixth_root_hadamard(&perturbed) || perturbed_f6_negative_corner_r != -1701 {
        return Err(format!(
            "perturbed F_6 negative control mismatch: r={perturbed_f6_negative_corner_r}"
        ));
    }

    let f6_separated_from_tao = f6_r_census != tao_r_census;
    let ft_zeta6_one_separated_from_f6_and_tao =
        ft_zeta6_one_r_census != f6_r_census && ft_zeta6_one_r_census != tao_r_census;

    Ok(ExceptionalCornersReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        total_corners_checked: f6_r_census.values().sum::<usize>()
            + tao_r_census.values().sum::<usize>(),
        f6_is_hadamard,
        tao_is_hadamard,
        ft_zeta6_one_is_hadamard,
        f6_r_census,
        tao_r_census,
        ft_zeta6_one_r_census,
        f6_separated_from_tao,
        ft_zeta6_one_separated_from_f6_and_tao,
        tao_zero_corner_countermodel_r,
        tao_positive_corner_witness_r,
        perturbed_f6_negative_corner_r,
        accepted: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn permute_and_rephase(
        matrix: &[[u8; 6]; 6],
        row_perm: [usize; 6],
        col_perm: [usize; 6],
        row_phases: [u8; 6],
        col_phases: [u8; 6],
    ) -> [[u8; 6]; 6] {
        let mut out = [[0u8; 6]; 6];
        for i in 0..6 {
            for j in 0..6 {
                out[i][j] = (matrix[row_perm[i]][col_perm[j]] + row_phases[i] + col_phases[j]) % 6;
            }
        }
        out
    }

    #[test]
    fn verify_800_corner_census_and_ft_bridge() {
        let report = verify_exceptional_corners_800()
            .expect("800-corner R-invariant verification must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.total_corners_checked, 800);
        assert!(report.f6_is_hadamard);
        assert!(report.tao_is_hadamard);
        assert!(report.ft_zeta6_one_is_hadamard);
        assert_eq!(report.f6_r_census, BTreeMap::from([(0, 400)]));
        assert_eq!(report.tao_r_census, BTreeMap::from([(0, 40), (243, 360)]));
        assert_eq!(
            report.ft_zeta6_one_r_census,
            BTreeMap::from([(0, 256), (27, 108), (243, 36)])
        );
        assert!(report.f6_separated_from_tao);
        assert!(report.ft_zeta6_one_separated_from_f6_and_tao);
        assert_eq!(report.tao_zero_corner_countermodel_r, 0);
        assert_eq!(report.tao_positive_corner_witness_r, 243);
        assert_eq!(report.perturbed_f6_negative_corner_r, -1701);
    }

    #[test]
    fn negative_controls_perturbed_f6_all_ones_and_single_corner_countermodel() {
        // NC-1: Perturbing F_6[1][1] from 1 to 2 destroys Hadamard orthogonality and produces negative R.
        let mut perturbed = F6_SIXTH_ROOT_EXPONENTS;
        perturbed[1][1] = 2;
        assert!(!is_sixth_root_hadamard(&perturbed));
        let census = corner_r_census(&perturbed);
        assert_eq!(census.get(&0).copied(), Some(312));
        let neg_count: usize = census.iter().filter(|(&r, _)| r < 0).map(|(_, &c)| c).sum();
        assert_eq!(neg_count, 30);
        assert_eq!(
            evaluate_corner_sixth_root(&perturbed, [0, 1, 2], [1, 3, 4]).r,
            -1701
        );
        assert_eq!(
            evaluate_corner_sixth_root(&perturbed, [0, 1, 2], [0, 1, 2]).r,
            243
        );

        // NC-2: All-ones matrix fails Hadamard check and yields strongly negative R = -5038848.
        let all_ones = [[0u8; 6]; 6];
        assert!(!is_sixth_root_hadamard(&all_ones));
        assert_eq!(
            evaluate_corner_sixth_root(&all_ones, [0, 1, 2], [0, 1, 2]).r,
            -5_038_848
        );

        // NC-3: Single-corner R = 0 on Tao does NOT imply equivalence to F_6.
        assert_eq!(
            evaluate_corner_sixth_root(&TAO_SIXTH_ROOT_EXPONENTS, [0, 1, 2], [0, 3, 5]).r,
            0
        );
        assert_eq!(
            evaluate_corner_sixth_root(&TAO_SIXTH_ROOT_EXPONENTS, [0, 1, 2], [0, 1, 2]).r,
            243
        );
    }

    #[test]
    fn corner_r_census_is_monomial_equivalence_invariant() {
        let rp = [2, 5, 0, 4, 1, 3];
        let cp = [4, 1, 5, 0, 3, 2];
        let rph = [1, 4, 2, 5, 0, 3];
        let cph = [3, 0, 5, 2, 4, 1];

        let tao_equiv = permute_and_rephase(&TAO_SIXTH_ROOT_EXPONENTS, rp, cp, rph, cph);
        assert!(is_sixth_root_hadamard(&tao_equiv));
        assert_eq!(
            corner_r_census(&tao_equiv),
            corner_r_census(&TAO_SIXTH_ROOT_EXPONENTS)
        );

        let ft_equiv = permute_and_rephase(&FT_ZETA6_ONE_EXPONENTS, rp, cp, rph, cph);
        assert!(is_sixth_root_hadamard(&ft_equiv));
        assert_eq!(
            corner_r_census(&ft_equiv),
            corner_r_census(&FT_ZETA6_ONE_EXPONENTS)
        );
    }
}

/// Oriented 2×2 cross ratios, with row pairs and column pairs in lexicographic order.
#[derive(Debug, Serialize)]
pub struct TaoCrossRatios {
    pub authority_effect: &'static str,
    pub exponents_mod24: Vec<i64>,
    pub histogram: BTreeMap<i64, usize>,
    pub accepted: bool,
}

pub fn tao_cross_ratios(input: Option<[[i64; 6]; 6]>) -> Result<TaoCrossRatios, String> {
    let chart = crate::frame_potential::TAO_PHASES.map(|row| row.map(|x| 8 * x));
    let phases = input
        .unwrap_or(chart)
        .map(|row| row.map(|x| x.rem_euclid(24)));
    let mut exponents_mod24 = Vec::with_capacity(225);
    let mut histogram = BTreeMap::new();
    for i in 0..6 {
        for j in i + 1..6 {
            for a in 0..6 {
                for b in a + 1..6 {
                    let exponent =
                        (phases[i][a] + phases[j][b] - phases[i][b] - phases[j][a]).rem_euclid(24);
                    let expected =
                        (chart[i][a] + chart[j][b] - chart[i][b] - chart[j][a]).rem_euclid(24);
                    if exponent != expected {
                        return Err(format!(
                            "unexpected Tao cross ratio at rows {i},{j} columns {a},{b}"
                        ));
                    }
                    exponents_mod24.push(exponent);
                    *histogram.entry(exponent).or_default() += 1;
                }
            }
        }
    }
    if histogram != BTreeMap::from([(0, 45), (8, 93), (16, 87)]) {
        return Err("Tao cross-ratio histogram differs".into());
    }
    Ok(TaoCrossRatios {
        authority_effect: AUTHORITY_EFFECT_NONE,
        exponents_mod24,
        histogram,
        accepted: true,
    })
}
