//! Exact `Cyc24` Fourier cross-ratio landing and diagonal phase-gauge verifier.
//!
//! AuthorityEffect: None.
//! Evaluates genuine `6x6` complex matrices over `Q(zeta_24)` on terms of explicit
//! Hadamard orthogonality (`H H* = 6 I_6`, `H* H = 6 I_6`), unimodularity of all 225
//! `2x2` conjugate cross-ratios, sixth-root-of-unity landing (`cr^6 == 1`), and
//! invariance under nontrivial left/right diagonal `Cyc24` phase gauges.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::native::exact::d6_exact_curvature_cochain::D;
use crate::native::exact::mub6_f6_chart::f6_family_columns;
use crate::native::exact::mub6_field::sqrt6;
use crate::native::exact::mub6_firewall::{AUTHORITY_EFFECT, FIREWALL};
use crate::native::exact::mub6_matrix6::{
    evaluate_all_225_cross_ratios, matrix_adjoint, root24_exponent, Matrix6, NUM_SUBMATRICES_225,
};
use crate::native::exact::mub6_normalized_triples::is_unscaled_hadamard;
use crate::native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6;
use engine_number_theory::cyclotomic::Cyc24;

/// Nontrivial `24`th-root diagonal row and column phase gauges used to verify
/// invariance of all 225 `2x2` conjugate cross-ratios under `H -> D_L H D_R`.
pub const LEFT_GAUGE_EXPS: [i32; D] = [0, 1, 5, 7, 13, 19];
pub const RIGHT_GAUGE_EXPS: [i32; D] = [2, 3, 11, 14, 17, 23];

/// All 6 discrete affine Fourier `(dx, dy)` parameters corresponding to the genuine Diţă seeds.
pub const SIX_DITA_FOURIER_SEEDS: [(i64, i64); 6] = [
    (0, 8),
    (0, 16),
    (8, 0),
    (8, 8),
    (16, 0),
    (16, 16),
];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FourierMatrixLandingReport {
    pub hadamard_verified: bool,
    pub submatrices_checked: usize,
    pub unimodular_cross_ratios: bool,
    pub sixth_root_landing_count: usize,
    pub sixth_root_landing_verified: bool,
    pub cube_root_landing_count: usize,
    pub minus_one_count: usize,
    pub exponent_histogram: BTreeMap<i64, usize>,
    pub gauge_invariance_certified: bool,
    pub is_valid_fourier_landing: bool,
    pub mub_nonexistence_established: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FourierLandingReceipt {
    pub status: String,
    pub authority_effect: String,
    pub firewall: String,
    pub mub_nonexistence_established: bool,
    pub standard_f6_verified: bool,
    pub cross_ratio_invariant_valid: bool,
    pub sixth_root_landing_verified: bool,
    pub gauge_invariance_certified: bool,
    pub fourier_cross_ratio: String,
    pub submatrices_per_matrix: usize,
    pub constituent_triples_checked: usize,
    pub f6_exponent_histogram: BTreeMap<i64, usize>,
}

fn cyc24_pow_u32(z: &Cyc24, exp: u32) -> Cyc24 {
    let mut acc = Cyc24::one();
    for _ in 0..exp {
        acc = acc.mul(z);
    }
    acc
}

/// Converts normalized `f6_family_columns(dx, dy)` into the unscaled `6x6` unimodular matrix
/// `H = sqrt(6) * F_6(dx, dy)` over `Cyc24`.
pub fn unscaled_f6_family_matrix(dx: i64, dy: i64) -> Matrix6 {
    let cols = f6_family_columns(dx, dy);
    let s6 = sqrt6();
    std::array::from_fn(|row| std::array::from_fn(|col| s6.mul(&cols[col][row])))
}

/// Applies unimodular diagonal left and right `Cyc24` phase gauges `D_L H D_R`
/// with `(D_L)_{rr} = zeta_24^{row_exps[r]}` and `(D_R)_{cc} = zeta_24^{col_exps[c]}`.
pub fn apply_diagonal_phase_gauge(
    h: &Matrix6,
    row_exps: &[i32; D],
    col_exps: &[i32; D],
) -> Matrix6 {
    let row_phases: [Cyc24; D] = std::array::from_fn(|r| Cyc24::zeta24(row_exps[r]));
    let col_phases: [Cyc24; D] = std::array::from_fn(|c| Cyc24::zeta24(col_exps[c]));
    std::array::from_fn(|r| {
        std::array::from_fn(|c| row_phases[r].mul(&h[r][c]).mul(&col_phases[c]))
    })
}

/// Evaluates exact `Cyc24` Hadamard orthogonality, 225 `2x2` cross-ratios, sixth-root landing,
/// and nontrivial diagonal phase-gauge invariance on a single `6x6` matrix `h`.
pub fn verify_fourier_landing_matrix(h: &Matrix6) -> FourierMatrixLandingReport {
    let hadamard_verified = is_unscaled_hadamard(h) && is_unscaled_hadamard(&matrix_adjoint(h));
    let crs = evaluate_all_225_cross_ratios(h);
    let submatrices_checked = crs.len();

    let one = Cyc24::one();
    let neg_one = one.neg();
    let mut unimodular_cross_ratios = submatrices_checked == NUM_SUBMATRICES_225;
    let mut sixth_root_landing_count = 0usize;
    let mut cube_root_landing_count = 0usize;
    let mut minus_one_count = 0usize;
    let mut exponent_histogram = BTreeMap::new();

    for cr in &crs {
        if cr.mul(&cr.conj()) != one {
            unimodular_cross_ratios = false;
        }
        if cyc24_pow_u32(cr, 6) == one {
            sixth_root_landing_count += 1;
        }
        if cyc24_pow_u32(cr, 3) == one {
            cube_root_landing_count += 1;
        }
        if cr == &neg_one {
            minus_one_count += 1;
        }
        if let Some(exp) = root24_exponent(cr) {
            *exponent_histogram.entry(exp).or_insert(0) += 1;
        }
    }

    let sixth_root_landing_verified = sixth_root_landing_count == NUM_SUBMATRICES_225;
    let h_gauged = apply_diagonal_phase_gauge(h, &LEFT_GAUGE_EXPS, &RIGHT_GAUGE_EXPS);
    let gauged_crs = evaluate_all_225_cross_ratios(&h_gauged);
    let gauge_invariance_certified =
        (!hadamard_verified
            || (is_unscaled_hadamard(&h_gauged) && is_unscaled_hadamard(&matrix_adjoint(&h_gauged))))
            && gauged_crs == crs;

    let is_valid_fourier_landing = hadamard_verified
        && unimodular_cross_ratios
        && sixth_root_landing_verified
        && gauge_invariance_certified;

    FourierMatrixLandingReport {
        hadamard_verified,
        submatrices_checked,
        unimodular_cross_ratios,
        sixth_root_landing_count,
        sixth_root_landing_verified,
        cube_root_landing_count,
        minus_one_count,
        exponent_histogram,
        gauge_invariance_certified,
        is_valid_fourier_landing,
        mub_nonexistence_established: false,
    }
}

fn expected_standard_f6_histogram() -> BTreeMap<i64, usize> {
    BTreeMap::from([(0, 36), (4, 26), (8, 60), (12, 45), (16, 48), (20, 10)])
}

fn expected_dita_seed_histogram() -> BTreeMap<i64, usize> {
    BTreeMap::from([(0, 36), (4, 18), (8, 56), (12, 45), (16, 52), (20, 18)])
}

/// Evaluates `standard_fourier_f6()` and all 6 unnormalized Diţă seed matrices
/// `sqrt(6) * F_6(dx, dy)` over `Cyc24`, checking Hadamard orthogonality, exact
/// sixth-root-of-unity cross-ratio histograms across all 225 `2x2` submatrices,
/// and diagonal phase-gauge invariance (`mub_nonexistence_established = false`).
pub fn verify_fourier_landing() -> FourierLandingReceipt {
    let f6 = standard_fourier_f6();
    let f6_rep = verify_fourier_landing_matrix(&f6);
    let standard_f6_verified =
        f6_rep.is_valid_fourier_landing && f6_rep.exponent_histogram == expected_standard_f6_histogram();

    let expected_seed_hist = expected_dita_seed_histogram();
    let mut constituent_triples_checked = 0usize;
    let mut cross_ratio_invariant_valid = standard_f6_verified;
    let mut sixth_root_landing_verified = f6_rep.sixth_root_landing_verified;
    let mut gauge_invariance_certified = f6_rep.gauge_invariance_certified;

    for &(dx, dy) in &SIX_DITA_FOURIER_SEEDS {
        let seed_mat = unscaled_f6_family_matrix(dx, dy);
        let rep = verify_fourier_landing_matrix(&seed_mat);
        if !rep.is_valid_fourier_landing || rep.exponent_histogram != expected_seed_hist {
            cross_ratio_invariant_valid = false;
            sixth_root_landing_verified &= rep.sixth_root_landing_verified;
            gauge_invariance_certified &= rep.gauge_invariance_certified;
            break;
        }
        sixth_root_landing_verified &= rep.sixth_root_landing_verified;
        gauge_invariance_certified &= rep.gauge_invariance_certified;
        constituent_triples_checked += 1;
    }

    let is_pass = standard_f6_verified
        && cross_ratio_invariant_valid
        && sixth_root_landing_verified
        && gauge_invariance_certified
        && constituent_triples_checked == SIX_DITA_FOURIER_SEEDS.len();

    FourierLandingReceipt {
        status: if is_pass {
            "PASS".to_string()
        } else {
            "FAIL".to_string()
        },
        authority_effect: AUTHORITY_EFFECT.to_string(),
        firewall: FIREWALL.to_string(),
        mub_nonexistence_established: false,
        standard_f6_verified,
        cross_ratio_invariant_valid,
        sixth_root_landing_verified,
        gauge_invariance_certified,
        fourier_cross_ratio: "cr^6=1".to_string(),
        submatrices_per_matrix: NUM_SUBMATRICES_225,
        constituent_triples_checked,
        f6_exponent_histogram: f6_rep.exponent_histogram,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_number_theory::rational::ri;

    #[test]
    fn test_fourier_landing_verification_on_f6_and_all_six_dita_seeds() {
        let receipt = verify_fourier_landing();
        assert_eq!(receipt.status, "PASS");
        assert!(receipt.standard_f6_verified);
        assert!(receipt.cross_ratio_invariant_valid);
        assert!(receipt.sixth_root_landing_verified);
        assert!(receipt.gauge_invariance_certified);
        assert!(!receipt.mub_nonexistence_established);
        assert_eq!(receipt.submatrices_per_matrix, 225);
        assert_eq!(receipt.constituent_triples_checked, 6);
        assert_eq!(
            receipt.f6_exponent_histogram,
            expected_standard_f6_histogram()
        );
    }

    #[test]
    fn test_fourier_landing_rejects_scaled_entry() {
        let mut h = standard_fourier_f6();
        h[0][0] = Cyc24::rat(ri(2));
        let rep = verify_fourier_landing_matrix(&h);
        assert!(!rep.hadamard_verified);
        assert!(!rep.unimodular_cross_ratios);
        assert!(!rep.is_valid_fourier_landing);
    }

    #[test]
    fn test_fourier_landing_rejects_unimodular_non_hadamard_matrices() {
        let j6: Matrix6 = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::one()));
        let rep_j6 = verify_fourier_landing_matrix(&j6);
        assert!(rep_j6.sixth_root_landing_verified);
        assert!(!rep_j6.hadamard_verified);
        assert!(!rep_j6.is_valid_fourier_landing);

        let mut flipped = standard_fourier_f6();
        flipped[1][1] = Cyc24::one();
        let rep_flipped = verify_fourier_landing_matrix(&flipped);
        assert!(!rep_flipped.hadamard_verified);
        assert!(!rep_flipped.is_valid_fourier_landing);
    }

    #[test]
    fn test_fourier_landing_rejects_hadamard_outside_sixth_root_locus() {
        let deformed = unscaled_f6_family_matrix(3, 7);
        let rep = verify_fourier_landing_matrix(&deformed);
        assert!(rep.hadamard_verified);
        assert!(rep.unimodular_cross_ratios);
        assert!(rep.gauge_invariance_certified);
        assert!(!rep.sixth_root_landing_verified);
        assert!(!rep.is_valid_fourier_landing);
    }
}
