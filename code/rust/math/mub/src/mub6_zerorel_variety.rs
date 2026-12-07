use std::fmt;
use std::sync::OnceLock;

use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

use crate::native::exact::d6_exact_curvature_cochain::{inner, ExactVec, D};
use crate::native::exact::mub6_constants::base_gap;
use crate::native::exact::mub6_cyclotomic_enclosure::{cyc24_real_imag_enclosure, SqrtBox};
use crate::native::exact::mub6_f6_chart::f6_family_columns;
use crate::native::exact::mub6_matrix6::{matrix_adjoint, matrix_mul, Matrix6};
use crate::native::exact::mub6_normalized_triples::is_unscaled_hadamard;
use crate::native::exact::mub6_tao_chart::tao_s6_matrix;
use engine_kernel::interval::Interval;
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::cyclotomic_field::CyclotomicNumber;
use engine_number_theory::rational::{ri, rq};
use engine_number_theory::real_embedding::RealEmbeddings;

pub const TOTAL_ZEROREL_EQUATIONS: usize = 108;
pub const ZEROREL_MARGIN_UNVERIFIED_FIXTURE_PREMISE: bool = true;
pub const ZEROREL_MUB_NONEXISTENCE_ESTABLISHED: bool = false;

pub type BasisCyc = [ExactVec; D];

#[derive(Clone, Debug)]
pub struct MuTripleCyc {
    pub b0: BasisCyc,
    pub b1: BasisCyc,
    pub b2: BasisCyc,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelIndex {
    pub basis: usize,
    pub row: usize,
    pub col: usize,
}

pub fn standard_basis() -> BasisCyc {
    std::array::from_fn(|col| {
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        v[col] = Cyc24::zeta24(0);
        v
    })
}

pub use crate::native::exact::mub6_field::inv_sqrt6;

pub fn transpose_matrix(m: &Matrix6) -> Matrix6 {
    std::array::from_fn(|r| std::array::from_fn(|c| m[c][r].clone()))
}

pub fn matrix_to_basis(m: &Matrix6, scale: &Cyc24) -> BasisCyc {
    std::array::from_fn(|col| std::array::from_fn(|row| m[row][col].mul(scale)))
}

/// Historical non-MU triple fixture (`b1` and `b2` coincide on symmetric `F_6(0,0)`;
/// rejected by `validate_mu_triple`). Retained for negative-control compatibility only.
pub fn dita_representative_triple() -> MuTripleCyc {
    let b0 = standard_basis();
    let b1 = f6_family_columns(0, 0);
    let f6_cols = f6_family_columns(0, 0);
    let f6_mat: Matrix6 = std::array::from_fn(|r| std::array::from_fn(|c| f6_cols[c][r].clone()));
    let b2: BasisCyc =
        std::array::from_fn(|col| std::array::from_fn(|row| f6_mat[col][row].clone()));
    MuTripleCyc { b0, b1, b2 }
}

/// Historical non-MU triple fixture (`S_6 / sqrt(6)` and `S_6^T / sqrt(6)` are not mutually
/// unbiased; rejected by `validate_mu_triple`). Retained for negative-control compatibility only.
pub fn tao_representative_triple() -> MuTripleCyc {
    let b0 = standard_basis();
    let s6 = tao_s6_matrix();
    let s = inv_sqrt6();
    let b1 = matrix_to_basis(&s6, &s);
    let s6_t = transpose_matrix(&s6);
    let b2 = matrix_to_basis(&s6_t, &s);
    MuTripleCyc { b0, b1, b2 }
}

/// Historical non-MU triple fixture (`F_6(0,0)` and `F_6(0,8)` share columns 0..3;
/// rejected by `validate_mu_triple`). Retained for negative-control compatibility only.
pub fn szollosi_representative_triple() -> MuTripleCyc {
    let b0 = standard_basis();
    let b1 = f6_family_columns(0, 0);
    let b2 = f6_family_columns(0, 8);
    MuTripleCyc { b0, b1, b2 }
}

fn validate_single_basis_orthonormal(
    b_idx: usize,
    b: &[[Cyc24; D]; D],
    one: &Cyc24,
    zero: &Cyc24,
) -> Result<(), String> {
    for i in 0..D {
        for j in 0..D {
            let ip = inner(&b[i], &b[j]);
            let expected = if i == j { one } else { zero };
            if ip != *expected {
                return Err(format!(
                    "Basis {} not orthonormal at ({}, {}): found {:?}",
                    b_idx, i, j, ip
                ));
            }
        }
    }
    Ok(())
}

fn validate_pair_mutually_unbiased(
    b1_idx: usize,
    b2_idx: usize,
    b1: &[[Cyc24; D]; D],
    b2: &[[Cyc24; D]; D],
    sixth: &Cyc24,
) -> Result<(), String> {
    for i in 0..D {
        for j in 0..D {
            let ip = inner(&b1[i], &b2[j]);
            if squared_norm(&ip) != *sixth {
                return Err(format!(
                    "Bases ({}, {}) not mutually unbiased at ({}, {}): squared overlap is not 1/6",
                    b1_idx, b2_idx, i, j
                ));
            }
        }
    }
    Ok(())
}

pub fn validate_mu_triple(triple: &MuTripleCyc) -> Result<(), String> {
    let bases = [&triple.b0, &triple.b1, &triple.b2];
    let one = Cyc24::one();
    let zero = Cyc24::zero();
    let sixth = Cyc24::rat(rq(1, 6));

    for (b_idx, b) in bases.iter().enumerate() {
        validate_single_basis_orthonormal(b_idx, b, &one, &zero)?;
    }

    for b1_idx in 0..3 {
        for b2_idx in (b1_idx + 1)..3 {
            validate_pair_mutually_unbiased(b1_idx, b2_idx, bases[b1_idx], bases[b2_idx], &sixth)?;
        }
    }
    Ok(())
}

/// Unverified fixture constant (`37249/90000` from `mub6_constants::base_gap`);
/// holds only on terms of a candidate-box restriction vacuous on bases unbiased to `I_6`
/// (`ZEROREL_MARGIN_UNVERIFIED_FIXTURE_PREMISE == true`, establishes no MUB(6) exclusion).
pub fn margin_dita() -> BigRational {
    base_gap()
}

/// Unverified fixture constant (`37249/90000` from `mub6_constants::base_gap`);
/// holds only on terms of a candidate-box restriction vacuous on bases unbiased to `I_6`.
pub fn margin_szollosi() -> BigRational {
    base_gap()
}

/// Unverified fixture chart constant (`527/576`); establishes no global MUB(6) exclusion.
pub fn margin_tao_chart_distance() -> BigRational {
    rq(527, 576)
}

/// Unverified fixture chart constant (`527/576`); establishes no global MUB(6) exclusion.
pub fn margin_tao() -> BigRational {
    rq(527, 576)
}

pub fn squared_norm(z: &Cyc24) -> Cyc24 {
    engine_functional::MubFeasibilityWallFunctional::cyclotomic_squared_norm(std::slice::from_ref(z))
}

pub fn exact_norm_sq_rat(z: &Cyc24) -> Result<BigRational, String> {
    squared_norm(z)
        .as_rational()
        .ok_or_else(|| "squared norm is not rational".to_string())
}

/// Certified rational interval enclosure `[lo, hi]` of a real `Cyc24` element `z` (`z == z.conj()`)
/// under the canonical embedding `zeta_24 -> exp(2*pi*i / 24)` (`2*cos(pi/12)` largest root of `Psi_24`).
///
/// Guarantees on terms of `z == z.conj()` and `max_width > 0`:
/// - If `z.is_zero()` across all 8 `Cyc24` coordinates, returns `Ok(Interval::point(0))`.
/// - If `z.as_rational()` is `Some(q)`, returns `Ok(Interval::point(q))`.
/// - If `z` is irrational and nonzero, refines via `SqrtBox` fast path and `RealEmbeddings::new(24)`
///   Sturm bisection until `0` is strictly excluded from `[lo, hi]` and `hi - lo <= max_width`.
fn cached_sqrt_box() -> &'static SqrtBox {
    static SQRT_BOX: OnceLock<SqrtBox> = OnceLock::new();
    SQRT_BOX.get_or_init(SqrtBox::standard)
}

pub fn enclose_real_cyc24_nonzero_separated(
    z: &Cyc24,
    max_width: &BigRational,
) -> Result<Interval, String> {
    if max_width <= &BigRational::zero() {
        return Err(format!("max_width must be positive, got {max_width}"));
    }
    if z != &z.conj() {
        return Err("Cyc24 element is not real: z != z.conj()".to_string());
    }
    if z.is_zero() {
        return Ok(Interval::point(BigRational::zero()));
    }
    if let Some(q) = z.as_rational() {
        return Ok(Interval::point(q));
    }
    let zero = BigRational::zero();
    let (fast_re, _) = cyc24_real_imag_enclosure(z, cached_sqrt_box());
    if !fast_re.contains(&zero) && fast_re.diam() <= *max_width {
        return Ok(fast_re);
    }
    let num = CyclotomicNumber::from(z);
    let mut emb = RealEmbeddings::new(24).map_err(|e| format!("RealEmbeddings(24): {e}"))?;
    let mut tol = max_width.clone();
    let sixteen = ri(16);
    for _ in 0..64 {
        let iv = emb
            .enclose(&num, 1, &tol)
            .map_err(|e| format!("RealEmbeddings::enclose: {e}"))?;
        if !iv.contains(&zero) && iv.diam() <= *max_width {
            return Ok(iv);
        }
        tol = &tol / &sixteen;
    }
    Err(
        "Failed to separate nonzero real Cyc24 element from zero within 64 tolerance refinements"
            .to_string(),
    )
}

/// Fallible conservative signed rational bound for a real `Cyc24` element `z` (`z == z.conj()`):
/// - `0` iff `z.is_zero()` across all 8 `Cyc24` coordinates,
/// - exact `q` when `z` is rational,
/// - strictly positive lower bound `lo` (`0 < lo <= z`) when canonical real value `z > 0`,
/// - strictly negative upper bound `hi` (`z <= hi < 0`) when canonical real value `z < 0`.
pub fn try_conservative_signed_rational_bound(z: &Cyc24) -> Result<BigRational, String> {
    let default_width = rq(1, 1_000_000_000_000);
    let iv = enclose_real_cyc24_nonzero_separated(z, &default_width)?;
    if *iv.lo() > BigRational::zero() {
        Ok(iv.lo().clone())
    } else if *iv.hi() < BigRational::zero() {
        Ok(iv.hi().clone())
    } else {
        Ok(BigRational::zero())
    }
}

/// Zero-panic conservative signed rational bound for a real `Cyc24` element `z`.
pub fn conservative_signed_rational_bound(z: &Cyc24) -> BigRational {
    let default_width = rq(1, 1_000_000_000_000);
    let iv = match enclose_real_cyc24_nonzero_separated(z, &default_width) {
        Ok(iv) => iv,
        Err(_) => cyc24_real_imag_enclosure(z, cached_sqrt_box()).0,
    };
    if *iv.lo() > BigRational::zero() {
        iv.lo().clone()
    } else if *iv.hi() < BigRational::zero() {
        iv.hi().clone()
    } else {
        BigRational::zero()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PairwiseMuPrecheckError {
    WrongColumnCount {
        expected: usize,
        found: usize,
    },
    BasisNotOrthonormal {
        basis: usize,
        col_i: usize,
        col_j: usize,
    },
    PairNotMutuallyUnbiased {
        basis_a: usize,
        basis_b: usize,
        col_i: usize,
        col_j: usize,
        observed_overlap_sq: Cyc24,
    },
    MatrixNotComplexHadamard {
        which: &'static str,
    },
    UnnormalizedTransitionNotUnbiased {
        row: usize,
        col: usize,
        observed_mod_sq: Cyc24,
    },
}

impl fmt::Display for PairwiseMuPrecheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongColumnCount { expected, found } => {
                write!(f, "Expected {expected} columns for 3 bases in C^6, found {found}")
            }
            Self::BasisNotOrthonormal { basis, col_i, col_j } => {
                write!(f, "Basis {basis} fails orthonormality at columns ({col_i}, {col_j})")
            }
            Self::PairNotMutuallyUnbiased {
                basis_a,
                basis_b,
                col_i,
                col_j,
                ..
            } => {
                write!(
                    f,
                    "Basis pair ({basis_a}, {basis_b}) fails |<u,v>|^2 == 1/6 at ({col_i}, {col_j})"
                )
            }
            Self::MatrixNotComplexHadamard { which } => {
                write!(f, "Matrix {which} is not an exact 6x6 unscaled complex Hadamard matrix")
            }
            Self::UnnormalizedTransitionNotUnbiased { row, col, .. } => {
                write!(
                    f,
                    "Unnormalized transition H_1* H_2 fails |(H_1* H_2)_{{{row},{col}}}|^2 == 6"
                )
            }
        }
    }
}

impl std::error::Error for PairwiseMuPrecheckError {}

/// Exact precheck over `Q(zeta_24)` verifying that `columns` has length `3 * D` (18),
/// each 6-column block is an exact orthonormal basis of `C^6`, and all 3 basis pairs
/// `(0,1)`, `(0,2)`, `(1,2)` satisfy `|<b_{a,i}, b_{b,j}>|^2 == 1/6` across all 36 pairs.
pub fn verify_triple_pairwise_mu(columns: &[ExactVec]) -> Result<(), PairwiseMuPrecheckError> {
    if columns.len() != 3 * D {
        return Err(PairwiseMuPrecheckError::WrongColumnCount {
            expected: 3 * D,
            found: columns.len(),
        });
    }
    let one = Cyc24::one();
    let zero = Cyc24::zero();
    let sixth = Cyc24::rat(rq(1, 6));
    for b in 0..3 {
        for i in 0..D {
            for j in 0..D {
                let ip = inner(&columns[b * D + i], &columns[b * D + j]);
                let want = if i == j { &one } else { &zero };
                if &ip != want {
                    return Err(PairwiseMuPrecheckError::BasisNotOrthonormal {
                        basis: b,
                        col_i: i,
                        col_j: j,
                    });
                }
            }
        }
    }
    for a in 0..3 {
        for b in (a + 1)..3 {
            for i in 0..D {
                for j in 0..D {
                    let sq = squared_norm(&inner(&columns[a * D + i], &columns[b * D + j]));
                    if sq != sixth {
                        return Err(PairwiseMuPrecheckError::PairNotMutuallyUnbiased {
                            basis_a: a,
                            basis_b: b,
                            col_i: i,
                            col_j: j,
                            observed_overlap_sq: sq,
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

/// Exact precheck for unnormalized `6x6` complex Hadamard matrices `h1`, `h2` (`H H* = 6 I_6`,
/// unit-modulus entries) verifying `|(h1* h2)_{jk}|^2 == 6` for all `0 <= j, k < 6`.
pub fn verify_unnormalized_chm_pair_mu(
    h1: &Matrix6,
    h2: &Matrix6,
) -> Result<(), PairwiseMuPrecheckError> {
    if !is_unscaled_hadamard(h1) {
        return Err(PairwiseMuPrecheckError::MatrixNotComplexHadamard { which: "h1" });
    }
    if !is_unscaled_hadamard(h2) {
        return Err(PairwiseMuPrecheckError::MatrixNotComplexHadamard { which: "h2" });
    }
    let six = Cyc24::rat(ri(6));
    let trans = matrix_mul(&matrix_adjoint(h1), h2);
    for row in 0..D {
        for col in 0..D {
            let msq = squared_norm(&trans[row][col]);
            if msq != six {
                return Err(PairwiseMuPrecheckError::UnnormalizedTransitionNotUnbiased {
                    row,
                    col,
                    observed_mod_sq: msq,
                });
            }
        }
    }
    Ok(())
}

#[cfg(test)]
fn coefficient_square_mass(z: &Cyc24) -> BigRational {
    engine_functional::MubFeasibilityWallFunctional::cyclotomic_coefficient_energy(
        std::slice::from_ref(z),
    )
}

pub fn eval_zerorel_defect_cyc(triple: &MuTripleCyc, cand_u: &BasisCyc, rel: RelIndex) -> Cyc24 {
    let basis = match rel.basis {
        0 => &triple.b0,
        1 => &triple.b1,
        2 => &triple.b2,
        _ => panic!("basis index out of bounds: {}", rel.basis),
    };

    let v_i = &basis[rel.row];
    let u_j = &cand_u[rel.col];
    let ip = inner(v_i, u_j);
    let sixth = Cyc24::rat(rq(1, 6));
    squared_norm(&ip).sub(&sixth)
}

pub fn eval_all_zerorel_defects_cyc(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
) -> Vec<(RelIndex, Cyc24)> {
    let mut res = Vec::with_capacity(TOTAL_ZEROREL_EQUATIONS);
    for basis in 0..3 {
        for row in 0..D {
            for col in 0..D {
                let rel = RelIndex { basis, row, col };
                let r = eval_zerorel_defect_cyc(triple, cand_u, rel);
                res.push((rel, r));
            }
        }
    }
    res
}

pub fn try_eval_zerorel_residual_enclosure(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
    rel: RelIndex,
) -> Result<Interval, String> {
    if rel.basis >= 3 || rel.row >= D || rel.col >= D {
        return Err(format!(
            "RelIndex out of bounds: ({}, {}, {})",
            rel.basis, rel.row, rel.col
        ));
    }
    let defect = eval_zerorel_defect_cyc(triple, cand_u, rel);
    enclose_real_cyc24_nonzero_separated(&defect, &rq(1, 1_000_000_000_000))
}

pub fn eval_zerorel_residual_enclosure(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
    rel: RelIndex,
) -> Interval {
    let defect = eval_zerorel_defect_cyc(triple, cand_u, rel);
    match enclose_real_cyc24_nonzero_separated(&defect, &rq(1, 1_000_000_000_000)) {
        Ok(iv) => iv,
        Err(_) => cyc24_real_imag_enclosure(&defect, &SqrtBox::standard()).0,
    }
}

pub fn eval_all_zerorel_residual_enclosures(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
) -> Vec<(RelIndex, Interval)> {
    let mut res = Vec::with_capacity(TOTAL_ZEROREL_EQUATIONS);
    for basis in 0..3 {
        for row in 0..D {
            for col in 0..D {
                let rel = RelIndex { basis, row, col };
                res.push((rel, eval_zerorel_residual_enclosure(triple, cand_u, rel)));
            }
        }
    }
    res
}

pub fn eval_zerorel_residual(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
    rel: RelIndex,
) -> BigRational {
    let defect = eval_zerorel_defect_cyc(triple, cand_u, rel);
    conservative_signed_rational_bound(&defect)
}

pub fn eval_all_zerorel_residuals(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
) -> Vec<(RelIndex, BigRational)> {
    let mut res = Vec::with_capacity(TOTAL_ZEROREL_EQUATIONS);
    for basis in 0..3 {
        for row in 0..D {
            for col in 0..D {
                let rel = RelIndex { basis, row, col };
                let r = eval_zerorel_residual(triple, cand_u, rel);
                res.push((rel, r));
            }
        }
    }
    res
}

pub fn eval_artin_schreier_curvature(triple: &MuTripleCyc, cand_u: &BasisCyc) -> BigRational {
    let sixth = Cyc24::rat(rq(1, 6));
    let mut residuals = Vec::with_capacity(3 * D * D);
    for basis_idx in 0..3 {
        let basis = match basis_idx {
            0 => &triple.b0,
            1 => &triple.b1,
            2 => &triple.b2,
            _ => unreachable!(),
        };
        for v_i in basis.iter().take(D) {
            for u_j in cand_u.iter().take(D) {
                let defect = squared_norm(&inner(v_i, u_j)).sub(&sixth);
                residuals.push(defect);
            }
        }
    }
    engine_functional::MubFeasibilityWallFunctional::cyclotomic_coefficient_energy(&residuals)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CurvatureCertificateWitness {
    pub class_name: String,
    pub margin_num: i64,
    pub margin_den: i64,
    pub verified_bound: bool,
}

pub fn verify_curvature_bound(triple: &MuTripleCyc, cand_u: &BasisCyc, eps: &BigRational) -> bool {
    if *eps <= BigRational::zero() {
        return false;
    }
    let psi_sq = eval_artin_schreier_curvature(triple, cand_u);
    psi_sq >= *eps
}

pub fn apply_unitary_to_basis(v: &Matrix6, basis: &BasisCyc) -> BasisCyc {
    std::array::from_fn(|col| {
        let u = &basis[col];
        std::array::from_fn(|row| {
            let mut acc = Cyc24::zero();
            for k in 0..D {
                acc = acc.add(&v[row][k].mul(&u[k]));
            }
            acc
        })
    })
}

pub fn apply_unitary_to_triple(v: &Matrix6, triple: &MuTripleCyc) -> MuTripleCyc {
    MuTripleCyc {
        b0: apply_unitary_to_basis(v, &triple.b0),
        b1: apply_unitary_to_basis(v, &triple.b1),
        b2: apply_unitary_to_basis(v, &triple.b2),
    }
}

pub fn verify_unitary_gauge_invariance(
    triple: &MuTripleCyc,
    cand_u: &BasisCyc,
    v: &Matrix6,
) -> bool {
    let orig_psi = eval_artin_schreier_curvature(triple, cand_u);
    let trans_triple = apply_unitary_to_triple(v, triple);
    let trans_u = apply_unitary_to_basis(v, cand_u);
    let trans_psi = eval_artin_schreier_curvature(&trans_triple, &trans_u);
    orig_psi == trans_psi
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn squared_norm_of_a_root_of_unity_stays_rational() {
        assert_eq!(exact_norm_sq_rat(&Cyc24::zeta24(1)).unwrap(), rq(1, 1));
        assert_eq!(exact_norm_sq_rat(&Cyc24::one()).unwrap(), rq(1, 1));
    }

    #[test]
    fn squared_norm_refuses_to_drop_non_rational_coefficients() {
        let z = Cyc24::one().add(&Cyc24::zeta24(1));
        assert!(exact_norm_sq_rat(&z).is_err());
        let defect = squared_norm(&z).sub(&Cyc24::rat(rq(1, 6)));
        assert!(coefficient_square_mass(&defect) > BigRational::zero());
    }

    #[test]
    fn enclose_real_cyc24_and_zerorel_residual_detect_zero_a0_defects() {
        let sqrt2 = Cyc24::sqrt2();
        assert!(sqrt2.a[0].is_zero());
        assert!(!sqrt2.is_zero());
        let iv = enclose_real_cyc24_nonzero_separated(&sqrt2, &rq(1, 1_000_000)).unwrap();
        assert!(*iv.lo() > rq(1414213, 1_000_000));
        assert!(*iv.hi() < rq(1414214, 1_000_000));

        // Pell convergent 577 - 408*sqrt(2) > 0 (~ 8.66e-4).
        let pell = Cyc24::rat(ri(577)).sub(&Cyc24::rat(ri(408)).mul(&sqrt2));
        let pell_iv = enclose_real_cyc24_nonzero_separated(&pell, &rq(1, 1_000_000)).unwrap();
        assert!(*pell_iv.lo() > BigRational::zero());

        // Exact CHM H_adv = diag(1, 1, zeta_24^3, zeta_24^21, zeta_24^6, zeta_24^18) * F_6:
        // |<v_0, u_flat>|^2 = 1/6 + sqrt(2)/9, so defect = sqrt(2)/9 has defect.a[0] == 0.
        let diag_exps = [0_i32, 0, 3, 21, 6, 18];
        let f6 = crate::native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6();
        let h_adv: Matrix6 = std::array::from_fn(|r| {
            let phase = Cyc24::zeta24(diag_exps[r]);
            std::array::from_fn(|c| phase.mul(&f6[r][c]))
        });
        assert!(is_unscaled_hadamard(&h_adv));
        let cand_u = matrix_to_basis(&h_adv, &inv_sqrt6());
        let triple = szollosi_representative_triple();
        let rel = RelIndex {
            basis: 1,
            row: 0,
            col: 0,
        };
        let defect = eval_zerorel_defect_cyc(&triple, &cand_u, rel);
        assert!(defect.a[0].is_zero());
        assert!(!defect.is_zero());
        let residual = eval_zerorel_residual(&triple, &cand_u, rel);
        assert!(residual > rq(157_134, 1_000_000));
    }
}
