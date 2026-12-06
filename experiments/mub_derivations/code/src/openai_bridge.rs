//! Exact zero-float Rust verifier for the OpenAI Entry 266 (`N(6) = 3` / `OAI.MUB6`)
//! and Entry 179 (order-6 real circulant Hadamard exclusion) finite bridges, mirroring
//! core-only Lean module `fm/lean/MUB/OpenAIFiniteBridge.lean`.
//!
//! Covers all six finite verification obligations plus failing negative controls:
//! 1. All 20 `(perm, sign)` bridges between `CARROLL_PHASE_TABLE` and `OPENAI_TAO_EXPONENT`
//!    (exhaustive over all `6! × 2 = 1,440` signed permutations).
//! 2. Constructive `N(6) >= 3` via `T_0 = {I_6, F_2 tensor F_3, Y_2 tensor Q_1}` over
//!    `Z[zeta_12]` / `Q(zeta_24)`, exact `OWE-3527` curvature residuals at `e_0`
//!    (`5/6`, `-1/6 × 5`, `0 × 12`), Bianchi closure, wall `= 0`, and exhaustive proof
//!    that `0` of all `6^5 = 7,776` phase-normalized `(mu_6)^6` vectors are unbiased to
//!    `F_2 tensor F_3`.
//! 3. Tao's isolated Hadamard `S_6`: `|g_raw|^2 = 9` (`|g|^2 = 1/4`) across all 20
//!    balanced splits (`OWE-4727` countermodel), contrasted with `F_2 tensor F_3`
//!    vanishing identically across all 20 splits.
//! 4. `F_6(x, y)` 3-shared-column non-MUB obstruction (`OWE-4822`): exact `Cyc24`
//!    verification across 6 points / 21 pairs plus symbolic invariance of columns `0..3`
//!    and vanishing cross-block inner products.
//! 5. Entry 179 exhaustive real circulant Hadamard census for `n = 1..6` (`n=6: 0/64`),
//!    positive controls at `n = 1` (`2`) and `n = 4` (`8`), real two-circulant `0/64`,
//!    and complex order-6 two-circulant Hadamard contrast witnesses in `Z[zeta_6]` and `Z[i]`.
//! 6. Typed `Terms` envelope packaging OpenAI's pinned Lean `N(6) <= 5` and `binary64`
//!    `N(6) <= 3` bounds plus exact `BigRational` verification of the agreement-floor
//!    spectrum ordering `1/6 < E_- < E_+ < (24 - sqrt(6)) / 120`.
//!
//! Zero floating-point arithmetic anywhere in this module.
//! AuthorityEffect: None.

use crate::arithmetic::cyclotomic::{Cyc12, Cyc24, EisensteinRat};
use crate::arithmetic::enumeration::next_permutation;
use crate::arithmetic::rational::{ri, rq, Rational};
use crate::balanced_words::gamma1_permutations;
use crate::exceptional_corners::Zeta6Int;
use num_bigint::BigInt;
use num_traits::Zero;
use serde::Serialize;
use std::collections::BTreeMap;

/// AuthorityEffect constant carried by all report structs in this module.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Carroll's `phaseTable` for Tao's `S_6` (`Conjecture2GeneralMechanization.lean`).
pub const CARROLL_PHASE_TABLE: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 2, 2, 1],
    [0, 1, 2, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 2, 1, 2, 1, 0],
];

/// OpenAI's `taoExponent` for Tao's `S_6` (`MubOpenAIBridge.lean`).
pub const OPENAI_TAO_EXPONENT: [[u8; 6]; 6] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 2, 2, 1],
    [0, 1, 0, 1, 2, 2],
    [0, 2, 1, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 1, 2, 2, 1, 0],
];

/// Single `(perm, negate_sign)` bridge witness between `CARROLL_PHASE_TABLE` and `OPENAI_TAO_EXPONENT`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TaoBridgeSolution {
    pub perm: [usize; 6],
    pub negate_sign: bool,
}

/// Report for Part 1: exhaustive `6! × 2 = 1,440` search yielding all 20 Tao phase bridges.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TaoBridgeReport {
    pub authority_effect: &'static str,
    pub total_candidates_checked: usize,
    pub matching_bridges: usize,
    pub positive_sign_bridges: usize,
    pub negative_sign_bridges: usize,
    pub tao_perm_present: bool,
    pub all_fix_zero: bool,
    pub solutions: Vec<TaoBridgeSolution>,
}

/// Report for Part 2: constructive `N(6) >= 3`, `OWE-3527` residuals, and `(mu_6)^6` search.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConstructiveTripleReport {
    pub authority_effect: &'static str,
    pub f2_kron_f3_in_z6: bool,
    pub f2_kron_f3_is_hadamard: bool,
    pub t0_is_exact_mub_triple: bool,
    pub owe3527_residuals_at_e0: Vec<String>,
    pub owe3527_bianchi_closures: [String; 3],
    pub owe3527_wall_at_e0: String,
    pub mu6_vectors_checked: usize,
    pub mu6_vectors_unbiased_to_f2_kron_f3: usize,
}

/// Report for Part 3: Tao `|g_raw|^2 = 9` across all 20 balanced splits (`OWE-4727`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TaoFourierReport {
    pub authority_effect: &'static str,
    pub tao_is_hadamard: bool,
    pub tao_square_is_hadamard: bool,
    pub balanced_splits_checked: usize,
    pub all_splits_raw_norm_sq_nine: bool,
    pub raw_norm_sq: i64,
    pub normalized_norm_sq: String,
    pub f2_kron_f3_all_splits_vanish: bool,
    pub obstructs_unrestricted_fourier_vanishing: bool,
}

/// Report for Part 4: `F_6(x, y)` 3-shared-column obstruction (`OWE-4822`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct F6ObstructionReport {
    pub authority_effect: &'static str,
    pub grid_points_checked: usize,
    pub pairs_checked: usize,
    pub all_points_exact_hadamard: bool,
    pub all_points_mu_to_identity: bool,
    pub shared_columns_count: usize,
    pub grid_shared_cols_identical: bool,
    pub grid_cross_blocks_zero: bool,
    pub symbolic_shared_cols_identical: bool,
    pub symbolic_cross_blocks_zero: bool,
    pub any_pair_mutually_unbiased: bool,
}

/// Report for Part 5: Entry 179 order-6 real circulant Hadamard exclusion & contrasts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Entry179Report {
    pub authority_effect: &'static str,
    pub order1_count: usize,
    pub order2_count: usize,
    pub order3_count: usize,
    pub order4_count: usize,
    pub order5_count: usize,
    pub order6_vectors_checked: usize,
    pub order6_count: usize,
    pub order1_witness_valid: bool,
    pub order4_witness_valid: bool,
    pub real_two_circulant_order6_count: usize,
    pub complex_two_circulant_z6_valid: bool,
    pub complex_two_circulant_zi_valid: bool,
}

/// Report for Part 6: typed `Terms` envelope for OpenAI Entry 266 & agreement-floor spectrum.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OpenAITermsEnvelopeReport {
    pub authority_effect: &'static str,
    pub local_n6_lower_bound: usize,
    pub local_n6_upper_bound: Option<usize>,
    pub open_ai_lean_commit: &'static str,
    pub open_ai_lean_toolchain: &'static str,
    pub open_ai_lean_upper_bound: usize,
    pub open_ai_lean_excludes_four: bool,
    pub open_ai_binary64_compiler: &'static str,
    pub open_ai_binary64_seed_centers: usize,
    pub open_ai_binary64_upper_bound: usize,
    pub spectrum_ordering_exact: bool,
}

/// Master report aggregating all six OpenAI Entry 266 / Entry 179 finite bridge checks.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OpenAIFiniteBridgeReport {
    pub authority_effect: &'static str,
    pub tao_bridges: TaoBridgeReport,
    pub constructive_triple: ConstructiveTripleReport,
    pub tao_fourier: TaoFourierReport,
    pub f6_obstruction: F6ObstructionReport,
    pub entry_179: Entry179Report,
    pub terms_envelope: OpenAITermsEnvelopeReport,
    pub accepted: bool,
}

// ============================================================================
// Part 1: All 20 (perm, sign) Tao phase bridges
// ============================================================================

/// Validate that `perm` is a bijection on `0..6` and maps `CARROLL_PHASE_TABLE`
/// onto `OPENAI_TAO_EXPONENT` (or its mod-3 negation when `negate_sign == true`).
pub fn check_tao_bridge_candidate(perm: [usize; 6], negate_sign: bool) -> bool {
    let mut seen = [false; 6];
    for &p in &perm {
        if p >= 6 || seen[p] {
            return false;
        }
        seen[p] = true;
    }
    for i in 0..6 {
        for j in 0..6 {
            let rhs = if negate_sign {
                (3 - OPENAI_TAO_EXPONENT[i][j]) % 3
            } else {
                OPENAI_TAO_EXPONENT[i][j]
            };
            if CARROLL_PHASE_TABLE[perm[i]][perm[j]] != rhs {
                return false;
            }
        }
    }
    true
}

/// Exhaustively enumerate all `6! × 2 = 1,440` signed permutations and verify
/// the exact 20 Tao phase bridges (`10` positive, `10` negative, all fixing `0`).
pub fn verify_tao_phase_bridges() -> Result<TaoBridgeReport, String> {
    let mut perm = [0usize, 1, 2, 3, 4, 5];
    let mut total_candidates_checked = 0usize;
    let mut solutions = Vec::new();
    let mut positive_sign_bridges = 0usize;
    let mut negative_sign_bridges = 0usize;

    loop {
        for negate_sign in [false, true] {
            total_candidates_checked += 1;
            if check_tao_bridge_candidate(perm, negate_sign) {
                if negate_sign {
                    negative_sign_bridges += 1;
                } else {
                    positive_sign_bridges += 1;
                }
                solutions.push(TaoBridgeSolution { perm, negate_sign });
            }
        }
        if !next_permutation(&mut perm) {
            break;
        }
    }

    let tao_perm_present = solutions
        .iter()
        .any(|s| s.perm == [0, 1, 2, 5, 4, 3] && !s.negate_sign);
    let all_fix_zero = solutions.iter().all(|s| s.perm[0] == 0);

    if total_candidates_checked != 1440
        || solutions.len() != 20
        || positive_sign_bridges != 10
        || negative_sign_bridges != 10
        || !tao_perm_present
        || !all_fix_zero
    {
        return Err(format!(
            "Tao bridge census failed: checked={total_candidates_checked}, matches={}, pos={positive_sign_bridges}, neg={negative_sign_bridges}",
            solutions.len()
        ));
    }

    Ok(TaoBridgeReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        total_candidates_checked,
        matching_bridges: solutions.len(),
        positive_sign_bridges,
        negative_sign_bridges,
        tao_perm_present,
        all_fix_zero,
        solutions,
    })
}

// ============================================================================
// Part 2: Constructive N(6) >= 3 + OWE-3527 residuals + (mu_6)^6 search
// ============================================================================

fn cyc12_is_z6_integer(z: &Cyc12) -> bool {
    // In Q(zeta_12) with Phi_12(x) = x^4 - x^2 + 1, Z[zeta_6] = Z[zeta_12^2]
    // consists precisely of elements with integer a[0], a[2] and a[1] = a[3] = 0.
    z.a[0].is_integer() && z.a[1].is_zero() && z.a[2].is_integer() && z.a[3].is_zero()
}

fn cyc12_norm_sq(z: &Cyc12) -> Cyc12 {
    z.mul(&z.conj())
}

fn cyc24_inv_sqrt6() -> Cyc24 {
    Cyc24::sqrt2().mul(&Cyc24::sqrt3()).scale_rat(&rq(1, 6))
}

fn cyc24_norm_sq(z: &Cyc24) -> Cyc24 {
    z.mul(&z.conj())
}

/// Build the canonical `OWE-3527` unnormalized 3-MUB triple `{I_6, X_2 tensor F_3, Y_2 tensor Q_1}`
/// in exact `Cyc12` (`norms = [1, 6, 6]`).
pub fn build_t0_triple_cyc12() -> ([[[Cyc12; 6]; 6]; 3], [i64; 3]) {
    let one = Cyc12::one();
    let neg_one = one.neg();
    let i_unit = Cyc12::i();
    let neg_i = i_unit.neg();

    let basis0: [[Cyc12; 6]; 6] = std::array::from_fn(|c| {
        std::array::from_fn(|r| if c == r { one.clone() } else { Cyc12::zero() })
    });
    let basis1: [[Cyc12; 6]; 6] = std::array::from_fn(|c| {
        let qb = c / 3;
        let qt = (c % 3) as i32;
        std::array::from_fn(|r| {
            let rb = r / 3;
            let rt = (r % 3) as i32;
            let qsign = if qb == 1 && rb == 1 { &neg_one } else { &one };
            qsign.mul(&Cyc12::zeta12(4 * rt * qt))
        })
    });
    let basis2: [[Cyc12; 6]; 6] = std::array::from_fn(|c| {
        let qb = c / 3;
        let qt = (c % 3) as i32;
        std::array::from_fn(|r| {
            let rb = r / 3;
            let rt = (r % 3) as i32;
            let qfactor = if rb == 0 {
                &one
            } else if qb == 0 {
                &i_unit
            } else {
                &neg_i
            };
            qfactor.mul(&Cyc12::zeta12(4 * (rt * rt + rt * qt)))
        })
    });

    ([basis0, basis1, basis2], [1, 6, 6])
}

/// Verify an arbitrary 3-basis family in `Cyc12` (each basis indexed `[col][row]`) against
/// exact orthogonality and pairwise mutual unbiasedness with squared column norms `norms`.
pub fn check_cyc12_mub_triple(bases: &[[[Cyc12; 6]; 6]; 3], norms: [i64; 3]) -> bool {
    if norms.iter().any(|&n| n <= 0) {
        return false;
    }
    let six = Cyc12::one().scale_rat(&ri(6));
    for b in 0..3 {
        let norm_c = Cyc12::one().scale_rat(&ri(norms[b]));
        for c1 in 0..6 {
            for c2 in 0..6 {
                let mut dot = Cyc12::zero();
                for r in 0..6 {
                    dot = dot.add(&bases[b][c1][r].conj().mul(&bases[b][c2][r]));
                }
                let expected = if c1 == c2 { &norm_c } else { &Cyc12::zero() };
                if &dot != expected {
                    return false;
                }
            }
        }
    }
    for b1 in 0..3 {
        for b2 in (b1 + 1)..3 {
            let target_prod =
                Rational::from_integer(BigInt::from(norms[b1]) * BigInt::from(norms[b2]));
            let target = Cyc12::one().scale_rat(&target_prod);
            for c1 in 0..6 {
                for c2 in 0..6 {
                    let mut dot = Cyc12::zero();
                    for r in 0..6 {
                        dot = dot.add(&bases[b1][c1][r].conj().mul(&bases[b2][c2][r]));
                    }
                    if six.mul(&cyc12_norm_sq(&dot)) != target {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn count_mu6_vectors_unbiased_to_f2_kron_f3() -> (usize, usize) {
    // Columns of F_2 tensor F_3 in sixth-root exponents (0..5):
    // sign (-1)^{qb*rb} = t^{3*qb*rb}, omega^{rt*qt} = t^{2*rt*qt}.
    let cols: [[u8; 6]; 6] = std::array::from_fn(|c| {
        let qb = c / 3;
        let qt = c % 3;
        std::array::from_fn(|r| {
            let rb = r / 3;
            let rt = r % 3;
            ((3 * qb * rb + 2 * rt * qt) % 6) as u8
        })
    });
    let mut checked = 0usize;
    let mut unbiased = 0usize;
    // Fix v[0] = 1 (global phase gauge) and iterate over all 6^5 = 7,776 vectors in (mu_6)^6.
    for e1 in 0..6u8 {
        for e2 in 0..6u8 {
            for e3 in 0..6u8 {
                for e4 in 0..6u8 {
                    for e5 in 0..6u8 {
                        let v = [0u8, e1, e2, e3, e4, e5];
                        checked += 1;
                        let mut all_six = true;
                        for col in &cols {
                            let mut dot = Zeta6Int::ZERO;
                            for r in 0..6 {
                                let diff = (v[r] + 6 - col[r]) % 6;
                                dot = dot.add(Zeta6Int::sixth_root(diff));
                            }
                            if dot.norm_sq() != 6 {
                                all_six = false;
                                break;
                            }
                        }
                        if all_six {
                            unbiased += 1;
                        }
                    }
                }
            }
        }
    }
    (checked, unbiased)
}

/// Verify constructive `N(6) >= 3`, `F_2 tensor F_3 in Z[zeta_6]`, exact `OWE-3527`
/// residuals/Bianchi/wall at `e_0`, and the exhaustive `7,776`-vector `(mu_6)^6` check.
pub fn verify_constructive_mub6_triple() -> Result<ConstructiveTripleReport, String> {
    let (bases, norms) = build_t0_triple_cyc12();

    let f2_kron_f3_in_z6 = bases[1]
        .iter()
        .all(|col| col.iter().all(cyc12_is_z6_integer));
    let mut f2_kron_f3_is_hadamard = true;
    let one = Cyc12::one();
    let six = one.scale_rat(&ri(6));
    for c1 in 0..6 {
        for r in 0..6 {
            if cyc12_norm_sq(&bases[1][c1][r]) != one {
                f2_kron_f3_is_hadamard = false;
            }
        }
        for c2 in 0..6 {
            let mut dot = Cyc12::zero();
            for r in 0..6 {
                dot = dot.add(&bases[1][c1][r].conj().mul(&bases[1][c2][r]));
            }
            let expected = if c1 == c2 { &six } else { &Cyc12::zero() };
            if &dot != expected {
                f2_kron_f3_is_hadamard = false;
            }
        }
    }

    let t0_is_exact_mub_triple = check_cyc12_mub_triple(&bases, norms);
    if !f2_kron_f3_in_z6 || !f2_kron_f3_is_hadamard || !t0_is_exact_mub_triple {
        return Err(format!(
            "constructive T_0 triple failed: in_z6={f2_kron_f3_in_z6}, had={f2_kron_f3_is_hadamard}, mub={t0_is_exact_mub_triple}"
        ));
    }

    // Also compute exact normalized Cyc24 overlaps against e_0 = basis0[0] for OWE-3527.
    let inv_s6 = cyc24_inv_sqrt6();
    let mut residuals_rat = Vec::with_capacity(18);
    let mut residuals_str = Vec::with_capacity(18);
    let mut bianchi = [String::new(), String::new(), String::new()];
    let mut sum_sq = Rational::zero();
    let one_sixth = rq(1, 6);

    for b in 0..3 {
        let mut basis_sum = Rational::zero();
        for c in 0..6 {
            // <B_{b,c}, e_0> = conj(B_{b,c}[0]) normalized by 1/sqrt(norm_b).
            let entry_c24 = match b {
                0 => {
                    if c == 0 {
                        Cyc24::one()
                    } else {
                        Cyc24::zero()
                    }
                }
                1 => {
                    // Row 0 of F_2 tensor F_3 is all 1s, normalized by 1/sqrt(6).
                    inv_s6.clone()
                }
                _ => {
                    // Row 0 of Y_2 tensor Q_1 is all 1s, normalized by 1/sqrt(6).
                    inv_s6.clone()
                }
            };
            let ov_sq_c24 = cyc24_norm_sq(&entry_c24);
            let ov_sq = ov_sq_c24
                .as_rational()
                .ok_or_else(|| format!("non-rational overlap squared at b={b}, c={c}"))?;
            // Cross-check against Cyc12 unnormalized calculation.
            let c12_ov = cyc12_norm_sq(&bases[b][c][0])
                .as_rational()
                .ok_or_else(|| format!("non-rational Cyc12 overlap at b={b}, c={c}"))?;
            if ov_sq != &c12_ov / ri(norms[b]) {
                return Err(format!("Cyc24/Cyc12 overlap mismatch at b={b}, c={c}"));
            }
            let res = &ov_sq - &one_sixth;
            basis_sum = &basis_sum + &res;
            sum_sq = &sum_sq + &(&res * &res);
            residuals_str.push(res.to_string());
            residuals_rat.push(res);
        }
        if !basis_sum.is_zero() {
            return Err(format!(
                "OWE-3527 Bianchi closure failed on basis {b}: {basis_sum}"
            ));
        }
        bianchi[b] = basis_sum.to_string();
    }

    let wall = ri(1) - rq(6, 5) * &sum_sq;
    if !wall.is_zero() {
        return Err(format!("OWE-3527 wall at e_0 expected 0, got {wall}"));
    }

    let expected_residuals: Vec<String> = (0..18)
        .map(|idx| match idx {
            0 => "5/6".to_string(),
            1..=5 => "-1/6".to_string(),
            _ => "0".to_string(),
        })
        .collect();
    if residuals_str != expected_residuals {
        return Err(format!(
            "OWE-3527 residual vector mismatch: got {residuals_str:?}"
        ));
    }

    let (mu6_vectors_checked, mu6_vectors_unbiased_to_f2_kron_f3) =
        count_mu6_vectors_unbiased_to_f2_kron_f3();
    if mu6_vectors_checked != 7776 || mu6_vectors_unbiased_to_f2_kron_f3 != 0 {
        return Err(format!(
            "(mu_6)^6 search mismatch: checked={mu6_vectors_checked}, unbiased={mu6_vectors_unbiased_to_f2_kron_f3}"
        ));
    }

    Ok(ConstructiveTripleReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        f2_kron_f3_in_z6,
        f2_kron_f3_is_hadamard,
        t0_is_exact_mub_triple,
        owe3527_residuals_at_e0: residuals_str,
        owe3527_bianchi_closures: bianchi,
        owe3527_wall_at_e0: wall.to_string(),
        mu6_vectors_checked,
        mu6_vectors_unbiased_to_f2_kron_f3,
    })
}

// ============================================================================
// Part 3: Tao |g_raw|^2 = 9 (OWE-4727 countermodel)
// ============================================================================

fn eisenstein_omega_pow(exp: i64) -> EisensteinRat {
    match exp.rem_euclid(3) {
        0 => EisensteinRat::one(),
        1 => EisensteinRat::zeta3(),
        _ => EisensteinRat::zeta3_sq(),
    }
}

/// Check exact complex Hadamard orthogonality for a `6x6` cube-root table `omega^{table[r][c]}`.
pub fn is_cube_root_hadamard(table: &[[u8; 6]; 6]) -> bool {
    let six = EisensteinRat::from_ints(6, 0);
    let zero = EisensteinRat::zero();
    for r1 in 0..6 {
        for r2 in 0..6 {
            let mut dot = EisensteinRat::zero();
            for c in 0..6 {
                let diff = (table[r1][c] as i64) - (table[r2][c] as i64);
                dot = dot.add(&eisenstein_omega_pow(diff));
            }
            let expected = if r1 == r2 { &six } else { &zero };
            if &dot != expected {
                return false;
            }
        }
    }
    true
}

/// Compute `g_raw(charge)` for a cube-root matrix `table` on a balanced `±1` charge vector.
pub fn cube_root_fourier_sum(
    table: &[[u8; 6]; 6],
    charge: &[i64; 6],
) -> Result<EisensteinRat, String> {
    let pos_count = charge.iter().filter(|&&v| v == 1).count();
    let neg_count = charge.iter().filter(|&&v| v == -1).count();
    if pos_count != 3 || neg_count != 3 {
        return Err(format!(
            "charge vector must be balanced (three +1 and three -1), got {charge:?}"
        ));
    }
    let mut sum = EisensteinRat::zero();
    for c in 0..6 {
        let mut exp = 0i64;
        for r in 0..6 {
            exp += charge[r] * (table[r][c] as i64);
        }
        sum = sum.add(&eisenstein_omega_pow(exp));
    }
    Ok(sum)
}

/// Verify Tao's `S_6` and its entrywise square are Hadamard, `|g_raw|^2 = 9` (`|g|^2 = 1/4`)
/// on all 20 balanced splits, and contrast with `F_2 tensor F_3` vanishing on all 20 splits.
pub fn verify_tao_fourier_countermodel() -> Result<TaoFourierReport, String> {
    let tao_is_hadamard = is_cube_root_hadamard(&OPENAI_TAO_EXPONENT);
    let tao_sq_table: [[u8; 6]; 6] =
        std::array::from_fn(|r| std::array::from_fn(|c| (2 * OPENAI_TAO_EXPONENT[r][c]) % 3));
    let tao_square_is_hadamard = is_cube_root_hadamard(&tao_sq_table);
    if !tao_is_hadamard || !tao_square_is_hadamard {
        return Err(format!(
            "Tao Hadamard check failed: tao={tao_is_hadamard}, tao_sq={tao_square_is_hadamard}"
        ));
    }

    let splits = gamma1_permutations();
    let nine = ri(9);
    let mut all_splits_raw_norm_sq_nine = true;
    for split in &splits {
        let g = cube_root_fourier_sum(&OPENAI_TAO_EXPONENT, split)?;
        if g.norm_sq() != nine {
            all_splits_raw_norm_sq_nine = false;
            break;
        }
    }
    if !all_splits_raw_norm_sq_nine {
        return Err("Tao |g_raw|^2 != 9 on at least one balanced split".to_string());
    }

    // Contrast: F_2 tensor F_3 vanishes on ALL 20 balanced splits!
    let mut f2_kron_f3_all_splits_vanish = true;
    for split in &splits {
        let mut sum = EisensteinRat::zero();
        for c in 0..6 {
            let cb = (c / 3) as i64;
            let ct = (c % 3) as i64;
            let mut sign_exp = 0i64;
            let mut w_exp = 0i64;
            for r in 0..6 {
                let rb = (r / 3) as i64;
                let rt = (r % 3) as i64;
                sign_exp += split[r] * rb * cb;
                w_exp += split[r] * rt * ct;
            }
            let term = eisenstein_omega_pow(w_exp);
            let signed = if sign_exp.rem_euclid(2) == 1 {
                term.neg()
            } else {
                term
            };
            sum = sum.add(&signed);
        }
        if sum != EisensteinRat::zero() {
            f2_kron_f3_all_splits_vanish = false;
            break;
        }
    }
    if !f2_kron_f3_all_splits_vanish {
        return Err("F_2 tensor F_3 contrast failed to vanish on all 20 splits".to_string());
    }

    let normalized_norm_sq = rq(9, 36).to_string();

    Ok(TaoFourierReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        tao_is_hadamard,
        tao_square_is_hadamard,
        balanced_splits_checked: splits.len(),
        all_splits_raw_norm_sq_nine,
        raw_norm_sq: 9,
        normalized_norm_sq,
        f2_kron_f3_all_splits_vanish,
        obstructs_unrestricted_fourier_vanishing: true,
    })
}

// ============================================================================
// Part 4: F_6(x, y) 3-shared-column obstruction (OWE-4822)
// ============================================================================

/// Build the unnormalized `F_6(x, y)` chart basis (`[col][row]`) in `Cyc24`.
pub fn build_f6_chart_cyc24(x_pow24: i32, y_pow24: i32) -> [[Cyc24; 6]; 6] {
    let x = Cyc24::zeta24(x_pow24);
    let y = Cyc24::zeta24(y_pow24);
    let dphase = [Cyc24::one(), x, y];
    std::array::from_fn(|col| {
        if col < 3 {
            std::array::from_fn(|row| Cyc24::zeta24(8 * ((row % 3) as i32) * (col as i32)))
        } else {
            let m = (col - 3) as i32;
            std::array::from_fn(|row| {
                let rt = row % 3;
                let base = dphase[rt].mul(&Cyc24::zeta24(8 * (rt as i32) * m));
                if row < 3 {
                    base
                } else {
                    base.neg()
                }
            })
        }
    })
}

/// Check exact pairwise mutual unbiasedness of two unnormalized `6x6` Hadamard bases (`[col][row]`).
pub fn are_unnormalized_cyc24_bases_mu(a: &[[Cyc24; 6]; 6], b: &[[Cyc24; 6]; 6]) -> bool {
    let six = Cyc24::from_int(6);
    for c1 in 0..6 {
        for c2 in 0..6 {
            let mut dot = Cyc24::zero();
            for r in 0..6 {
                dot = dot.add(&a[c1][r].conj().mul(&b[c2][r]));
            }
            if cyc24_norm_sq(&dot) != six {
                return false;
            }
        }
    }
    true
}

/// Check exact Hadamard orthogonality of an unnormalized `6x6` basis (`[col][row]`) in `Cyc24`.
pub fn is_unnormalized_cyc24_hadamard_basis(a: &[[Cyc24; 6]; 6]) -> bool {
    let one = Cyc24::one();
    let six = Cyc24::from_int(6);
    for col in a {
        for entry in col {
            if cyc24_norm_sq(entry) != one {
                return false;
            }
        }
    }
    for c1 in 0..6 {
        for c2 in 0..6 {
            let mut dot = Cyc24::zero();
            for r in 0..6 {
                dot = dot.add(&a[c1][r].conj().mul(&a[c2][r]));
            }
            let expected = if c1 == c2 { &six } else { &Cyc24::zero() };
            if &dot != expected {
                return false;
            }
        }
    }
    true
}

/// Exact symbolic Laurent polynomial in four unit-modulus indeterminates `(x_1, y_1, x_2, y_2)`
/// over `Z[omega]` (`omega^2 + omega + 1 = 0`), with zero coefficients pruned.
pub type Laurent4ZOmega = BTreeMap<(i8, i8, i8, i8), (i64, i64)>;

fn zomega_omega_pow(exp: usize) -> (i64, i64) {
    match exp % 3 {
        0 => (1, 0),
        1 => (0, 1),
        _ => (-1, -1),
    }
}

fn laurent4_add_term(poly: &mut Laurent4ZOmega, exp: (i8, i8, i8, i8), coeff: (i64, i64)) {
    if coeff == (0, 0) {
        return;
    }
    let entry = poly.entry(exp).or_insert((0, 0));
    entry.0 += coeff.0;
    entry.1 += coeff.1;
    if *entry == (0, 0) {
        poly.remove(&exp);
    }
}

type Laurent4Product = BTreeMap<(i16, i16, i16, i16), (BigInt, BigInt)>;

fn laurent4_terms(poly: &Laurent4ZOmega) -> impl Iterator<Item = (&(i8, i8, i8, i8), &(i64, i64))> {
    poly.iter()
        .filter(|(_, coefficient)| **coefficient != (0, 0))
}

fn laurent4_inner_product(
    col_a: &[Laurent4ZOmega; 6],
    col_b: &[Laurent4ZOmega; 6],
) -> Laurent4Product {
    let mut product = Laurent4Product::new();
    for (left, right) in col_a.iter().zip(col_b) {
        for (&(ax, ay, az, aw), &(a0, a1)) in laurent4_terms(left) {
            // Conjugate both the Laurent powers and the Z[omega] coefficient.
            let a1 = BigInt::from(a1);
            let a0 = BigInt::from(a0) - &a1;
            let a1 = -a1;
            for (&(bx, by, bz, bw), &(b0, b1)) in laurent4_terms(right) {
                let powers = (
                    i16::from(bx) - i16::from(ax),
                    i16::from(by) - i16::from(ay),
                    i16::from(bz) - i16::from(az),
                    i16::from(bw) - i16::from(aw),
                );
                let (constant, omega) = product.entry(powers).or_default();
                *constant += &a0 * b0 - &a1 * b1;
                *omega += &a0 * b1 + &a1 * b0 - &a1 * b1;
            }
        }
    }
    product.retain(|_, (constant, omega)| !constant.is_zero() || !omega.is_zero());
    product
}

/// Build the exact symbolic unnormalized `F_6(x_k, y_k)` basis (`[col][row]`) in
/// `Z[omega][x_1^{±1}, y_1^{±1}, x_2^{±1}, y_2^{±1}]` (`second_chart = false` uses `(x_1, y_1)`,
/// `second_chart = true` uses `(x_2, y_2)`).
pub fn build_f6_chart_symbolic_laurent(second_chart: bool) -> [[Laurent4ZOmega; 6]; 6] {
    std::array::from_fn(|col| {
        if col < 3 {
            std::array::from_fn(|row| {
                let mut p = Laurent4ZOmega::new();
                laurent4_add_term(&mut p, (0, 0, 0, 0), zomega_omega_pow((row % 3) * col));
                p
            })
        } else {
            let m = col - 3;
            std::array::from_fn(|row| {
                let rt = row % 3;
                let exp = match (second_chart, rt) {
                    (_, 0) => (0, 0, 0, 0),
                    (false, 1) => (1, 0, 0, 0),
                    (false, _) => (0, 1, 0, 0),
                    (true, 1) => (0, 0, 1, 0),
                    (true, _) => (0, 0, 0, 1),
                };
                let (c0, c1) = zomega_omega_pow(rt * m);
                let coeff = if row < 3 { (c0, c1) } else { (-c0, -c1) };
                let mut p = Laurent4ZOmega::new();
                laurent4_add_term(&mut p, exp, coeff);
                p
            })
        }
    })
}

/// Verify symbolically in `Z[omega][x_1^{±1}, y_1^{±1}, x_2^{±1}, y_2^{±1}]` whether
/// columns `0..3` of `a` and `b` are identically equal (with inner product `6`) and
/// whether all 18 cross-block inner products `(0..3 × 3..6)` and `(3..6 × 0..3)` vanish identically.
pub fn check_f6_symbolic_laurent_obstruction(
    a: &[[Laurent4ZOmega; 6]; 6],
    b: &[[Laurent4ZOmega; 6]; 6],
) -> (bool, bool) {
    let const_six = Laurent4Product::from([((0, 0, 0, 0), (BigInt::from(6), BigInt::from(0)))]);

    let mut shared_cols_identical = true;
    for c in 0..3 {
        for r in 0..6 {
            if !laurent4_terms(&a[c][r]).eq(laurent4_terms(&b[c][r])) {
                shared_cols_identical = false;
            }
        }
        if laurent4_inner_product(&a[c], &b[c]) != const_six {
            shared_cols_identical = false;
        }
    }

    let mut cross_blocks_zero = true;
    for c in 0..3 {
        for m in 3..6 {
            if !laurent4_inner_product(&a[c], &b[m]).is_empty()
                || !laurent4_inner_product(&a[m], &b[c]).is_empty()
            {
                cross_blocks_zero = false;
            }
        }
    }

    (shared_cols_identical, cross_blocks_zero)
}

/// Verify the `OWE-4822` `F_6(x, y)` 3-shared-column obstruction over 6 exact `Cyc24`
/// grid points (21 pairs) plus genuine symbolic Laurent-polynomial verification over
/// indeterminate `(x_1, y_1, x_2, y_2)` in `Z[omega][x_1^{±1}, y_1^{±1}, x_2^{±1}, y_2^{±1}]`.
pub fn verify_f6_shared_column_obstruction() -> Result<F6ObstructionReport, String> {
    let grid = [(0, 0), (0, 8), (8, 0), (3, 7), (11, 23), (5, 13)];
    let bases: Vec<[[Cyc24; 6]; 6]> = grid
        .iter()
        .map(|&(xp, yp)| build_f6_chart_cyc24(xp, yp))
        .collect();

    let all_points_exact_hadamard = bases.iter().all(is_unnormalized_cyc24_hadamard_basis);
    // Every unimodular 6x6 Hadamard basis is automatically MU to I_6 (each entry has |entry|^2 = 1 = 6/6).
    let all_points_mu_to_identity = bases.iter().all(|b| {
        b.iter()
            .all(|col| col.iter().all(|entry| cyc24_norm_sq(entry) == Cyc24::one()))
    });
    if !all_points_exact_hadamard || !all_points_mu_to_identity {
        return Err("F_6(x, y) grid point failed exact Hadamard / MU-to-I_6 check".to_string());
    }

    // Check all 21 pairs (i <= j): columns 0..3 are identical, cross-blocks vanish, none are MU.
    let mut pairs_checked = 0usize;
    let mut any_pair_mutually_unbiased = false;
    let mut grid_shared_cols_identical = true;
    let mut grid_cross_blocks_zero = true;

    for i in 0..bases.len() {
        for j in i..bases.len() {
            pairs_checked += 1;
            for c in 0..3 {
                if bases[i][c] != bases[j][c] {
                    grid_shared_cols_identical = false;
                }
            }
            for c in 0..3 {
                for m in 3..6 {
                    let mut dot_cm = Cyc24::zero();
                    let mut dot_mc = Cyc24::zero();
                    for r in 0..6 {
                        dot_cm = dot_cm.add(&bases[i][c][r].conj().mul(&bases[j][m][r]));
                        dot_mc = dot_mc.add(&bases[i][m][r].conj().mul(&bases[j][c][r]));
                    }
                    if !dot_cm.is_zero() || !dot_mc.is_zero() {
                        grid_cross_blocks_zero = false;
                    }
                }
            }
            if are_unnormalized_cyc24_bases_mu(&bases[i], &bases[j]) {
                any_pair_mutually_unbiased = true;
            }
        }
    }

    // Genuine exact symbolic Laurent-polynomial verification over indeterminate (x_1, y_1, x_2, y_2)
    // in Z[omega][x_1^{±1}, y_1^{±1}, x_2^{±1}, y_2^{±1}].
    let sym_f6_1 = build_f6_chart_symbolic_laurent(false);
    let sym_f6_2 = build_f6_chart_symbolic_laurent(true);
    let (symbolic_shared_cols_identical, symbolic_cross_blocks_zero) =
        check_f6_symbolic_laurent_obstruction(&sym_f6_1, &sym_f6_2);

    if !grid_shared_cols_identical
        || !grid_cross_blocks_zero
        || !symbolic_shared_cols_identical
        || !symbolic_cross_blocks_zero
        || any_pair_mutually_unbiased
    {
        return Err(format!(
            "F_6 obstruction invariant failed: grid_shared={grid_shared_cols_identical}, grid_cross={grid_cross_blocks_zero}, sym_shared={symbolic_shared_cols_identical}, sym_cross={symbolic_cross_blocks_zero}, any_mu={any_pair_mutually_unbiased}"
        ));
    }

    Ok(F6ObstructionReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        grid_points_checked: grid.len(),
        pairs_checked,
        all_points_exact_hadamard,
        all_points_mu_to_identity,
        shared_columns_count: 3,
        grid_shared_cols_identical,
        grid_cross_blocks_zero,
        symbolic_shared_cols_identical,
        symbolic_cross_blocks_zero,
        any_pair_mutually_unbiased,
    })
}

// ============================================================================
// Part 5: Entry 179 order-6 real circulant Hadamard exclusion & contrasts
// ============================================================================

/// Check whether `v` (`±1` sign vector of length `n >= 1`) generates a real circulant Hadamard matrix.
pub fn is_real_circulant_hadamard(v: &[i64]) -> bool {
    let n = v.len();
    if n == 0 || !v.iter().all(|&x| x == 1 || x == -1) {
        return false;
    }
    let n_i64 = n as i64;
    for r1 in 0..n {
        for r2 in 0..n {
            let mut dot = 0i64;
            for c in 0..n {
                let a = v[(c + n - r1) % n];
                let b = v[(c + n - r2) % n];
                dot += a * b;
            }
            let expected = if r1 == r2 { n_i64 } else { 0 };
            if dot != expected {
                return false;
            }
        }
    }
    true
}

fn count_real_circulant_hadamards(n: usize) -> (usize, usize) {
    let total = 1usize << n;
    let mut count = 0usize;
    let mut v = vec![0i64; n];
    for mask in 0..total {
        for k in 0..n {
            v[k] = if (mask >> k) & 1 == 1 { 1 } else { -1 };
        }
        if is_real_circulant_hadamard(&v) {
            count += 1;
        }
    }
    (total, count)
}

fn is_cyc12_hadamard_6(m: &[[Cyc12; 6]; 6]) -> bool {
    let one = Cyc12::one();
    let six = one.scale_rat(&ri(6));
    for row in m {
        for entry in row {
            if cyc12_norm_sq(entry) != one {
                return false;
            }
        }
    }
    for c1 in 0..6 {
        for c2 in 0..6 {
            let mut dot = Cyc12::zero();
            for r in 0..6 {
                dot = dot.add(&m[r][c1].conj().mul(&m[r][c2]));
            }
            let expected = if c1 == c2 { &six } else { &Cyc12::zero() };
            if &dot != expected {
                return false;
            }
        }
    }
    true
}

fn signed_adjoint_two_circulant_cyc12(a_row: &[Cyc12; 3], b_row: &[Cyc12; 3]) -> [[Cyc12; 6]; 6] {
    std::array::from_fn(|r| {
        std::array::from_fn(|c| match (r < 3, c < 3) {
            (true, true) => a_row[(c + 3 - r) % 3].clone(),
            (true, false) => b_row[((c - 3) + 3 - r) % 3].clone(),
            (false, true) => b_row[((r - 3) + 3 - c) % 3].conj(),
            (false, false) => a_row[((r - 3) + 3 - (c - 3)) % 3].conj().neg(),
        })
    })
}

/// Exhaustively verify Entry 179 for orders `1..=6` (`0/64` at order 6), real two-circulant
/// order 6 (`0/64`), and complex two-circulant order-6 Hadamard contrast witnesses.
pub fn verify_entry179_circulant_hadamard() -> Result<Entry179Report, String> {
    let (_, order1_count) = count_real_circulant_hadamards(1);
    let (_, order2_count) = count_real_circulant_hadamards(2);
    let (_, order3_count) = count_real_circulant_hadamards(3);
    let (_, order4_count) = count_real_circulant_hadamards(4);
    let (_, order5_count) = count_real_circulant_hadamards(5);
    let (order6_vectors_checked, order6_count) = count_real_circulant_hadamards(6);

    let order1_witness_valid = is_real_circulant_hadamard(&[1]);
    let order4_witness_valid = is_real_circulant_hadamard(&[-1, 1, 1, 1]);

    // Exhaustive real signed-adjoint two-circulant check over all 2^6 = 64 sign pairs (a, b).
    let mut real_two_circulant_order6_count = 0usize;
    let one = Cyc12::one();
    let neg_one = one.neg();
    for mask in 0..64usize {
        let bit = |k: usize| {
            if (mask >> k) & 1 == 1 {
                one.clone()
            } else {
                neg_one.clone()
            }
        };
        let a_row = [bit(0), bit(1), bit(2)];
        let b_row = [bit(3), bit(4), bit(5)];
        let mat = signed_adjoint_two_circulant_cyc12(&a_row, &b_row);
        if is_cyc12_hadamard_6(&mat) {
            real_two_circulant_order6_count += 1;
        }
    }

    // Complex order-6 two-circulant contrast witnesses:
    // Witness A in Z[zeta_6]: A = B = circ(1, 1, omega).
    let w = Cyc12::zeta3();
    let witness_z6 = signed_adjoint_two_circulant_cyc12(
        &[one.clone(), one.clone(), w.clone()],
        &[one.clone(), one.clone(), w],
    );
    let complex_two_circulant_z6_valid = is_cyc12_hadamard_6(&witness_z6);

    // Witness B in Z[i]: A = circ(1, 1, i), B = circ(1, 1, -1).
    let i_unit = Cyc12::i();
    let witness_zi = signed_adjoint_two_circulant_cyc12(
        &[one.clone(), one.clone(), i_unit],
        &[one.clone(), one, neg_one],
    );
    let complex_two_circulant_zi_valid = is_cyc12_hadamard_6(&witness_zi);

    if order1_count != 2
        || order2_count != 0
        || order3_count != 0
        || order4_count != 8
        || order5_count != 0
        || order6_vectors_checked != 64
        || order6_count != 0
        || !order1_witness_valid
        || !order4_witness_valid
        || real_two_circulant_order6_count != 0
        || !complex_two_circulant_z6_valid
        || !complex_two_circulant_zi_valid
    {
        return Err(format!(
            "Entry 179 verification mismatch: counts=({order1_count},{order2_count},{order3_count},{order4_count},{order5_count},{order6_count}), real2c={real_two_circulant_order6_count}, z6={complex_two_circulant_z6_valid}, zi={complex_two_circulant_zi_valid}"
        ));
    }

    Ok(Entry179Report {
        authority_effect: AUTHORITY_EFFECT_NONE,
        order1_count,
        order2_count,
        order3_count,
        order4_count,
        order5_count,
        order6_vectors_checked,
        order6_count,
        order1_witness_valid,
        order4_witness_valid,
        real_two_circulant_order6_count,
        complex_two_circulant_z6_valid,
        complex_two_circulant_zi_valid,
    })
}

// ============================================================================
// Part 6: Typed Terms envelope & exact agreement-floor spectrum ordering
// ============================================================================

/// Verify the exact `BigRational` agreement-floor spectrum separation
/// `1/6 < E_-^{lo} < E_-^{hi} < E_+^{lo} < E_+^{hi} < (24 - sqrt(6)) / 120`
/// and emit the honest typed `Terms` envelope for OpenAI Entry 266.
pub fn verify_openai_terms_envelope() -> Result<OpenAITermsEnvelopeReport, String> {
    let ten17 = BigInt::from(10u64).pow(17);
    let one_sixth = rq(1, 6);
    let e_minus_lo = Rational::new(BigInt::from(17_079_113_398_914_560i64), ten17.clone());
    let e_minus_hi = Rational::new(BigInt::from(17_079_113_398_914_562i64), ten17.clone());
    let e_plus_lo = Rational::new(BigInt::from(17_755_863_007_573_567i64), ten17.clone());
    let e_plus_hi = Rational::new(BigInt::from(17_755_863_007_573_569i64), ten17);

    // E_+^{hi} < (24 - sqrt(6)) / 120  <==>  0 < 24 - 120 * E_+^{hi}  AND  (24 - 120 * E_+^{hi})^2 > 6.
    let gap = ri(24) - ri(120) * &e_plus_hi;
    let gap_sq = &gap * &gap;

    let spectrum_ordering_exact = one_sixth < e_minus_lo
        && e_minus_lo < e_minus_hi
        && e_minus_hi < e_plus_lo
        && e_plus_lo < e_plus_hi
        && gap > Rational::zero()
        && gap_sq > ri(6);

    if !spectrum_ordering_exact {
        return Err("exact agreement-floor spectrum ordering failed".to_string());
    }

    Ok(OpenAITermsEnvelopeReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        local_n6_lower_bound: 3,
        local_n6_upper_bound: None,
        open_ai_lean_commit: "1581d4cbdd69a0faf34b2089614fe2a814316a6a",
        open_ai_lean_toolchain: "leanprover/lean4:v4.34.1",
        open_ai_lean_upper_bound: 5,
        open_ai_lean_excludes_four: false,
        open_ai_binary64_compiler: "Ubuntu GCC 13.3.0 -O3 -march=native -ffp-contract=off",
        open_ai_binary64_seed_centers: 249_878,
        open_ai_binary64_upper_bound: 3,
        spectrum_ordering_exact,
    })
}

/// Run all six exact OpenAI Entry 266 / Entry 179 finite bridge checks fail-closed.
pub fn verify_openai_finite_bridge() -> Result<OpenAIFiniteBridgeReport, String> {
    let tao_bridges = verify_tao_phase_bridges()?;
    let constructive_triple = verify_constructive_mub6_triple()?;
    let tao_fourier = verify_tao_fourier_countermodel()?;
    let f6_obstruction = verify_f6_shared_column_obstruction()?;
    let entry_179 = verify_entry179_circulant_hadamard()?;
    let terms_envelope = verify_openai_terms_envelope()?;

    Ok(OpenAIFiniteBridgeReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        tao_bridges,
        constructive_triple,
        tao_fourier,
        f6_obstruction,
        entry_179,
        terms_envelope,
        accepted: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_openai_finite_bridge_all_six_parts() {
        let report = verify_openai_finite_bridge()
            .expect("full OpenAI Entry 266 / Entry 179 bridge must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.tao_bridges.total_candidates_checked, 1440);
        assert_eq!(report.tao_bridges.matching_bridges, 20);
        assert_eq!(report.tao_bridges.positive_sign_bridges, 10);
        assert_eq!(report.tao_bridges.negative_sign_bridges, 10);
        assert!(report.tao_bridges.tao_perm_present);
        assert!(report.tao_bridges.all_fix_zero);

        assert!(report.constructive_triple.f2_kron_f3_in_z6);
        assert!(report.constructive_triple.f2_kron_f3_is_hadamard);
        assert!(report.constructive_triple.t0_is_exact_mub_triple);
        assert_eq!(report.constructive_triple.owe3527_wall_at_e0, "0");
        assert_eq!(
            report.constructive_triple.owe3527_bianchi_closures,
            ["0", "0", "0"]
        );
        assert_eq!(report.constructive_triple.mu6_vectors_checked, 7776);
        assert_eq!(
            report
                .constructive_triple
                .mu6_vectors_unbiased_to_f2_kron_f3,
            0
        );

        assert!(report.tao_fourier.tao_is_hadamard);
        assert!(report.tao_fourier.tao_square_is_hadamard);
        assert_eq!(report.tao_fourier.balanced_splits_checked, 20);
        assert!(report.tao_fourier.all_splits_raw_norm_sq_nine);
        assert_eq!(report.tao_fourier.raw_norm_sq, 9);
        assert_eq!(report.tao_fourier.normalized_norm_sq, "1/4");
        assert!(report.tao_fourier.f2_kron_f3_all_splits_vanish);

        assert_eq!(report.f6_obstruction.grid_points_checked, 6);
        assert_eq!(report.f6_obstruction.pairs_checked, 21);
        assert!(report.f6_obstruction.all_points_exact_hadamard);
        assert!(report.f6_obstruction.all_points_mu_to_identity);
        assert_eq!(report.f6_obstruction.shared_columns_count, 3);
        assert!(report.f6_obstruction.grid_shared_cols_identical);
        assert!(report.f6_obstruction.grid_cross_blocks_zero);
        assert!(report.f6_obstruction.symbolic_shared_cols_identical);
        assert!(report.f6_obstruction.symbolic_cross_blocks_zero);
        assert!(!report.f6_obstruction.any_pair_mutually_unbiased);

        assert_eq!(report.entry_179.order1_count, 2);
        assert_eq!(report.entry_179.order2_count, 0);
        assert_eq!(report.entry_179.order3_count, 0);
        assert_eq!(report.entry_179.order4_count, 8);
        assert_eq!(report.entry_179.order5_count, 0);
        assert_eq!(report.entry_179.order6_vectors_checked, 64);
        assert_eq!(report.entry_179.order6_count, 0);
        assert_eq!(report.entry_179.real_two_circulant_order6_count, 0);
        assert!(report.entry_179.complex_two_circulant_z6_valid);
        assert!(report.entry_179.complex_two_circulant_zi_valid);

        assert_eq!(report.terms_envelope.local_n6_lower_bound, 3);
        assert_eq!(report.terms_envelope.local_n6_upper_bound, None);
        assert_eq!(report.terms_envelope.open_ai_lean_upper_bound, 5);
        assert!(!report.terms_envelope.open_ai_lean_excludes_four);
        assert_eq!(report.terms_envelope.open_ai_binary64_seed_centers, 249_878);
        assert!(report.terms_envelope.spectrum_ordering_exact);
    }

    #[test]
    fn tao_bridge_rejects_identity_wrong_sign_and_non_bijection() {
        assert!(!check_tao_bridge_candidate([0, 1, 2, 3, 4, 5], false));
        assert!(!check_tao_bridge_candidate([0, 1, 2, 3, 4, 5], true));
        assert!(check_tao_bridge_candidate([0, 1, 2, 5, 4, 3], false));
        assert!(!check_tao_bridge_candidate([0, 1, 2, 5, 4, 3], true));
        assert!(!check_tao_bridge_candidate([0, 0, 1, 2, 3, 4], false));
        assert!(!check_tao_bridge_candidate([0, 1, 2, 5, 4, 6], false));
    }

    #[test]
    fn constructive_triple_rejects_repeated_basis_and_perturbed_entry() {
        let (mut bases, norms) = build_t0_triple_cyc12();
        assert!(check_cyc12_mub_triple(&bases, norms));

        // Repeat basis1 in slot 2 -> fails cross-basis unbiasedness.
        let mut repeated = bases.clone();
        repeated[2] = repeated[1].clone();
        assert!(!check_cyc12_mub_triple(&repeated, norms));

        // Perturb one entry of basis1 -> fails column orthogonality.
        bases[1][0][0] = bases[1][0][0].add(&Cyc12::one());
        assert!(!check_cyc12_mub_triple(&bases, norms));
    }

    #[test]
    fn tao_fourier_rejects_mutated_table_and_unbalanced_charge() {
        let mut mutated = OPENAI_TAO_EXPONENT;
        mutated[1][2] = (mutated[1][2] + 1) % 3;
        assert!(!is_cube_root_hadamard(&mutated));

        let err = cube_root_fourier_sum(&OPENAI_TAO_EXPONENT, &[1, 1, 1, 1, -1, -1])
            .expect_err("unbalanced charge must be rejected");
        assert!(err.contains("balanced"), "unexpected err: {err}");
    }

    #[test]
    fn f6_pair_check_rejects_intra_family_pair_while_accepting_identity_pair() {
        let b_origin = build_f6_chart_cyc24(0, 0);
        let b_shifted = build_f6_chart_cyc24(8, 16);
        assert!(is_unnormalized_cyc24_hadamard_basis(&b_origin));
        assert!(is_unnormalized_cyc24_hadamard_basis(&b_shifted));
        assert!(!are_unnormalized_cyc24_bases_mu(&b_origin, &b_shifted));

        // Positive control: every column of b_shifted is strictly unbiased to I_6.
        for col in &b_shifted {
            for entry in col {
                assert_eq!(cyc24_norm_sq(entry), Cyc24::one());
            }
        }
    }

    #[test]
    fn entry179_rejects_corrupted_order4_sign_vector_and_order6_all_ones() {
        assert!(!is_real_circulant_hadamard(&[1, 1, 1, 1]));
        assert!(!is_real_circulant_hadamard(&[1, 1, 1, 1, 1, 1]));
        assert!(!is_real_circulant_hadamard(&[1, 0, -1, 1]));

        // Perturb one entry of complex Z[zeta_6] two-circulant witness -> breaks Hadamard.
        let one = Cyc12::one();
        let w = Cyc12::zeta3();
        let mut corrupted = signed_adjoint_two_circulant_cyc12(
            &[one.clone(), one.clone(), w.clone()],
            &[one.clone(), one, w],
        );
        corrupted[0][0] = corrupted[0][0].neg();
        assert!(!is_cyc12_hadamard_6(&corrupted));
    }

    #[test]
    fn terms_envelope_keeps_authority_none_and_does_not_overclaim_n6_eq_3_from_lean_terms() {
        let env = verify_openai_terms_envelope().expect("terms envelope valid");
        assert_eq!(env.authority_effect, "None");
        assert_eq!(env.local_n6_lower_bound, 3);
        assert_eq!(env.local_n6_upper_bound, None);
        assert_eq!(env.open_ai_lean_upper_bound, 5);
        assert!(!env.open_ai_lean_excludes_four);
        assert!(env.spectrum_ordering_exact);
    }

    #[test]
    fn f6_symbolic_laurent_accepts_the_full_integer_representation() {
        let mut left = build_f6_chart_symbolic_laurent(false);
        let mut right = build_f6_chart_symbolic_laurent(true);
        left[0][0] = Laurent4ZOmega::from([((i8::MIN, 0, 0, 0), (i64::MIN, 0))]);
        right[3][0] = Laurent4ZOmega::from([((i8::MAX, 0, 0, 0), (i64::MAX, 0))]);
        let product = laurent4_inner_product(&left[0], &right[3]);
        assert_eq!(
            product[&(255, 0, 0, 0)],
            (
                BigInt::from(i64::MIN) * BigInt::from(i64::MAX),
                BigInt::from(0)
            )
        );
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&left, &right),
            (false, false)
        );
        right[0][0].insert((0, 1, 2, 3), (0, 0));
        assert_eq!(laurent4_terms(&right[0][0]).count(), 1);
    }

    #[test]
    fn f6_symbolic_laurent_rejects_i8_and_i64_wrap_and_handles_symmetric_unpruned_zeros() {
        let mono = |exp: (i8, i8, i8, i8), coeff: (i64, i64)| Laurent4ZOmega::from([(exp, coeff)]);
        let empty_basis = || -> [[Laurent4ZOmega; 6]; 6] {
            std::array::from_fn(|_| std::array::from_fn(|_| Laurent4ZOmega::new()))
        };

        // 1. Full 6x6 i8-wrap witness: shared_col = [x_1^{-100}, x_1^{56}, 1, 1, 1, 1],
        //    cross_col = [x_1^{100}, -1, 0, 0, 0, 0]. Exact cross inner products are
        //    x_1^{200} - x_1^{-56} and x_1^{-200} - x_1^{56} (both nonzero, unlike mod-256 i8 wrap).
        let shared_col: [Laurent4ZOmega; 6] = [
            mono((-100, 0, 0, 0), (1, 0)),
            mono((56, 0, 0, 0), (1, 0)),
            mono((0, 0, 0, 0), (1, 0)),
            mono((0, 0, 0, 0), (1, 0)),
            mono((0, 0, 0, 0), (1, 0)),
            mono((0, 0, 0, 0), (1, 0)),
        ];
        let cross_col: [Laurent4ZOmega; 6] = [
            mono((100, 0, 0, 0), (1, 0)),
            mono((0, 0, 0, 0), (-1, 0)),
            Laurent4ZOmega::new(),
            Laurent4ZOmega::new(),
            Laurent4ZOmega::new(),
            Laurent4ZOmega::new(),
        ];
        let wrap_basis: [[Laurent4ZOmega; 6]; 6] = [
            shared_col.clone(),
            shared_col.clone(),
            shared_col,
            cross_col.clone(),
            cross_col.clone(),
            cross_col,
        ];
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&wrap_basis, &wrap_basis),
            (true, false)
        );
        assert_eq!(
            laurent4_inner_product(&wrap_basis[0], &wrap_basis[3]),
            Laurent4Product::from([
                ((200, 0, 0, 0), (BigInt::from(1), BigInt::from(0))),
                ((-56, 0, 0, 0), (BigInt::from(-1), BigInt::from(0))),
            ])
        );
        assert_eq!(
            laurent4_inner_product(&wrap_basis[3], &wrap_basis[0]),
            Laurent4Product::from([
                ((-200, 0, 0, 0), (BigInt::from(1), BigInt::from(0))),
                ((56, 0, 0, 0), (BigInt::from(-1), BigInt::from(0))),
            ])
        );

        // 2. (1i64 << 32) multiplication-wrap witness: exact cross-block inner product is 2^64 != 0.
        let mut mul_a = empty_basis();
        let mut mul_b = empty_basis();
        mul_a[0][0] = mono((0, 0, 0, 0), (1i64 << 32, 0));
        mul_b[3][0] = mono((0, 0, 0, 0), (1i64 << 32, 0));
        assert_eq!(
            laurent4_inner_product(&mul_a[0], &mul_b[3]),
            Laurent4Product::from([((0, 0, 0, 0), (BigInt::from(1u128 << 64), BigInt::from(0)))])
        );
        assert!(!check_f6_symbolic_laurent_obstruction(&mul_a, &mul_b).1);

        // 3. (0, i64::MIN) conjugate witness in Z[omega]: conj(-2^63 * omega) = 2^63 + 2^63 * omega.
        let mut conj_a: [Laurent4ZOmega; 6] = std::array::from_fn(|_| Laurent4ZOmega::new());
        let mut conj_one: [Laurent4ZOmega; 6] = std::array::from_fn(|_| Laurent4ZOmega::new());
        conj_a[0] = mono((i8::MIN, 0, 0, 0), (0, i64::MIN));
        conj_one[0] = mono((0, 0, 0, 0), (1, 0));
        let two_63 = BigInt::from(1u128 << 63);
        assert_eq!(
            laurent4_inner_product(&conj_a, &conj_one),
            Laurent4Product::from([((128, 0, 0, 0), (two_63.clone(), two_63))])
        );
        assert_eq!(
            laurent4_inner_product(&conj_a, &conj_a),
            Laurent4Product::from([((0, 0, 0, 0), (BigInt::from(1u128 << 126), BigInt::from(0)))])
        );

        // 4. Symmetric unpruned (0, 0) entry on one side of a matching symbolic F_6 chart pair.
        let sym_a = build_f6_chart_symbolic_laurent(false);
        let mut sym_b = build_f6_chart_symbolic_laurent(true);
        sym_b[0][0].insert((1, 0, 0, 0), (0, 0));
        sym_b[3][0].insert((0, 1, 0, 0), (0, 0));
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&sym_a, &sym_b),
            (true, true)
        );
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&sym_b, &sym_a),
            (true, true)
        );
    }

    #[test]
    fn f6_symbolic_laurent_negative_control_detects_lower_right_sign_perturbation() {
        let sym1 = build_f6_chart_symbolic_laurent(false);
        let mut sym2 = build_f6_chart_symbolic_laurent(true);

        // Baseline: exact symbolic verification passes on unperturbed F_6(x_1, y_1) vs F_6(x_2, y_2).
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&sym1, &sym2),
            (true, true)
        );

        // Perturb one sign in the lower-right block (col = 3, row = 4, carrying indeterminate x_2).
        for coeff in sym2[3][4].values_mut() {
            coeff.0 = -coeff.0;
            coeff.1 = -coeff.1;
        }
        let (shared_ok, cross_ok) = check_f6_symbolic_laurent_obstruction(&sym1, &sym2);
        assert!(shared_ok, "shared columns 0..3 were not touched");
        assert!(
            !cross_ok,
            "sign perturbation in lower-right block must break cross-block vanishing"
        );

        // Confirm the exact nonzero symbolic Laurent residual is 2 * x_2 on <col_0(x_1,y_1), col_3(x_2,y_2)>.
        let residual = laurent4_inner_product(&sym1[0], &sym2[3]);
        let expected = Laurent4Product::from([((0, 0, 1, 0), (BigInt::from(2), BigInt::from(0)))]);
        assert_eq!(residual, expected);

        // Also verify perturbing a shared column entry breaks symbolic_shared_cols_identical.
        let mut sym2_shared = build_f6_chart_symbolic_laurent(true);
        for coeff in sym2_shared[0][0].values_mut() {
            coeff.0 = -coeff.0;
            coeff.1 = -coeff.1;
        }
        assert_eq!(
            check_f6_symbolic_laurent_obstruction(&sym1, &sym2_shared).0,
            false
        );
    }

    #[test]
    fn check_cyc12_mub_triple_handles_i64_norm_product_overflow_cleanly() {
        let (bases, _) = build_t0_triple_cyc12();
        // Direct Challenger witness: norms = [i64::MAX, 2, 1] returns false without panic or wrap.
        assert!(!check_cyc12_mub_triple(&bases, [i64::MAX, 2, 1]));

        // Positive scaling witness that ACTUALLY enters the cross-basis norm-product loop
        // with norms[0] * norms[1] = 4e18 * 6 = 24e18 > i64::MAX (impossible with unchecked i64*i64).
        let mut scaled = bases;
        let s = ri(2_000_000_000i64);
        for col in &mut scaled[0] {
            for entry in col {
                *entry = entry.scale_rat(&s);
            }
        }
        assert!(check_cyc12_mub_triple(
            &scaled,
            [4_000_000_000_000_000_000, 6, 6]
        ));
    }

    #[test]
    fn combinatorics_mub_operator_configuration_prime_vs_composite_contrast() {
        use crate::arithmetic::mub_configurations::{MubConfigError, MubOperatorConfiguration};

        for p in [2usize, 3, 5, 7, 11, 13] {
            let cfg = MubOperatorConfiguration::canonical_prime(p)
                .unwrap_or_else(|e| panic!("canonical_prime({p}) failed: {e}"));
            assert_eq!(cfg.dim(), p);
            assert_eq!(cfg.num_bases(), p + 1);
            assert!(cfg.is_complete());
            let total_ops: usize = cfg.bundles().iter().map(Vec::len).sum();
            assert_eq!(total_ops, p * p - 1);
        }

        for d in [4usize, 6, 9, 10] {
            assert_eq!(
                MubOperatorConfiguration::canonical_prime(d),
                Err(MubConfigError::InvalidDimension)
            );
        }
    }
}
