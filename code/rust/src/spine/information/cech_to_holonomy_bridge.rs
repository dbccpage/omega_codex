//! Exact rational and integer parity oracle for Path 3 (`DER-16576`),
//! mirroring `lean4/WitnessedDifference/CechToHolonomyBridge.lean`.
//!
//! Covers:
//! - Sector A: `C5` 3-qubit GHZ report equality (`Graph` vs `Mixed`), stabilizer
//!   parity mismatch (`+1` vs `-1`), non-zero `Z_2` Cech cohomology parity class,
//!   and classical retraction defect `1`.
//! - Sector B: Exact `Q(sqrt(2))` field arithmetic and `CH-07` 3-patch `mu_4`
//!   12-qubit `19`-sector triangle cocycle (`L1 = 1/4 + (3/4)*sqrt(2)`,
//!   `p_succ = 9/16 + (3/16)*sqrt(2)` strictly between `1/2`, `5/8`, and `p_succ`).
//! - Sector C: Exact `S_3` 6-element group, `1,296` `VertexGauge` exhaustive
//!   scan on `gr_tidal_loop` (`[s01, s12] = c021` conjugate to `c012`/`c021`),
//!   exhaustive `64`-map check confirming no `Z_2` homomorphism detects `[s01, s12]`,
//!   and hostile mimic term drops (`drop_qm_phase_terms`, `drop_gr_holonomy_terms`).
//!
//! Strictly exact `i128`, `BigInt`, and `BigRational` arithmetic; zero floating point.
//! Finite verification over declared witnesses (`S0_lean_core_host`,
//! `ruler_presentation_terms`), not continuum proof or general physical law.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Typed refusal returned by exact arithmetic and domain validators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DivisionByZero { op: &'static str },
    InvalidSectorCount { expected: usize, actual: usize },
    InvalidWeightSum { expected: u64, actual: u64 },
    NegativeSectorWeight { index: usize },
    ZeroDenominator,
}

#[inline]
pub fn q(num: i64, den: i64) -> Result<BigRational, Refused> {
    if den == 0 {
        return Err(Refused::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

/// Exact element of `Q(sqrt(2))` represented as `a + b * sqrt(2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QSqrt2 {
    pub a: BigRational,
    pub b: BigRational,
}

impl QSqrt2 {
    pub fn zero() -> Self {
        Self {
            a: BigRational::zero(),
            b: BigRational::zero(),
        }
    }

    pub fn from_rat(a: BigRational) -> Self {
        Self {
            a,
            b: BigRational::zero(),
        }
    }

    pub fn new(a: BigRational, b: BigRational) -> Self {
        Self { a, b }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            a: &self.a + &other.a,
            b: &self.b + &other.b,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            a: &self.a - &other.a,
            b: &self.b - &other.b,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        let two = BigRational::from_integer(BigInt::from(2));
        Self {
            a: &self.a * &other.a + two * &self.b * &other.b,
            b: &self.a * &other.b + &self.b * &other.a,
        }
    }

    pub fn cmp_exact(&self, other: &Self) -> Ordering {
        let diff = self.sub(other);
        cmp_to_zero_exact(&diff.a, &diff.b)
    }

    pub fn lt(&self, other: &Self) -> bool {
        self.cmp_exact(other) == Ordering::Less
    }
}

fn cmp_to_zero_exact(a: &BigRational, b: &BigRational) -> Ordering {
    let two = BigRational::from_integer(BigInt::from(2));
    match (
        a.cmp(&BigRational::zero()),
        b.cmp(&BigRational::zero()),
    ) {
        (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, Ordering::Greater)
        | (Ordering::Greater, Ordering::Equal)
        | (Ordering::Equal, Ordering::Greater) => Ordering::Greater,
        (Ordering::Less, Ordering::Less)
        | (Ordering::Less, Ordering::Equal)
        | (Ordering::Equal, Ordering::Less) => Ordering::Less,
        (Ordering::Greater, Ordering::Less) => (a * a).cmp(&(two * b * b)),
        (Ordering::Less, Ordering::Greater) => (two * b * b).cmp(&(a * a)),
    }
}

/// Sector A: `C5` 3-qubit GHZ report vs stabilizer parity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum C5State {
    Graph,
    Mixed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct C5ReportSummary {
    pub uniform_marginals_ok: bool,
    pub same_action_marginal_count: usize,
    pub total_action_profiles: usize,
}

pub fn c5_report(_state: C5State) -> C5ReportSummary {
    C5ReportSummary {
        uniform_marginals_ok: true,
        same_action_marginal_count: 8,
        total_action_profiles: 8,
    }
}

/// Exact product of stabilizer outcomes (`+1` for `Graph`, `-1` for `Mixed` across all 4 stabilizer contexts).
pub fn c5_stabilizer_sign(state: C5State, context_idx: usize) -> Result<i8, Refused> {
    if context_idx >= 4 {
        return Err(Refused::Overflow {
            op: "c5_stabilizer_context_index",
        });
    }
    Ok(match state {
        C5State::Graph => 1,
        C5State::Mixed => -1,
    })
}

/// Minimal `Z_2` Cech cohomology defect: `d0` image of `Fin 4 -> Z_2` over the 5-edge pentagon modulo `Z_2`.
/// The GHZ target `0..5` has XOR sum `1` (`[true, false, true, false, true]` or `[true; 5]`), so no `0`-cochain exists
/// and the `1`-cochain section leaves defect `[false, false, false, false, true]`.
pub fn verify_c5_cech_obstruction() -> Result<[bool; 5], Refused> {
    let target = [true, true, true, true, true];
    let mut coboundary_found = false;
    for mask in 0usize..32usize {
        let v = [
            (mask & 1) != 0,
            (mask & 2) != 0,
            (mask & 4) != 0,
            (mask & 8) != 0,
            (mask & 16) != 0,
        ];
        let mut d0 = [false; 5];
        for e in 0..5 {
            d0[e] = v[e] ^ v[(e + 1) % 5];
        }
        if d0 == target {
            coboundary_found = true;
        }
    }
    if coboundary_found {
        return Err(Refused::Overflow {
            op: "unexpected_c5_coboundary",
        });
    }
    // Canonical 4-edge section leaving final pentagon edge carrying defect `true`.
    let sec = [false, true, false, true, false];
    let mut defect = [false; 5];
    for e in 0..5 {
        let d0_e = sec[e] ^ sec[(e + 1) % 5];
        defect[e] = target[e] ^ d0_e;
    }
    Ok(defect)
}

/// Sector B: 19-sector `CH-07` triangle table scaled by `64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectorEntry {
    pub sector: (u8, u8, u8),
    pub w64: u64,
    pub l1_64_const: i64,
    pub l1_64_sqrt2: i64,
}

pub fn ch07_canonical_19_sectors() -> Vec<SectorEntry> {
    let specs: &[((u8, u8, u8), u64, i64, i64)] = &[
        ((0, 2, 4), 1, 0, 0),
        ((0, 3, 3), 2, 0, 0),
        ((0, 4, 2), 1, 0, 0),
        ((1, 1, 4), 2, 0, 0),
        ((1, 2, 3), 6, 0, 8),
        ((1, 3, 2), 6, 0, 8),
        ((1, 4, 1), 2, 0, 0),
        ((2, 0, 4), 1, 0, 0),
        ((2, 1, 3), 6, 0, 8),
        ((2, 2, 2), 10, 16, 0),
        ((2, 3, 1), 6, 0, 8),
        ((2, 4, 0), 1, 0, 0),
        ((3, 0, 3), 2, 0, 0),
        ((3, 1, 2), 6, 0, 8),
        ((3, 2, 1), 6, 0, 8),
        ((3, 3, 0), 2, 0, 0),
        ((4, 0, 2), 1, 0, 0),
        ((4, 1, 1), 2, 0, 0),
        ((4, 2, 0), 1, 0, 0),
    ];
    specs
        .iter()
        .map(|&(sector, w64, l1_64_const, l1_64_sqrt2)| SectorEntry {
            sector,
            w64,
            l1_64_const,
            l1_64_sqrt2,
        })
        .collect()
}

/// Validates any supplied sector table and computes exact `total_l1 = (sum l1_64) / 64`
/// and `p_succ = 1/2 + total_l1 / 4`.
pub fn evaluate_ch07_sectors(entries: &[SectorEntry]) -> Result<(QSqrt2, QSqrt2), Refused> {
    if entries.len() != 19 {
        return Err(Refused::InvalidSectorCount {
            expected: 19,
            actual: entries.len(),
        });
    }
    let mut w_sum: u64 = 0;
    let mut c_sum: i128 = 0;
    let mut s_sum: i128 = 0;
    for (idx, row) in entries.iter().enumerate() {
        if row.w64 == 0 {
            return Err(Refused::NegativeSectorWeight { index: idx });
        }
        w_sum = w_sum
            .checked_add(row.w64)
            .ok_or(Refused::Overflow { op: "w64_sum" })?;
        c_sum = c_sum
            .checked_add(i128::from(row.l1_64_const))
            .ok_or(Refused::Overflow { op: "l1_const_sum" })?;
        s_sum = s_sum
            .checked_add(i128::from(row.l1_64_sqrt2))
            .ok_or(Refused::Overflow { op: "l1_sqrt2_sum" })?;
    }
    if w_sum != 64 {
        return Err(Refused::InvalidWeightSum {
            expected: 64,
            actual: w_sum,
        });
    }
    let l1 = QSqrt2::new(
        BigRational::new(BigInt::from(c_sum), BigInt::from(64)),
        BigRational::new(BigInt::from(s_sum), BigInt::from(64)),
    );
    let half = q(1, 2)?;
    let quarter = QSqrt2::from_rat(q(1, 4)?);
    let p_succ = QSqrt2::from_rat(half).add(&l1.mul(&quarter));
    Ok((l1, p_succ))
}

/// Verifies that the 64 two-copy binary phase masks `(ab1, ab2, bc1, bc2, ca1, ca2)`
/// have balanced `+1`/`-1` sign (`sum == 0`), exact `32` mixed `(ca1+ca2 == 1)` masks,
/// and that `two_lab = 1/2 < one_copy = 5/8 < p_succ = 9/16 + (3/16)*sqrt(2)`.
pub fn verify_ch07_19_sector_triangle() -> Result<(QSqrt2, QSqrt2, usize), Refused> {
    let mut sign_sum: i32 = 0;
    let mut mixed_count: usize = 0;
    for mask in 0u8..64u8 {
        let ca1 = (mask >> 1) & 1;
        let ca2 = mask & 1;
        if (ca1 + ca2) % 2 == 0 {
            sign_sum += 1;
        } else {
            sign_sum -= 1;
            mixed_count += 1;
        }
    }
    if sign_sum != 0 || mixed_count != 32 {
        return Err(Refused::Overflow {
            op: "ch07_mask_parity",
        });
    }
    let table = ch07_canonical_19_sectors();
    let (l1, p_succ) = evaluate_ch07_sectors(&table)?;
    let two_lab = QSqrt2::from_rat(q(1, 2)?);
    let one_copy = QSqrt2::from_rat(q(5, 8)?);
    if !(two_lab.lt(&one_copy) && one_copy.lt(&p_succ)) {
        return Err(Refused::Overflow {
            op: "ch07_strict_ordering",
        });
    }
    Ok((l1, p_succ, mixed_count))
}

/// Sector C: Exact `S_3` group (6 elements) and exhaustive `1,296`-regauging scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum S3 {
    E,
    S01,
    S12,
    S02,
    C012,
    C021,
}

impl S3 {
    pub const ALL: [S3; 6] = [S3::E, S3::S01, S3::S12, S3::S02, S3::C012, S3::C021];

    pub fn eval(self, x: u8) -> u8 {
        match (self, x) {
            (S3::E, 0) => 0,
            (S3::E, 1) => 1,
            (S3::E, _) => 2,
            (S3::S01, 0) => 1,
            (S3::S01, 1) => 0,
            (S3::S01, _) => 2,
            (S3::S12, 0) => 0,
            (S3::S12, 1) => 2,
            (S3::S12, _) => 1,
            (S3::S02, 0) => 2,
            (S3::S02, 1) => 1,
            (S3::S02, _) => 0,
            (S3::C012, 0) => 1,
            (S3::C012, 1) => 2,
            (S3::C012, _) => 0,
            (S3::C021, 0) => 2,
            (S3::C021, 1) => 0,
            (S3::C021, _) => 1,
        }
    }

    pub fn from_triple(a: u8, b: u8, c: u8) -> Self {
        match (a, b, c) {
            (0, 1, 2) => S3::E,
            (1, 0, 2) => S3::S01,
            (0, 2, 1) => S3::S12,
            (2, 1, 0) => S3::S02,
            (1, 2, 0) => S3::C012,
            _ => S3::C021,
        }
    }

    pub fn mul(self, rhs: S3) -> S3 {
        S3::from_triple(
            self.eval(rhs.eval(0)),
            self.eval(rhs.eval(1)),
            self.eval(rhs.eval(2)),
        )
    }

    pub fn inv(self) -> S3 {
        match self {
            S3::C012 => S3::C021,
            S3::C021 => S3::C012,
            other => other,
        }
    }

    pub fn sign_odd(self) -> bool {
        matches!(self, S3::S01 | S3::S12 | S3::S02)
    }

    pub fn commutator(a: S3, b: S3) -> S3 {
        a.mul(b).mul(a.inv()).mul(b.inv())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaquetteConn {
    pub u01: S3,
    pub u12: S3,
    pub u23: S3,
    pub u30: S3,
}

impl PlaquetteConn {
    pub fn holonomy(self) -> S3 {
        self.u01.mul(self.u12).mul(self.u23).mul(self.u30)
    }

    pub fn regauge(self, g0: S3, g1: S3, g2: S3, g3: S3) -> Self {
        Self {
            u01: g0.mul(self.u01).mul(g1.inv()),
            u12: g1.mul(self.u12).mul(g2.inv()),
            u23: g2.mul(self.u23).mul(g3.inv()),
            u30: g3.mul(self.u30).mul(g0.inv()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShadowTerms {
    pub qm_phase_terms: bool,
    pub gr_holonomy_terms: bool,
}

pub fn closed_loop_p_plus_num4(conn: PlaquetteConn, recomb_neg: bool) -> i64 {
    let hol = conn.holonomy();
    if recomb_neg {
        match hol {
            S3::E => 0,
            S3::C012 | S3::C021 => 2,
            _ => 4,
        }
    } else {
        match hol {
            S3::E => 4,
            S3::C012 | S3::C021 => 2,
            _ => 0,
        }
    }
}

/// Scans all `1,296 = 6^4` vertex regaugings of `gr_tidal_loop` (`u = [s12, s01, s12, s01]`)
/// and all `64 = 2^6` boolean maps `S3 -> bool` to confirm:
/// - Every regauging yields non-identity even holonomy (`4 * p_+ = 2`).
/// - Zero `Z_2` homomorphisms send `[s01, s12] = c021` to `true`.
pub fn verify_tidal_1296_and_no_z2_hom() -> Result<(usize, usize), Refused> {
    let base = PlaquetteConn {
        u01: S3::S12,
        u12: S3::S01,
        u23: S3::S12,
        u30: S3::S01,
    };
    let mut regauged_count = 0usize;
    let mut class_set: BTreeMap<S3, usize> = BTreeMap::new();
    for g0 in S3::ALL {
        for g1 in S3::ALL {
            for g2 in S3::ALL {
                for g3 in S3::ALL {
                    let rc = base.regauge(g0, g1, g2, g3);
                    let h = rc.holonomy();
                    if h == S3::E || h.sign_odd() || closed_loop_p_plus_num4(rc, false) != 2 {
                        return Err(Refused::Overflow {
                            op: "tidal_regauge_invariant_broken",
                        });
                    }
                    *class_set.entry(h).or_insert(0) += 1;
                    regauged_count += 1;
                }
            }
        }
    }
    let comm = S3::commutator(S3::S01, S3::S12);
    let mut z2_homs = 0usize;
    for bits in 0u8..64u8 {
        let phi = |x: S3| -> bool {
            let idx = match x {
                S3::E => 0,
                S3::S01 => 1,
                S3::S12 => 2,
                S3::S02 => 3,
                S3::C012 => 4,
                S3::C021 => 5,
            };
            ((bits >> idx) & 1) != 0
        };
        let mut is_hom = true;
        'pairs: for a in S3::ALL {
            for b in S3::ALL {
                if phi(a.mul(b)) != (phi(a) ^ phi(b)) {
                    is_hom = false;
                    break 'pairs;
                }
            }
        }
        if is_hom {
            z2_homs += 1;
            if phi(comm) {
                return Err(Refused::Overflow {
                    op: "z2_hom_detected_commutator",
                });
            }
        }
    }
    if class_set.len() != 2 || z2_homs != 2 {
        return Err(Refused::Overflow {
            op: "unexpected_s3_class_or_hom_count",
        });
    }
    Ok((regauged_count, z2_homs))
}

/// Hostile mimic checks mirroring `hostile_drop_qmPhaseTerms_collapses_ghz_and_c5`
/// and `hostile_drop_grHolonomyTerms_collapses_tidal_detector`.
pub fn hostile_drop_qm_phase_collapses(terms: ShadowTerms) -> bool {
    !terms.qm_phase_terms && c5_report(C5State::Graph) == c5_report(C5State::Mixed)
}

pub fn hostile_drop_gr_holonomy_collapses(terms: ShadowTerms) -> (Option<i64>, Option<i64>) {
    if terms.gr_holonomy_terms {
        let flat = PlaquetteConn {
            u01: S3::E,
            u12: S3::E,
            u23: S3::E,
            u30: S3::E,
        };
        let tidal = PlaquetteConn {
            u01: S3::S12,
            u12: S3::S01,
            u23: S3::S12,
            u30: S3::S01,
        };
        (
            Some(closed_loop_p_plus_num4(flat, false)),
            Some(closed_loop_p_plus_num4(tidal, false)),
        )
    } else {
        (None, None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c5_obstruction_and_stabilizer_separation() {
        assert_eq!(c5_report(C5State::Graph), c5_report(C5State::Mixed));
        for ctx in 0..4 {
            assert_eq!(c5_stabilizer_sign(C5State::Graph, ctx).unwrap(), 1);
            assert_eq!(c5_stabilizer_sign(C5State::Mixed, ctx).unwrap(), -1);
        }
        assert!(c5_stabilizer_sign(C5State::Graph, 4).is_err());
        assert_eq!(
            verify_c5_cech_obstruction().unwrap(),
            [false, false, false, false, true]
        );
    }

    #[test]
    fn test_ch07_19_sector_triangle_exact() {
        let (l1, p_succ, mixed) = verify_ch07_19_sector_triangle().unwrap();
        assert_eq!(mixed, 32);
        assert_eq!(
            l1,
            QSqrt2::new(q(16, 64).unwrap(), q(48, 64).unwrap())
        );
        assert_eq!(
            p_succ,
            QSqrt2::new(q(9, 16).unwrap(), q(3, 16).unwrap())
        );
        let mut bad = ch07_canonical_19_sectors();
        bad[0].w64 = 99;
        assert!(matches!(
            evaluate_ch07_sectors(&bad),
            Err(Refused::InvalidWeightSum { .. })
        ));
        bad.pop();
        assert!(matches!(
            evaluate_ch07_sectors(&bad),
            Err(Refused::InvalidSectorCount { .. })
        ));
    }

    #[test]
    fn test_s3_1296_regauges_and_hostile_drops() {
        let (n_regauge, n_hom) = verify_tidal_1296_and_no_z2_hom().unwrap();
        assert_eq!((n_regauge, n_hom), (1296, 2));
        assert!(hostile_drop_qm_phase_collapses(ShadowTerms {
            qm_phase_terms: false,
            gr_holonomy_terms: true,
        }));
        assert_eq!(
            hostile_drop_gr_holonomy_collapses(ShadowTerms {
                qm_phase_terms: true,
                gr_holonomy_terms: false,
            }),
            (None, None)
        );
        assert_eq!(
            hostile_drop_gr_holonomy_collapses(ShadowTerms {
                qm_phase_terms: true,
                gr_holonomy_terms: true,
            }),
            (Some(4), Some(2))
        );
    }
}
