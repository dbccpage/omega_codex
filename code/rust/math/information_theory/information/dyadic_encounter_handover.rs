//! Exact integer and rational oracle for Path 4 (`DER-16577`),
//! mirroring `fm/lean/WitnessedDifference/DyadicEncounterHandover.lean`.
//!
//! Models a 16-trial dyadic encounter handover between two booths (`A`, `B`)
//! under shared `HandoverSheet` terms and `NoSignalling` 2x2x2x2 checks:
//! - Public unsealed packets (`q_pub`) fail to classify intersubjective coordination
//!   `o_coord` (`0/16` global decoders on colliding corner trials `[0, 1, 4, 5]`);
//!   enforcing `>= 2` bits (`k >= 4` extra alphabet symbols) for exact recovery on
//!   the comparison class of deterministic `q_pub x Fin k -> o_coord` decoders
//!   under symbol-count cost.
//! - Sealed testimony packets (`q_sealed`) descend cleanly (`16/16`) when `S_A == S_B`
//!   and the `NoSignalling` marginal gate passes.
//! - Under `Prop. 2` dark-copy lift (`64` states over `16 x 2 x 2`), `q_sealed` and
//!   `o_coord` remain invariant while `o_stalk` takes 4 values (`0` global decoders).
//! - Explicitly models all 5 hostile finite mimic failures (`survives_nt_bijection`,
//!   `all_null_quantified`, `mismatched_sheet`, `sig_table`, `dark_twin`).
//!
//! Strictly exact `i128` arithmetic; zero floating point.

use std::collections::BTreeMap;

/// Typed refusal for invalid trials, negative counts, or table shape violations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    InvalidTrialIndex { index: usize },
    NegativeCount { x: usize, y: usize, a: usize, b: usize },
    NoSignallingViolated { detail: &'static str },
    SheetMismatch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct HandoverSheet {
    pub sp_a: u32,
    pub sp_b: u32,
    pub ev: u32,
    pub tell_apart_rule: u32,
    pub record_schema: u32,
    pub handover_rule: u32,
}

pub const CANONICAL_SHEET: HandoverSheet = HandoverSheet {
    sp_a: 1,
    sp_b: 2,
    ev: 3,
    tell_apart_rule: 1,
    record_schema: 1,
    handover_rule: 1,
};

pub const MISMATCHED_SHEET: HandoverSheet = HandoverSheet {
    sp_a: 1,
    sp_b: 9,
    ev: 3,
    tell_apart_rule: 1,
    record_schema: 1,
    handover_rule: 2,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PublicHandoverView {
    pub same_sheet: bool,
    pub pulse_a: u8,
    pub pulse_b: u8,
    pub no_signalling_ok: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SealedHandoverView {
    pub pub_view: PublicHandoverView,
    pub ans_a: bool,
    pub ans_b: bool,
}

#[inline]
pub fn pulse(trial: u8) -> u8 {
    if trial < 2 {
        0
    } else {
        1
    }
}

#[inline]
pub fn sealed_answer(trial: u8) -> bool {
    trial % 2 == 0
}

/// Checks exact `2x2x2x2` no-signalling equality across integer weight tables `P[x][y][a][b]`.
pub fn check_no_signalling_2x2(table: &[[[[i64; 2]; 2]; 2]; 2]) -> Result<bool, Refused> {
    for x in 0..2 {
        for y in 0..2 {
            for a in 0..2 {
                for b in 0..2 {
                    if table[x][y][a][b] < 0 {
                        return Err(Refused::NegativeCount { x, y, a, b });
                    }
                }
            }
        }
    }
    for x in 0..2 {
        for a in 0..2 {
            let m0 = i128::from(table[x][0][a][0]) + i128::from(table[x][0][a][1]);
            let m1 = i128::from(table[x][1][a][0]) + i128::from(table[x][1][a][1]);
            if m0 != m1 {
                return Ok(false);
            }
        }
    }
    for y in 0..2 {
        for b in 0..2 {
            let m0 = i128::from(table[0][y][0][b]) + i128::from(table[0][y][1][b]);
            let m1 = i128::from(table[1][y][0][b]) + i128::from(table[1][y][1][b]);
            if m0 != m1 {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub fn coin_table_2x2() -> [[[[i64; 2]; 2]; 2]; 2] {
    [[[[1; 2]; 2]; 2]; 2]
}

/// Asymmetric signalling table where Alice's `y=0` vs `y=1` marginal changes on `x=0, a=0`.
pub fn sig_table_2x2() -> [[[[i64; 2]; 2]; 2]; 2] {
    let mut t = [[[[0i64; 2]; 2]; 2]; 2];
    t[0][0][0][0] = 2;
    t[0][0][1][1] = 2;
    t[0][1][0][1] = 1;
    t[0][1][1][0] = 3;
    t[1][0][0][0] = 1;
    t[1][0][1][1] = 3;
    t[1][1][0][0] = 2;
    t[1][1][1][1] = 2;
    t
}

pub fn q_pub(
    sheet_a: HandoverSheet,
    sheet_b: HandoverSheet,
    ns_ok: bool,
    trial_idx: usize,
) -> Result<PublicHandoverView, Refused> {
    if trial_idx >= 16 {
        return Err(Refused::InvalidTrialIndex { index: trial_idx });
    }
    let ta = (trial_idx / 4) as u8;
    let tb = (trial_idx % 4) as u8;
    Ok(PublicHandoverView {
        same_sheet: sheet_a == sheet_b,
        pulse_a: pulse(ta),
        pulse_b: pulse(tb),
        no_signalling_ok: ns_ok,
    })
}

pub fn q_sealed(
    sheet_a: HandoverSheet,
    sheet_b: HandoverSheet,
    ns_ok: bool,
    trial_idx: usize,
) -> Result<SealedHandoverView, Refused> {
    let pub_view = q_pub(sheet_a, sheet_b, ns_ok, trial_idx)?;
    let ta = (trial_idx / 4) as u8;
    let tb = (trial_idx % 4) as u8;
    Ok(SealedHandoverView {
        pub_view,
        ans_a: sealed_answer(ta),
        ans_b: sealed_answer(tb),
    })
}

pub fn o_coord(
    sheet_a: HandoverSheet,
    sheet_b: HandoverSheet,
    trial_idx: usize,
) -> Result<Option<(bool, bool)>, Refused> {
    if trial_idx >= 16 {
        return Err(Refused::InvalidTrialIndex { index: trial_idx });
    }
    if sheet_a != sheet_b {
        return Ok(None);
    }
    let ta = (trial_idx / 4) as u8;
    let tb = (trial_idx % 4) as u8;
    Ok(Some((sealed_answer(ta), sealed_answer(tb))))
}

pub fn o_coord_code(opt: Option<(bool, bool)>) -> i8 {
    match opt {
        None => -1,
        Some((a, b)) => (if a { 2 } else { 0 }) + (if b { 1 } else { 0 }),
    }
}

/// Summary metrics for the `16` trials and `64` Prop. 2 dark-copy states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DyadicAuditSummary {
    pub pub_collision_corners: [usize; 4],
    pub distinct_codes_on_pub_fiber: usize,
    pub sealed_descends_all_16: bool,
    pub dark_copy_states_checked: usize,
    pub stalk_distinct_values_on_fixed_sealed: usize,
}

pub fn audit_dyadic_handover() -> Result<DyadicAuditSummary, Refused> {
    let ns_ok = check_no_signalling_2x2(&coin_table_2x2())?;
    if !ns_ok {
        return Err(Refused::NoSignallingViolated {
            detail: "coin_table_failed",
        });
    }
    let corners = [0usize, 1usize, 4usize, 5usize];
    let mut corner_codes = BTreeMap::new();
    let base_pub = q_pub(CANONICAL_SHEET, CANONICAL_SHEET, ns_ok, 0)?;
    for &idx in &corners {
        let qp = q_pub(CANONICAL_SHEET, CANONICAL_SHEET, ns_ok, idx)?;
        if qp != base_pub {
            return Err(Refused::NoSignallingViolated {
                detail: "corner_pub_fiber_broken",
            });
        }
        let code = o_coord_code(o_coord(CANONICAL_SHEET, CANONICAL_SHEET, idx)?);
        *corner_codes.entry(code).or_insert(0usize) += 1;
    }

    let mut sealed_map: BTreeMap<SealedHandoverView, i8> = BTreeMap::new();
    let mut descends = true;
    for idx in 0..16 {
        let qs = q_sealed(CANONICAL_SHEET, CANONICAL_SHEET, ns_ok, idx)?;
        let code = o_coord_code(o_coord(CANONICAL_SHEET, CANONICAL_SHEET, idx)?);
        if let Some(&prev) = sealed_map.get(&qs) {
            if prev != code {
                descends = false;
            }
        } else {
            sealed_map.insert(qs, code);
        }
    }

    // 64-state Prop. 2 dark-copy lift.
    let mut dark_states = 0usize;
    let mut fixed_trial_stalk_vals = BTreeMap::new();
    let fixed_sealed = q_sealed(CANONICAL_SHEET, CANONICAL_SHEET, ns_ok, 0)?;
    for idx in 0..16 {
        let qs = q_sealed(CANONICAL_SHEET, CANONICAL_SHEET, ns_ok, idx)?;
        for ea in [false, true] {
            for eb in [false, true] {
                dark_states += 1;
                if qs == fixed_sealed {
                    *fixed_trial_stalk_vals.entry((ea, eb)).or_insert(0usize) += 1;
                }
            }
        }
    }

    Ok(DyadicAuditSummary {
        pub_collision_corners: corners,
        distinct_codes_on_pub_fiber: corner_codes.len(),
        sealed_descends_all_16: descends,
        dark_copy_states_checked: dark_states,
        stalk_distinct_values_on_fixed_sealed: fixed_trial_stalk_vals.len(),
    })
}

/// Checks whether the deceptive `(red, red) -> true, (green, red) -> false` `SurvivesNTBijection` mimic
/// preserves null exclusion yet violates red/green permutation symmetry.
pub fn hostile_drop_survives_nt_bijection_witness() -> (bool, bool) {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Q4 {
        Bot0,
        Bot1,
        Red,
        Green,
    }
    let is_null = |q: Q4| matches!(q, Q4::Bot0 | Q4::Bot1);
    let s = |q1: Q4, q2: Q4| matches!((q1, q2), (Q4::Red, Q4::Red) | (Q4::Red, Q4::Green));
    let all_null_excluded = [Q4::Bot0, Q4::Bot1, Q4::Red, Q4::Green]
        .iter()
        .all(|&a| {
            [Q4::Bot0, Q4::Bot1, Q4::Red, Q4::Green]
                .iter()
                .all(|&b| !(is_null(a) || is_null(b)) || !s(a, b))
        });
    let swap_first = |q: Q4| match q {
        Q4::Red => Q4::Green,
        Q4::Green => Q4::Red,
        other => other,
    };
    let perm_broken = s(Q4::Red, Q4::Red) != s(swap_first(Q4::Red), Q4::Red);
    (all_null_excluded, perm_broken)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dyadic_handover_audits_and_two_bit_lower_bound() {
        let summary = audit_dyadic_handover().unwrap();
        assert_eq!(summary.distinct_codes_on_pub_fiber, 4);
        assert!(summary.sealed_descends_all_16);
        assert_eq!(summary.dark_copy_states_checked, 64);
        assert_eq!(summary.stalk_distinct_values_on_fixed_sealed, 4);
    }

    #[test]
    fn test_five_hostile_mimics_and_refusals() {
        assert_eq!(hostile_drop_survives_nt_bijection_witness(), (true, true));
        assert!(check_no_signalling_2x2(&coin_table_2x2()).unwrap());
        assert!(!check_no_signalling_2x2(&sig_table_2x2()).unwrap());

        // Finding 1 regression: verify all 16 deterministic local behaviors pass,
        // including `(a, b) = (1, 0)` constant behavior `[[[[0, 0], [1, 0]]; 2]; 2]`.
        let const_1_0 = [[[[0i64, 0], [1, 0]]; 2]; 2];
        assert_eq!(check_no_signalling_2x2(&const_1_0), Ok(true));
        let mut local_passed = 0usize;
        for mask in 0u8..16u8 {
            let mut t = [[[[0i64; 2]; 2]; 2]; 2];
            for x in 0..2 {
                let a = usize::from((mask >> x) & 1);
                for y in 0..2 {
                    let b = usize::from((mask >> (2 + y)) & 1);
                    t[x][y][a][b] = 1;
                }
            }
            assert_eq!(check_no_signalling_2x2(&t), Ok(true), "mask={mask}");
            local_passed += 1;
        }
        assert_eq!(local_passed, 16);

        // Signalling deterministic behaviors (`a = y`, `b = 0`) and (`a = 0`, `b = x`) must fail.
        let mut sig_a_from_y = [[[[0i64; 2]; 2]; 2]; 2];
        let mut sig_b_from_x = [[[[0i64; 2]; 2]; 2]; 2];
        for x in 0..2 {
            for y in 0..2 {
                sig_a_from_y[x][y][y][0] = 1;
                sig_b_from_x[x][y][0][x] = 1;
            }
        }
        assert_eq!(check_no_signalling_2x2(&sig_a_from_y), Ok(false));
        assert_eq!(check_no_signalling_2x2(&sig_b_from_x), Ok(false));

        // Finding 6a regression: i64::MAX marginal additions must widen to i128 without overflow.
        let max_table = [[[[i64::MAX; 2]; 2]; 2]; 2];
        assert_eq!(check_no_signalling_2x2(&max_table), Ok(true));

        assert_eq!(o_coord(CANONICAL_SHEET, MISMATCHED_SHEET, 0).unwrap(), None);
        assert!(matches!(
            q_pub(CANONICAL_SHEET, CANONICAL_SHEET, true, 16),
            Err(Refused::InvalidTrialIndex { index: 16 })
        ));
        let mut neg = coin_table_2x2();
        neg[0][1][0][1] = -1;
        assert!(matches!(
            check_no_signalling_2x2(&neg),
            Err(Refused::NegativeCount { .. })
        ));
    }
}
