//! Exact rational schedules for the H1/H2/H3a prompt comparisons.
//!
//! AuthorityEffect: None. A sufficient stop is one comparison on the declared
//! carriers. It is not a necessary condition and not a device or complexity theorem.
//! Core arithmetic uses `engine_number_theory::Rational` (`num_rational::BigRational`).
//! No `f64`.

use engine_number_theory::{ri, Rational};

use crate::repair_limit::repair_capacity_t;

/// Declared integer carriers. Denominators of zero make the ratio undefined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H1Schedule {
    pub delta0: u32,
    pub sigma_v: u32,
    pub gamma_num: u32,
    pub gamma_den: u32,
    pub tau_num: u32,
    pub tau_den: u32,
    pub snr_num: u32,
    pub snr_den: u32,
    pub length: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2Account {
    pub n: u32,
    pub d: u32,
    pub b_dec: u32,
    pub lambda_burst: u32,
    pub depth: u32,
    pub p_cool: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FalsifierRow {
    pub node_id: &'static str,
    pub holds_on: &'static str,
}

fn ru(n: u32) -> Rational {
    ri(i64::from(n))
}

fn rat_pow(base: &Rational, exp: u32) -> Rational {
    let mut result = ri(1);
    let mut factor = base.clone();
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            result *= &factor;
        }
        factor *= factor.clone();
        e /= 2;
    }
    result
}

pub fn residual_gap(s: &H1Schedule) -> Rational {
    ru(s.delta0) - ru(s.sigma_v)
}

pub fn no_positive_residual(s: &H1Schedule) -> bool {
    s.delta0 == 0 || residual_gap(s) <= ri(0)
}

/// `(Δ₀ - σ_V)^L` and `(γ_num/γ_den)*(τ_num/τ_den)*Δ₀^L`, when both ratios are defined
/// and the residual gap is positive. `None` is not domination.
pub fn cleared_exp_and_exposure(s: &H1Schedule) -> Option<(Rational, Rational)> {
    if s.delta0 == 0 || s.gamma_den == 0 || s.tau_den == 0 || residual_gap(s) <= ri(0) {
        return None;
    }
    let gap = residual_gap(s);
    let exp_piece = rat_pow(&gap, s.length);
    let exposure = (ru(s.gamma_num) / ru(s.gamma_den)) * (ru(s.tau_num) / ru(s.tau_den));
    let scaled = exposure * rat_pow(&ru(s.delta0), s.length);
    Some((exp_piece, scaled))
}

pub fn exp_dominated_by_exposure(s: &H1Schedule) -> bool {
    match cleared_exp_and_exposure(s) {
        Some((exp_piece, scaled)) => exp_piece <= scaled,
        None => false,
    }
}

pub fn snr_not_above_declared_line(s: &H1Schedule) -> bool {
    s.snr_den == 0 || s.snr_num <= s.snr_den
}

pub fn h1_sufficient_stop(s: &H1Schedule) -> bool {
    no_positive_residual(s) || exp_dominated_by_exposure(s) || snr_not_above_declared_line(s)
}

pub fn quarter() -> H1Schedule {
    H1Schedule {
        delta0: 2,
        sigma_v: 1,
        gamma_num: 1,
        gamma_den: 1,
        tau_num: 1,
        tau_den: 4,
        snr_num: 3,
        snr_den: 1,
        length: 3,
    }
}

pub fn sixteenth() -> H1Schedule {
    H1Schedule {
        tau_den: 16,
        ..quarter()
    }
}

pub fn low_snr() -> H1Schedule {
    H1Schedule {
        snr_num: 1,
        snr_den: 2,
        ..sixteenth()
    }
}

pub fn closed_gap() -> H1Schedule {
    H1Schedule {
        sigma_v: 2,
        ..quarter()
    }
}

pub fn repair_slots(a: &H2Account) -> u32 {
    u32::try_from(repair_capacity_t(
        usize::try_from(a.d).unwrap_or(usize::MAX),
    ))
    .unwrap_or(u32::MAX)
}

pub fn decoder_margin(a: &H2Account) -> i128 {
    let slots = i128::from(repair_slots(a));
    let syndrome = i128::from(a.n) * i128::from(a.d);
    let burst = i128::from(a.lambda_burst) * i128::from(a.depth);
    i128::from(a.b_dec) * slots - syndrome * burst
}

pub fn cooling_margin(a: &H2Account) -> i128 {
    i128::from(a.p_cool) - i128::from(a.n) * i128::from(a.depth)
}

pub fn h2_sufficient_stop(a: &H2Account) -> bool {
    decoder_margin(a) < 0 || cooling_margin(a) < 0
}

pub fn d2_burst() -> H2Account {
    H2Account {
        n: 4,
        d: 2,
        b_dec: 8,
        lambda_burst: 1,
        depth: 1,
        p_cool: 100,
    }
}

pub fn d2_idle() -> H2Account {
    H2Account {
        lambda_burst: 0,
        ..d2_burst()
    }
}

pub fn d31_idle() -> H2Account {
    H2Account {
        d: 31,
        lambda_burst: 0,
        ..d2_burst()
    }
}

pub fn d7_heavy() -> H2Account {
    H2Account {
        n: 8,
        d: 7,
        b_dec: 1,
        lambda_burst: 2,
        depth: 4,
        p_cool: 1000,
    }
}

pub fn cool_short() -> H2Account {
    H2Account {
        n: 4,
        d: 31,
        b_dec: 100,
        lambda_burst: 0,
        depth: 5,
        p_cool: 1,
    }
}

pub fn bit(b: bool) -> u32 {
    u32::from(b)
}

pub fn weight3(a: bool, b: bool, c: bool) -> u32 {
    bit(a) + bit(b) + bit(c)
}

pub fn parity3(a: bool, b: bool, c: bool) -> bool {
    a ^ b ^ c
}

pub fn certificate_holds(
    claimed_weight: u32,
    claimed_odd: bool,
    a: bool,
    b: bool,
    c: bool,
) -> bool {
    weight3(a, b, c) == claimed_weight && parity3(a, b, c) == claimed_odd
}

pub fn even_weight(a: bool, b: bool) -> bool {
    (bit(a) + bit(b)).is_multiple_of(2)
}

/// Node ids copied from the two DAG files this schedule is allowed to name.
/// The bool columns are not stored here; callers compute them.
pub fn falsifier_queue() -> Vec<FalsifierRow> {
    vec![
        FalsifierRow {
            node_id: "QC-H1-01",
            holds_on: "equal-spectrum ring terms already on MAJ-04; this schedule does not restate them",
        },
        FalsifierRow {
            node_id: "QC-H1-03",
            holds_on: "M-R6 device, two-loop readout, and carrier terms are still open",
        },
        FalsifierRow {
            node_id: "QC-H1-GATE",
            holds_on: "sixteenth exposure misses the exponential piece; quarter exposure meets it",
        },
        FalsifierRow {
            node_id: "MAJ-12",
            holds_on: "closed residual gap is a different predicate from exposure domination",
        },
        FalsifierRow {
            node_id: "MAJ-13",
            holds_on: "declared SNR line 1 is not the exposure comparison",
        },
        FalsifierRow {
            node_id: "MAJ-14",
            holds_on: "positive control remains an empirical two-loop length record, not this predicate",
        },
        FalsifierRow {
            node_id: "QC-H2-02",
            holds_on: "distance-2 burst margin differs from the idle burst margin",
        },
        FalsifierRow {
            node_id: "QC-H2-03",
            holds_on: "cooling margin and decoder margin disagree on cool_short",
        },
        FalsifierRow {
            node_id: "QC-H2-GATE",
            holds_on: "idle d=31 account does not trip the sufficient stop; heavy d=7 account does",
        },
        FalsifierRow {
            node_id: "QC-H3A-01",
            holds_on: "relativization, natural proofs, and algebrization are not decided here",
        },
        FalsifierRow {
            node_id: "QC-H3A-GATE",
            holds_on: "one bit flip rejects this stale weight-1 odd certificate; a double flip can preserve even weight",
        },
        FalsifierRow {
            node_id: "QC-H3B-02",
            holds_on: "no polynomial factoring witness is computed in this module",
        },
        FalsifierRow {
            node_id: "QC-SYNTH-01",
            holds_on: "H1 stop, H2 stop, and the parity plant are separate comparisons",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quarter_cleared_comparison_differs_from_sixteenth() {
        let (q_exp, q_scaled) = cleared_exp_and_exposure(&quarter()).unwrap();
        let (s_exp, s_scaled) = cleared_exp_and_exposure(&sixteenth()).unwrap();
        assert!(q_exp <= q_scaled);
        assert!(s_exp > s_scaled);
        assert_ne!(
            exp_dominated_by_exposure(&quarter()),
            exp_dominated_by_exposure(&sixteenth())
        );
        assert_ne!(
            h1_sufficient_stop(&sixteenth()),
            h1_sufficient_stop(&quarter())
        );
    }

    #[test]
    fn closed_gap_and_low_snr_are_not_the_exposure_comparison() {
        assert!(cleared_exp_and_exposure(&closed_gap()).is_none());
        assert_ne!(
            no_positive_residual(&closed_gap()),
            exp_dominated_by_exposure(&closed_gap())
        );
        assert_ne!(
            snr_not_above_declared_line(&low_snr()),
            exp_dominated_by_exposure(&low_snr())
        );
    }

    #[test]
    fn h2_margins_disagree_across_the_declared_accounts() {
        assert_ne!(decoder_margin(&d2_burst()), decoder_margin(&d2_idle()));
        assert_ne!(
            h2_sufficient_stop(&d31_idle()),
            h2_sufficient_stop(&d7_heavy())
        );
        assert_ne!(
            cooling_margin(&cool_short()) < 0,
            decoder_margin(&cool_short()) < 0
        );
        assert_ne!(repair_slots(&d2_burst()), repair_slots(&d31_idle()));
    }

    #[test]
    fn stale_parity_certificate_dies_on_one_flip_and_even_weight_can_survive_two() {
        assert_ne!(
            certificate_holds(1, true, true, false, false),
            certificate_holds(1, true, false, false, false)
        );
        assert_ne!(even_weight(false, false), even_weight(true, false));
        assert_eq!(even_weight(false, false), even_weight(true, true));
    }

    #[test]
    fn queue_uses_only_named_nodes_and_the_stops_are_not_one_bit() {
        let ids: Vec<&str> = falsifier_queue().iter().map(|row| row.node_id).collect();
        assert!(ids.contains(&"QC-H1-GATE"));
        assert!(ids.contains(&"QC-H2-GATE"));
        assert!(ids.contains(&"QC-H3A-GATE"));
        assert!(ids.contains(&"MAJ-14"));
        assert_ne!(
            h1_sufficient_stop(&sixteenth()),
            h2_sufficient_stop(&d7_heavy())
        );
    }
}
