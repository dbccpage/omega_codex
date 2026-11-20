//! Checks for DER-12300 (`WitnessedDifference.PowerChartSelector`, Rust module
//! `omega_codex_kernels::spine::information::power_chart_selector`).
//!
//! What is compared with what:
//! - for every weight pair in `1..=4` squared and exponent in `1..=5`, the set of scales in
//!   `-12..=12` at which the chart keeps weight under the exchange `(a, b) -> (a + b, a - b)`
//!   on the box `-3..=3` squared, against the Lean `selector`: nonempty exactly when the weights
//!   are equal and the exponent is 2, and then exactly the scale 2;
//! - the edges of the class: exponent 0 keeps weight at scale 1 for every weight pair, zero
//!   weights keep weight at every exponent, and the swap keeps every equal-weight chart at
//!   scale 1 for every exponent (it selects nothing);
//! - the exchange has no integer preimage of `(1, 0)` on the box (Lean `mix_not_onto`);
//! - on all 6561 four-point Gaussian states with parts in `-1..=1`, the four-point transform
//!   multiplies the sum of squared moduli by 4 (Lean `c4_parseval`), while the L1 of the real
//!   parts has no common scale (Lean `c4_l1_not_scaled`).
//!
//! The boxes are finite. The statements for every integer state are the Lean module.

use omega_codex_kernels::spine::information::power_chart_selector::{
    c4_box, c4_norm, c4_re_l1, c4_transform, keeping_scales, keeps_weight_at, mix, swap, unit_has_preimage,
};

const BOUND: i64 = 3;
const CMAX: i64 = 12;

#[test]
fn the_selector_on_the_box() {
    let mut kept = Vec::new();
    for w0 in 1..=4 {
        for w1 in 1..=4 {
            for p in 1..=5u32 {
                let scales = keeping_scales(mix, w0, w1, p, CMAX, BOUND);
                if w0 == w1 && p == 2 {
                    assert_eq!(scales, vec![2], "w = ({w0}, {w1}), p = {p}");
                    kept.push((w0, w1, p));
                } else {
                    assert!(scales.is_empty(), "w = ({w0}, {w1}), p = {p} keeps at {scales:?}");
                }
            }
        }
    }
    assert_eq!(kept, vec![(1, 1, 2), (2, 2, 2), (3, 3, 2), (4, 4, 2)]);
}

#[test]
fn the_edges_of_the_class() {
    for w0 in 0..=3 {
        for w1 in 0..=3 {
            assert!(keeps_weight_at(mix, w0, w1, 0, 1, BOUND), "exponent 0, w = ({w0}, {w1})");
        }
    }
    for p in 0..=5u32 {
        assert!(keeps_weight_at(mix, 0, 0, p, 0, BOUND), "zero weights, p = {p}");
        assert!(keeps_weight_at(swap, 1, 1, p, 1, BOUND), "swap, p = {p}");
    }
    // The swap keeps exponents 1 and 3 alike: no exponent is selected by it.
    assert!(keeps_weight_at(swap, 2, 2, 1, 1, BOUND) && keeps_weight_at(swap, 2, 2, 3, 1, BOUND));
    // With unequal weights the swap keeps nothing at scale 1.
    assert!(!keeps_weight_at(swap, 1, 2, 2, 1, BOUND));
}

#[test]
fn the_exchange_is_not_onto_the_integers() {
    assert!(!unit_has_preimage(10));
    for a in -BOUND..=BOUND {
        for b in -BOUND..=BOUND {
            let (x, y) = mix(a, b);
            assert_eq!(mix(x, y), (2 * a, 2 * b));
        }
    }
}

#[test]
fn four_point_parseval_and_l1() {
    let states = c4_box(1);
    assert_eq!(states.len(), 6561);
    let mut l1_ratios = std::collections::BTreeSet::new();
    for x in &states {
        let f = c4_transform(*x);
        assert_eq!(c4_norm(f), 4 * c4_norm(*x), "{x:?}");
        let (num, den) = (c4_re_l1(f), c4_re_l1(*x));
        if den != 0 {
            l1_ratios.insert((num * 1000) / den);
        }
    }
    // L1 of the real parts is scaled by 4 on the unit and by 1 on the constant vector.
    assert!(l1_ratios.contains(&4000) && l1_ratios.contains(&1000));
    let unit = c4_transform([(1, 0), (0, 0), (0, 0), (0, 0)]);
    assert_eq!(c4_re_l1(unit), 4);
    let constant = c4_transform([(1, 0); 4]);
    assert_eq!(c4_re_l1(constant), 4);
    assert_eq!(constant, [(4, 0), (0, 0), (0, 0), (0, 0)]);
}

#[test]
#[should_panic(expected = "power_chart_selector: exact value out of the i64/i128 range")]
fn abs_pow_overflow_stops_instead_of_wrapping() {
    let _ = omega_codex_kernels::spine::information::power_chart_selector::abs_pow(i64::MIN, 3);
}

#[test]
fn gi_norm_c4_norm_and_negative_bounds_do_not_wrap() {
    use omega_codex_kernels::spine::information::power_chart_selector::gi_norm;

    assert!(keeps_weight_at(mix, 1, 2, 3, 5, i64::MIN));
    assert!(keeping_scales(mix, 1, 1, 2, i64::MIN, 3).is_empty());
    assert!(!unit_has_preimage(i64::MIN));
    assert!(c4_box(i64::MIN).is_empty());

    assert_eq!(gi_norm((i64::MIN, 0)), 1i128 << 126);
    assert!(std::panic::catch_unwind(|| gi_norm((i64::MIN, i64::MIN))).is_err());
    assert!(std::panic::catch_unwind(|| {
        c4_norm([(i64::MIN, 0), (i64::MIN, 0), (0, 0), (0, 0)])
    })
    .is_err());
}
