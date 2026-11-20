//! Replay the two finite T06 tables and challenge the Case M timing and policy.
#[allow(dead_code)]
#[path = "../../../../../code/rust/src/spine/information/no_signalling_core.rs"]
mod core_box;

use core_box::{
    alice_marginal, bob_marginal, chsh_num, correlator_num, deterministic_local_box, is_valid_box,
    satisfies_no_signalling, signalling_box, BipartiteBox,
};

const T06: &str = include_str!("../../../lean4/t06_verified.lean");

// Read the displayed lists proved by T06Review.cells and T06Review.upperL.
// Fail closed if the display or its size changes. The Lean gate checks the proofs.
fn theorem_table(theorem: &str, display: &str) -> BipartiteBox {
    let start = T06.split_once(theorem).expect("missing T06 theorem").1;
    let declaration = start.split("\ntheorem ").next().unwrap();
    let list = declaration
        .split_once(display)
        .expect("missing T06 display")
        .1
        .trim_start();
    let cells = list.strip_prefix('[').unwrap().split_once(']').unwrap().0;
    let weights: Vec<i64> = cells
        .split(',')
        .map(|cell| cell.trim().parse().unwrap())
        .collect();
    assert_eq!(weights.len(), 16);
    std::array::from_fn(|x| {
        std::array::from_fn(|y| {
            std::array::from_fn(|a| std::array::from_fn(|b| weights[8 * x + 4 * y + 2 * a + b]))
        })
    })
}

fn resource() -> BipartiteBox {
    theorem_table("theorem cells :", "(List.range 16).map p =")
}

fn matched_local() -> BipartiteBox {
    theorem_table("theorem upperL :", "(List.range 16).map (marg loc) =")
}

// The controller receives final actions or a missing commitment. Its reference
// inputs are the actual cues; a misset instrument can sample a different row.
fn score_trials(
    table: &BipartiteBox,
    settings: impl Fn(usize, usize) -> (usize, usize),
    actions: impl Fn(usize, usize) -> Option<(usize, usize)>,
) -> (i64, i64) {
    let mut wins = 0;
    let mut trials = 0;
    for (x, y) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        let (sx, sy) = settings(x, y);
        for (a, row) in table[sx][sy].iter().enumerate() {
            for (b, &weight) in row.iter().enumerate() {
                trials += weight;
                if let Some((crew, bob)) = actions(a, b) {
                    if crew ^ bob == x * y {
                        wins += weight;
                    }
                }
            }
        }
    }
    (wins, trials)
}

fn printed_actions(table: &BipartiteBox) -> (i64, i64) {
    score_trials(table, |x, y| (x, y), |a, b| Some((a, b)))
}

#[test]
fn resource_and_attaining_repair_match_on_both_marginals() {
    for (table, correlations, signed, win) in [
        (resource(), [12, 12, 16, -16], 56, 68),
        (matched_local(), [12, 12, 8, -8], 40, 60),
    ] {
        assert_eq!(is_valid_box(&table), Some(20));
        assert!(satisfies_no_signalling(&table));
        for (x, y) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            assert_eq!(correlator_num(&table, x, y), correlations[2 * x + y]);
            for outcome in 0..2 {
                assert_eq!(alice_marginal(&table, outcome, x, y), 10);
                assert_eq!(bob_marginal(&table, outcome, x, y), 10);
            }
        }
        assert_eq!(chsh_num(&table), signed);
        assert_eq!(printed_actions(&table), (win, 80));
    }
    let best = (0..16)
        .map(|mask| printed_actions(&deterministic_local_box(mask)).0)
        .max();
    assert_eq!(best, Some(3));
}

#[test]
fn distinguish_remote_setting_signal_from_joint_advantage() {
    let leak = signalling_box();
    assert_eq!(is_valid_box(&leak), Some(1));
    assert_eq!(alice_marginal(&leak, 0, 0, 0), 1);
    assert_eq!(alice_marginal(&leak, 0, 0, 1), 0);
    assert!(!satisfies_no_signalling(&leak));
}

#[test]
fn missetting_reversal_refusal_and_selection_change_the_score() {
    let p = resource();
    let faithful = |a, b| Some((a, b));
    let correct = |x, y| (x, y);
    assert_eq!(score_trials(&p, |x, y| (1 - x, y), faithful), (40, 80));
    assert_eq!(score_trials(&p, correct, |a, b| Some((1 - a, b))), (12, 80));
    assert_eq!(
        score_trials(&p, correct, |a, b| (a == 0).then_some((a, b))),
        (34, 80)
    );

    // Both wings send zero. Discarding the entire losing 11 context at the
    // receiver fabricates perfect coordination from this local strategy.
    let local = deterministic_local_box(0);
    assert_eq!(printed_actions(&local), (3, 4));
    let kept: i64 = [(0, 0), (0, 1), (1, 0)]
        .into_iter()
        .map(|(x, y)| local[x][y][0][0])
        .sum();
    assert_eq!(kept, 3);
    assert_eq!(printed_actions(&local).0, kept);
    assert_ne!(printed_actions(&local).1, kept);
}

const K: f64 = 100_000.0; // r_s / c in seconds
const CAMERA: f64 = K * 625.0 / 49.0;
const CREW: f64 = K * 2500.0 / 99.0;
const BOB: f64 = CREW + 300.0;

fn lapse(u: f64) -> f64 {
    (1.0 - K / u).sqrt()
}

// Independent monotone lower/upper rectangle sums for dt/du along a direct
// radial light ray. Floating-point tests use wide tolerances; the schedule's
// strict rational certificates do not depend on these estimates.
fn radial_bounds(lo: f64, hi: f64) -> (f64, f64) {
    let n = 16384;
    let step = (hi - lo) / f64::from(n);
    let dt = |index| step / (1.0 - K / (lo + f64::from(index) * step));
    ((1..=n).map(dt).sum(), (0..n).map(dt).sum())
}

#[test]
fn proper_clock_and_wavelength_calibration_change_the_record_gate() {
    let (early, late) = radial_bounds(CAMERA, CREW);
    assert!(1_322_160.0 < early && early < 1_322_165.66);
    assert!(1_322_165.66 < late && late < 1_322_170.0);
    let source_elapsed = 100.0 * lapse(CREW);
    let received_elapsed = 100.0 * lapse(CAMERA);
    assert!((source_elapsed - 98.0).abs() < 1e-9);
    assert!((received_elapsed - 96.0).abs() < 1e-9);
    assert!(received_elapsed + 0.25 < 97.0 && source_elapsed - 0.25 > 97.0);
    let received_nm = 630.0 * received_elapsed / source_elapsed;
    assert!((received_nm - 617.14).abs() < 0.01);
    assert!((received_nm * source_elapsed / received_elapsed - 630.0).abs() < 1e-9);
    assert!((received_nm * received_elapsed / source_elapsed - 630.0).abs() > 20.0);
}

#[test]
fn full_human_windows_relay_precursor_and_common_future() {
    let (early, late) = radial_bounds(CREW, BOB);
    assert!(312.3690 < early && early <= late && late < 312.3692);
    assert!(((96.0 - 2.0) * lapse(CREW) - 92.12).abs() < 1e-9);
    assert!(((102.0 - 4.0) * lapse(BOB) - 96.04).abs() < 0.001);
    // Subtract 0.5 s in optical radius at each terminal. Include all guarded
    // input-to-latch events, not just the two instrument measurements.
    let endpoint_lower = early - 1.0;
    assert!(1.0 + endpoint_lower - 103.0 > 197.0);
    assert!(3.0 + endpoint_lower - 97.0 > 205.0);
    let (crew_to_camera, _) = radial_bounds(CAMERA, CREW);
    let (camera_to_bob, _) = radial_bounds(CAMERA, BOB);
    assert!(crew_to_camera + camera_to_bob > 2_644_000.0);
    assert!(-259.0 + late < 60.0); // early exposure can reach the first measurement
    assert!(103.0 + 1.0 + late < 430.0 && 97.0 + 1.0 < 430.0);
    assert!(103.0 + 1.0 + early > 400.0); // earlier receiving gate loses the last Bob dispatch
}
