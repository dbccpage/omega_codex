//! Independent replay of the Living Decision. Weights are integers unless a
//! test explicitly evaluates a clock, a light path, or a proper distance.
#[allow(dead_code)]
#[path = "../../../../../code/rust/src/spine/information/no_signalling_core.rs"]
mod boxes;

use boxes::{
    chsh_num, deterministic_local_box, is_valid_box, satisfies_no_signalling, BipartiteBox,
};

type Mat = [[i64; 2]; 2];
const I: Mat = [[1, 0], [0, 1]];
const CREW: [Mat; 2] = [[[1, 0], [0, -1]], [[0, 1], [1, 0]]];
const BOB_TIMES_FIVE: [Mat; 2] = [[[3, 4], [4, -3]], [[3, -4], [-4, -3]]];

// On Phi+, <A tensor B> = trace(A^T B)/2. Bit zero denotes the positive
// eigenvalue for both instruments. The two projectors give denominator 40.
fn born_table() -> BipartiteBox {
    born_table_with_bob(&BOB_TIMES_FIVE)
}

fn born_table_with_bob(bob_times_five: &[Mat; 2]) -> BipartiteBox {
    std::array::from_fn(|u| {
        std::array::from_fn(|y| {
            std::array::from_fn(|a| {
                std::array::from_fn(|b| {
                    let mut numerator = 0;
                    for i in 0..2 {
                        for j in 0..2 {
                            let left = I[i][j] + (1 - 2 * a as i64) * CREW[u][i][j];
                            let right = 5 * I[i][j] + (1 - 2 * b as i64) * bob_times_five[y][i][j];
                            numerator += left * right;
                        }
                    }
                    assert_eq!(numerator % 2, 0);
                    numerator / 2
                })
            })
        })
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Policy {
    Communicate,
    Quantum,
}
use Policy::{Communicate, Quantum};

// Both y rows are issued. x is the authenticated source bit, u is the
// entered knob setting. A receiver always scores against the source bit.
fn wins(p: &BipartiteBox, x: usize, u: usize, crew: Policy, bob: Policy) -> i64 {
    let mut mass = 0;
    for y in 0..2 {
        for a in 0..2 {
            for b in 0..2 {
                let local = match crew {
                    Communicate => 0,
                    Quantum => a,
                };
                let remote = match bob {
                    Communicate => x * y,
                    Quantum => b,
                };
                if (local ^ remote) == x * y {
                    mass += p[u][y][a][b];
                }
            }
        }
    }
    mass
}

#[test]
fn born_cells_branch_policies_and_optimal_local_comparison() {
    let p = born_table();
    assert_eq!(
        p,
        [
            [[[8, 2], [2, 8]], [[8, 2], [2, 8]]],
            [[[9, 1], [1, 9]], [[1, 9], [9, 1]]]
        ]
    );
    assert_eq!(is_valid_box(&p), Some(20));
    assert!(satisfies_no_signalling(&p));
    assert_eq!(chsh_num(&p), 56);
    for x in 0..2 {
        assert_eq!(wins(&p, x, x, Communicate, Communicate), 40);
        assert_eq!(wins(&p, x, x, Quantum, Quantum), [32, 36][x]);
        assert_eq!(wins(&p, x, x, Communicate, Quantum), 20);
        assert_eq!(wins(&p, x, x, Quantum, Communicate), 20);
    }
    let best = (0..16)
        .map(|s| {
            let local = deterministic_local_box(s);
            wins(&local, 0, 0, Quantum, Quantum) + wins(&local, 1, 1, Quantum, Quantum)
        })
        .max();
    assert_eq!(best, Some(3)); // unit rows, four trials
}

#[test]
fn interpretation_maps_error_budget_and_consistent_relabelling() {
    let p = born_table();
    for (map, expected) in [([0, 1], 68), ([1, 0], 40), ([0, 0], 52), ([1, 1], 56)] {
        let total: i64 = (0..2).map(|x| wins(&p, x, map[x], Quantum, Quantum)).sum();
        assert_eq!(total, expected);
    }
    // The renamed instrument selects its row by the transmitted label.
    // The interlock decodes that label before applying the mission rule.
    let renamed = [p[1], p[0]];
    for x in 0..2 {
        let label = 1 - x;
        assert_eq!(renamed[label], p[x]);
        assert_eq!(
            wins(&renamed, 1 - label, label, Quantum, Quantum),
            wins(&p, x, x, Quantum, Quantum)
        );
        assert_eq!(wins(&renamed, label, label, Quantum, Quantum), 20);
    }
    for d in 1..=14 {
        for e0 in 0..=d {
            for e1 in 0..=d {
                let mut total = 0;
                for (x, errors) in [e0, e1].into_iter().enumerate() {
                    total += (d - errors) * wins(&p, x, x, Quantum, Quantum)
                        + errors * wins(&p, x, 1 - x, Quantum, Quantum);
                }
                assert_eq!(total, 4 * (17 * d - 3 * e0 - 4 * e1));
                assert_eq!(total.cmp(&(60 * d)), (2 * d).cmp(&(3 * e0 + 4 * e1)));
            }
        }
    }
}

#[test]
fn conditional_thresholds_ties_and_choice_before_the_cue() {
    let p = born_table();
    for d in 1..=36 {
        for k in 0..=d {
            let gain: Vec<_> = (0..2)
                .map(|x| {
                    let value = |crew| {
                        k * wins(&p, x, x, crew, Communicate)
                            + (d - k) * wins(&p, x, x, crew, Quantum)
                    };
                    value(Quantum) - value(Communicate)
                })
                .collect();
            assert_eq!(gain[0].signum(), (3 * d - 8 * k).signum());
            assert_eq!(gain[1].signum(), (4 * d - 9 * k).signum());
            assert_eq!((gain[0] + gain[1]).signum(), (7 * d - 17 * k).signum());
            if k == 2 && d == 5 {
                assert_eq!(gain, [-4, 8]);
            } // denominator 200
        }
    }
}

#[test]
fn binary_measurements_attain_the_support_bound_on_a_rational_grid() {
    // m0, mx, my, mz have denominator 5. Include off-axis Hermitian
    // contractions. Bob's X/Z axes have no y component.
    let scale: i64 = 5;
    for (k, d) in [(0, 1), (1, 1), (3, 8), (4, 9), (2, 5)] {
        for x in 0..2 {
            let mut best = i64::MIN;
            for bias in -scale..=scale {
                for mx in -scale..=scale {
                    for my in -scale..=scale {
                        for mz in -scale..=scale {
                            if mx * mx + my * my + mz * mz > (scale - bias.abs()).pow(2) {
                                continue;
                            }
                            let e0 = 3 * mz + 4 * mx;
                            let e1 = 3 * mz - 4 * mx;
                            let quantum = if x == 0 { e0 + e1 } else { e0 - e1 };
                            best = best.max(10 * k * bias + (d - k) * quantum);
                        }
                    }
                }
            }
            assert_eq!(best, 2 * scale * (5 * k).max([3, 4][x] * (d - k)));
        }
    }
}

const T0: f64 = 10_000.0;
const C_LIGHT: f64 = 299_792_458.0;
const CAMERA: f64 = 100.0;
const CREW_RADIUS: f64 = 200.0;
const BOB_RADIUS: f64 = 400.0;

fn lapse(r: f64) -> f64 {
    (1.0 - 1.0 / r).sqrt()
}
fn flight(from: f64, to: f64) -> f64 {
    let lo = from.min(to);
    let hi = from.max(to);
    hi - lo + ((hi - 1.0) / (lo - 1.0)).ln()
}
fn near(actual: f64, expected: f64, tolerance: f64) {
    assert!(
        (actual - expected).abs() < tolerance,
        "{actual} vs {expected}, allowed {tolerance}"
    );
}

// All event times use the same coordinate scale. A missing Option denotes
// an input unavailable to that reader, or a separate undelivered gate record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MissingLocalInput {
    CrewCue,
    BobSetting,
}

fn available_by(arrival: Option<f64>, deadline: f64) -> bool {
    arrival.is_some_and(|t| t <= deadline)
}
#[derive(Clone, Copy)]
struct InterlockSchedule {
    x_available_at_crew: Option<f64>,
    crew_choice: f64,
    x_available_at_bob: Option<f64>,
    y_available_at_bob: Option<f64>,
    x_recorded_at_gate: Option<f64>,
    y_recorded_at_gate: Option<f64>,
    cutoff: f64,
    bob_latch: f64,
    crew_packet: Option<f64>,
    gate: f64,
}

impl InterlockSchedule {
    fn curved() -> Self {
        Self {
            x_available_at_crew: Some(flight(CAMERA, CREW_RADIUS)),
            crew_choice: 101.0,
            x_available_at_bob: Some(flight(CAMERA, BOB_RADIUS)),
            y_available_at_bob: Some(300.5),
            x_recorded_at_gate: Some(flight(CAMERA, BOB_RADIUS)),
            y_recorded_at_gate: Some(300.5),
            cutoff: 300.5,
            bob_latch: 300.51,
            crew_packet: Some(101.0 + flight(CREW_RADIUS, BOB_RADIUS)),
            gate: 302.0,
        }
    }

    fn flat() -> Self {
        let cutoff = 300.5 * lapse(BOB_RADIUS);
        Self {
            x_available_at_crew: Some(CREW_RADIUS - CAMERA),
            crew_choice: 101.0 * lapse(CREW_RADIUS),
            x_available_at_bob: Some(BOB_RADIUS - CAMERA),
            y_available_at_bob: Some(cutoff),
            x_recorded_at_gate: Some(BOB_RADIUS - CAMERA),
            y_recorded_at_gate: Some(cutoff),
            cutoff,
            bob_latch: 300.51 * lapse(BOB_RADIUS),
            crew_packet: Some(101.0 * lapse(CREW_RADIUS) + (BOB_RADIUS - CREW_RADIUS)),
            gate: 302.0 * lapse(BOB_RADIUS),
        }
    }

    // The measurement on the crew's qubit uses x. A previously fixed zero
    // command can be sent without it. Both of Bob's procedures use y at cutoff.
    fn procedure(self, crew: Policy) -> Result<Policy, MissingLocalInput> {
        if crew == Quantum && !available_by(self.x_available_at_crew, self.crew_choice) {
            return Err(MissingLocalInput::CrewCue);
        }
        if !available_by(self.y_available_at_bob, self.cutoff) {
            return Err(MissingLocalInput::BobSetting);
        }
        Ok(if available_by(self.x_available_at_bob, self.cutoff) {
            Communicate
        } else {
            Quantum
        })
    }

    // Enumerate every issued row and every possible pair of measured bits.
    // authorize returns the actual latched commands, including refusals and overrides.
    fn score(
        self,
        crew: Policy,
        authorize: impl Fn(usize, usize) -> (Option<usize>, Option<usize>),
    ) -> (i64, i64) {
        assert!(self.cutoff <= self.bob_latch);
        let branch = self.procedure(crew);
        let inputs_present = available_by(self.x_recorded_at_gate, self.gate)
            && available_by(self.y_recorded_at_gate, self.gate);
        let commands_delivered = self
            .crew_packet
            .is_some_and(|t| self.crew_choice <= t && t <= self.gate)
            && self.bob_latch <= self.gate;
        let mut won = 0;
        let mut issued = 0;
        for (x, rows) in born_table().iter().enumerate() {
            for (y, outcomes) in rows.iter().enumerate() {
                for (a, bob_outcomes) in outcomes.iter().enumerate() {
                    for (b, &weight) in bob_outcomes.iter().enumerate() {
                        issued += weight;
                        let Ok(bob) = branch else { continue };
                        let left = match crew {
                            Communicate => 0,
                            Quantum => a,
                        };
                        let right = if bob == Communicate { x * y } else { b };
                        let commands = authorize(left, right);
                        if let (Some(left), Some(right)) = commands {
                            if inputs_present && commands_delivered && (left ^ right) == x * y {
                                won += weight;
                            }
                        }
                    }
                }
            }
        }
        (won, issued)
    }
}

fn commit_both(a: usize, b: usize) -> (Option<usize>, Option<usize>) {
    (Some(a), Some(b))
}

#[test]
fn source_creation_full_windows_flat_deadlines_and_future_gate() {
    let cl = flight(CAMERA, CREW_RADIUS);
    let lr = flight(CREW_RADIUS, BOB_RADIUS);
    let cr = flight(CAMERA, BOB_RADIUS);
    near(cl + lr, cr, 1e-12);
    assert!(cl < 101.0 && 300.51 - cl < lr && 300.51 < cr);
    near((101.0 - cl) * lapse(CREW_RADIUS) * T0, 3010.595423, 1e-6);
    near(0.01 * lapse(BOB_RADIUS) * T0, 99.874922, 1e-6);
    near((cr - 300.51) * T0 * lapse(BOB_RADIUS), 8827.360734, 1e-6);
    assert!(101.0 + cl < 300.5 && 2.0 * cl + cr > 300.51);
    assert!(cr < 302.0 && 101.0 + lr < 302.0);
    assert!(101.0 + lr > 301.5); // earlier gate lacks the sealed crew action

    // Preserve programmed proper-clock deadlines in the flat geometry.
    let flat_crew = lapse(CREW_RADIUS) * 101.0;
    let flat_cutoff = lapse(BOB_RADIUS) * 300.5;
    near((flat_cutoff - 300.0) * T0, 1241.399405, 1e-6);
    assert!(100.0 < flat_crew && 300.0 < flat_cutoff);
    let curved = InterlockSchedule::curved();
    let flat = InterlockSchedule::flat();
    assert_eq!(curved.score(Quantum, commit_both), (68, 80));
    assert_eq!(curved.score(Communicate, commit_both), (40, 80));
    assert_eq!(flat.score(Communicate, commit_both), (80, 80));
    let precursor = InterlockSchedule {
        x_available_at_bob: Some(cr - 1.0),
        x_recorded_at_gate: Some(cr - 1.0),
        ..curved
    };
    assert_eq!(precursor.score(Communicate, commit_both), (80, 80));
    let later_program = InterlockSchedule {
        cutoff: 301.5,
        y_available_at_bob: Some(301.5),
        y_recorded_at_gate: Some(301.5),
        bob_latch: 301.51,
        ..curved
    };
    assert_eq!(later_program.score(Communicate, commit_both), (80, 80));
}

#[test]
fn all_issued_trials_require_both_inputs_and_latched_commands() {
    let s = InterlockSchedule::curved();
    let before_crew_arrives = InterlockSchedule { gate: 301.5, ..s };
    assert_eq!(before_crew_arrives.score(Quantum, commit_both), (0, 80));
    for lost in [
        InterlockSchedule {
            x_recorded_at_gate: None,
            ..s
        },
        InterlockSchedule {
            x_recorded_at_gate: Some(s.gate + 0.01),
            ..s
        },
        InterlockSchedule {
            y_recorded_at_gate: None,
            ..s
        },
        InterlockSchedule {
            crew_packet: None,
            ..s
        },
        InterlockSchedule {
            bob_latch: s.gate + 0.01,
            ..s
        },
    ] {
        assert_eq!(lost.score(Quantum, commit_both), (0, 80));
    }
    // An arrival exactly at the cutoff is usable. A later one cannot
    // change Bob's choice, even if authenticated before his command latches.
    for (arrival, successes) in [(s.cutoff, 80), (s.cutoff + 0.005, 40), (s.gate, 40)] {
        let delayed = InterlockSchedule {
            x_available_at_bob: Some(arrival),
            x_recorded_at_gate: Some(arrival),
            ..s
        };
        assert_eq!(delayed.score(Communicate, commit_both), (successes, 80));
    }
    let just_arrived = InterlockSchedule {
        crew_packet: Some(s.gate),
        ..s
    };
    assert_eq!(just_arrived.score(Quantum, commit_both), (68, 80));
    assert_eq!(
        s.score(Quantum, |a, b| ((a == 0).then_some(a), Some(b))),
        (34, 80)
    );
    assert_eq!(s.score(Quantum, |a, _| (Some(a), None)), (0, 80));
    assert_eq!(s.score(Quantum, |a, b| (Some(1 - a), Some(b))), (12, 80));
}

#[test]
fn local_input_availability_and_gate_delivery_are_separate() {
    let s = InterlockSchedule::curved();
    let boundary = InterlockSchedule {
        x_available_at_crew: Some(s.crew_choice),
        y_available_at_bob: Some(s.cutoff),
        x_recorded_at_gate: Some(s.gate),
        y_recorded_at_gate: Some(s.gate),
        ..s
    };
    assert_eq!(boundary.procedure(Quantum), Ok(Quantum));
    assert_eq!(boundary.score(Quantum, commit_both), (68, 80));

    for arrival in [None, Some(s.cutoff + 0.005), Some(s.bob_latch + 0.01)] {
        let unavailable = InterlockSchedule {
            y_available_at_bob: arrival,
            ..boundary
        };
        for crew in [Quantum, Communicate] {
            assert_eq!(
                unavailable.procedure(crew),
                Err(MissingLocalInput::BobSetting)
            );
            assert_eq!(
                unavailable.score(crew, |_, _| panic!("unavailable y used")),
                (0, 80)
            );
        }
    }
    let missed_crew_cue = InterlockSchedule {
        x_available_at_crew: Some(s.crew_choice + 0.01),
        ..boundary
    };
    assert_eq!(
        missed_crew_cue.procedure(Quantum),
        Err(MissingLocalInput::CrewCue)
    );
    assert_eq!(
        missed_crew_cue.score(Quantum, |_, _| panic!("unavailable x used")),
        (0, 80)
    );
    assert_eq!(missed_crew_cue.score(Communicate, commit_both), (40, 80));

    let early = InterlockSchedule {
        x_available_at_bob: Some(s.cutoff),
        ..boundary
    };
    assert_eq!(early.score(Communicate, commit_both), (80, 80));
    for missing in [
        InterlockSchedule {
            x_recorded_at_gate: None,
            ..early
        },
        InterlockSchedule {
            y_recorded_at_gate: Some(s.gate + 0.01),
            ..early
        },
    ] {
        assert_eq!(missing.procedure(Communicate), Ok(Communicate));
        assert_eq!(missing.score(Communicate, commit_both), (0, 80));
    }
}

#[test]
fn station_support_optical_codes_recording_and_extreme_case() {
    for (r, expected_a, tide) in [
        (CAMERA, 1.506514, 2.0e-14),
        (CREW_RADIUS, 0.375681, 2.5e-15),
        (BOB_RADIUS, 0.093802, 3.125e-16),
    ] {
        near(C_LIGHT / (2.0 * T0 * r * r * lapse(r)), expected_a, 1e-6);
        near(2.0 / (r.powi(3) * T0 * T0), tide, 1e-28);
    }
    let duration = 101.0 - flight(CAMERA, CREW_RADIUS);
    near(duration * T0 * lapse(CAMERA), 3003.021586, 1e-6);
    let factor = lapse(CREW_RADIUS) / lapse(CAMERA);
    near(530.0 * factor, 531.336698, 1e-6);
    near(650.0 * factor, 651.639347, 1e-6);
    assert!(530.0 * factor < 590.0 && 590.0 < 650.0 * factor);
    let f = |r: f64| (r * (r - 1.0)).sqrt() + (r.sqrt() + (r - 1.0).sqrt()).ln();
    near(f(CREW_RADIUS) - f(CAMERA), 100.348460389, 1e-8);
    near(f(CAMERA) - f(1.0), 102.491966557, 1e-8);
    let year = 31_557_600;
    let ratio = 40 * year / (2 * 3600);
    assert_eq!(ratio, 175320);
    assert_eq!(40 * year / 60, 21_038_400);
    assert_eq!(ratio / 60, 2922);
    let bound_m = C_LIGHT.powi(2) * f64::from(ratio).ln() / 10.0;
    near(bound_m / (C_LIGHT * f64::from(year)), 11.47046831, 1e-8);
}

// Outward radial flight in hundredths of T0. Integrate 1/t with a midpoint
// lower bound and two trapezoids above, rounding the interval outwards.
fn flight_centitick_bounds(from: i64, to: i64) -> (i64, i64) {
    let (lo, hi) = (from - 1, to - 1);
    let mid = (lo + hi) / 2;
    let base = 100 * (to - from);
    let lower = 200 * (hi - lo) / (hi + lo);
    let num = (mid - lo) * (lo + mid) * hi + (hi - mid) * (mid + hi) * lo;
    let den = 2 * lo * mid * hi;
    (base + lower, base + (100 * num + den - 1) / den)
}

#[test]
fn exact_clock_offsets_calibration_and_packet_retractions() {
    let cl = flight_centitick_bounds(100, 200);
    let lr = flight_centitick_bounds(200, 400);
    let source = (cl.0 + lr.0, cl.1 + lr.1);
    let command = (10100 + lr.0, 10100 + lr.1);
    for (offset, early) in [(0, false), (100, true)] {
        let cutoff = 30050 + offset;
        let latch = cutoff + 1;
        let pulse = (-10200 + offset + lr.0, -10200 + offset + lr.1);
        assert!(pulse.1 < cl.0 && cl.1 < 10100);
        if early {
            assert!(pulse.0 > 9900 && source.1 < cutoff);
        } else {
            assert!(pulse.1 < 9900 && source.0 > latch);
        }
        assert!(command.0 > latch);
    }
}

#[test]
fn cue_conditional_minimax_and_rejection_risks() {
    let p = born_table();
    for (x, zero, den, win, total, risk_den) in [(0, 3, 8, 11, 16, 5), (1, 4, 9, 13, 18, 10)] {
        for bob in [Communicate, Quantum] {
            let mix = zero * wins(&p, x, x, Communicate, bob)
                + (den - zero) * wins(&p, x, x, Quantum, bob);
            assert_eq!(mix * total, win * 40 * den);
        }
        for a in 0..2 {
            let mut observed = 0;
            let mut rejected = 0;
            for y in 0..2 {
                for b in 0..2 {
                    let cell = p[x][y][a][b];
                    observed += cell;
                    if (a ^ b) != x * y {
                        rejected += cell;
                    }
                }
            }
            assert_eq!(observed, 20);
            assert_eq!(rejected * risk_den, observed);
        }
    }
    // Before a uniform cue, the same hidden clock offset applies to both rows.
    for bob in [Communicate, Quantum] {
        let mass: i64 = [7, 0]
            .into_iter()
            .enumerate()
            .map(|(x, zero)| {
                zero * wins(&p, x, x, Communicate, bob) + (8 - zero) * wins(&p, x, x, Quantum, bob)
            })
            .sum();
        assert_eq!(mass * 32, 23 * 80 * 8);
    }
}

// The eight policy bits are two crew outputs, two late Bob outputs,
// and four early Bob outputs. A crew rule sees x on both branches.
#[test]
fn pre_cue_minimax_changes_with_the_branch_map() {
    let table = born_table();
    // A denominator of 72 represents 7/8, 3/8 and 4/9 simultaneously.
    let total = 2 * 40 * 72;
    for (branches, numerator, denominator) in [
        ([Communicate, Communicate], 23, 32),
        ([Quantum, Quantum], 23, 32),
        ([Communicate, Quantum], 147, 160),
        ([Quantum, Communicate], 83, 160),
    ] {
        let mass = |bias: [i64; 2]| -> i64 {
            (0..2)
                .map(|x| {
                    bias[x] * wins(&table, x, x, Communicate, branches[x])
                        + (72 - bias[x]) * wins(&table, x, x, Quantum, branches[x])
                })
                .sum()
        };
        assert_eq!(mass([63, 0]) * denominator, total * numerator);
        assert_eq!(mass([27, 32]) * 288, total * 203);
    }
}

fn best_classical_flag_mass(early: [i64; 2], den: i64) -> i64 {
    (0_u16..256)
        .map(|policy| {
            let bit = |i: usize| usize::from((policy >> i) & 1);
            let mut score = 0;
            for (x, e) in early.into_iter().enumerate() {
                for y in 0..2 {
                    let want = bit(x) ^ (x * y);
                    if bit(2 + y) == want {
                        score += den - e;
                    }
                    if bit(4 + 2 * x + y) == want {
                        score += e;
                    }
                }
            }
            score
        })
        .max()
        .unwrap()
}

// Denominator 80 * flag_den * vis_den. All four inputs and both flags
// are scored against the source bit. The white-noise cell weighs 5/20.
fn fixed_flag_mass(
    p: &BipartiteBox,
    early: [i64; 2],
    flag_den: i64,
    visibility: i64,
    vis_den: i64,
) -> i64 {
    let mut score = 0;
    for (x, e) in early.into_iter().enumerate() {
        for y in 0..2 {
            for a in 0..2 {
                for b in 0..2 {
                    let cell = visibility * p[x][y][a][b] + (vis_den - visibility) * 5;
                    if (a ^ b) == x * y {
                        score += (flag_den - e) * cell;
                    }
                    if a == 0 {
                        score += e * cell;
                    }
                }
            }
        }
    }
    score
}

#[test]
fn independent_arrival_visibility_grid_uses_the_same_classical_information() {
    let p = born_table();
    // Five arrival fractions, five visibilities. Includes both pure-state
    // boundary alpha=1/6 and late-only boundary v=5/7.
    for (a, d) in [(0, 1), (1, 6), (1, 2), (5, 6), (1, 1)] {
        let classical = best_classical_flag_mass([a; 2], d);
        assert_eq!(classical, 3 * d + a);
        for (v, h) in [(0, 1), (1, 2), (5, 7), (3, 4), (1, 1)] {
            let fixed = fixed_flag_mass(&p, [a; 2], d, v, h);
            assert_eq!(fixed, 40 * d * h + 28 * v * (d - a));
            assert_eq!(
                fixed.cmp(&(20 * h * classical)),
                (7 * v * (d - a)).cmp(&(5 * h * (d + a)))
            );
        }
    }
}

#[test]
fn input_dependent_arrival_and_amended_same_basis_control() {
    let p = born_table();
    assert_eq!(best_classical_flag_mass([1, 3], 4), 15); // denominator 16
    assert_eq!(fixed_flag_mass(&p, [1, 3], 4, 1, 1), 212); // 212/320 = 53/80
    let scaled_crew = CREW.map(|basis| basis.map(|row| row.map(|v| 5 * v)));
    let same_basis = born_table_with_bob(&scaled_crew);
    let mut early_wins = 0;
    for x in 0..2 {
        assert_eq!(same_basis[x][x], [[10, 0], [0, 10]]);
        for y in 0..2 {
            for a in 0..2 {
                for b_prime in 0..2 {
                    let b = b_prime ^ (x * y);
                    if (a ^ b) == x * y {
                        early_wins += same_basis[x][x][a][b_prime];
                    }
                }
            }
        }
    }
    let late_wins: i64 = (0..2).map(|x| wins(&p, x, x, Quantum, Quantum)).sum();
    for a in 0..=6 {
        let amended = (6 - a) * late_wins + a * early_wins;
        assert_eq!(amended, 4 * (17 * 6 + 3 * a));
        assert_eq!(
            amended - 20 * best_classical_flag_mass([a; 2], 6),
            8 * (6 - a)
        );
    }
}

#[test]
fn transverse_common_boost_fits_all_directed_clock_transfers_numerically() {
    let n_lapse = [CAMERA, CREW_RADIUS, BOB_RADIUS].map(lapse);
    let s = [0.0, flight(CAMERA, CREW_RADIUS), flight(CAMERA, BOB_RADIUS)];
    let direction = |k: f64, i: usize| {
        let rapidity = k * s[i];
        (1.0 - n_lapse[0] / n_lapse[i] + 2.0 * (rapidity / 2.0).sinh().powi(2)) / rapidity.sinh()
    };
    let residual = |k| direction(k, 1) - direction(k, 2);
    let (mut lo, mut hi) = (0.0003, 0.0004);
    assert!(residual(lo) > 0.0 && residual(hi) < 0.0);
    for _ in 0..60 {
        let mid = (lo + hi) / 2.0;
        if residual(mid) > 0.0 {
            lo = mid
        } else {
            hi = mid
        }
    }
    let k = (lo + hi) / 2.0;
    let n = direction(k, 1);
    near(k, 0.0003532410311633, 1e-15);
    near(n, 0.08849322186, 1e-11);
    let rho = n_lapse.map(|v| v / k);
    let transverse: [f64; 3] =
        std::array::from_fn(|i| rho[i] * (k * s[i]).sinh() * (1.0 - n * n).sqrt());
    for i in 0..3 {
        for j in 0..3 {
            if i == j {
                continue;
            }
            let distance = (rho[i] - rho[j]).hypot(transverse[i] - transverse[j]);
            let flat_delay = 2.0 / k * (distance / (2.0 * (rho[i] * rho[j]).sqrt())).asinh();
            near(flat_delay, (s[j] - s[i]).abs(), 1e-10);
            near(rho[i] / rho[j], n_lapse[i] / n_lapse[j], 1e-13);
            for u in [-102.0 * T0, 0.0, 101.0 * T0] {
                let flat_reading = rho[j] / rho[i] * u + T0 * k * rho[j] * flat_delay;
                let curved_reading =
                    n_lapse[j] / n_lapse[i] * u + T0 * n_lapse[j] * (s[j] - s[i]).abs();
                near(flat_reading, curved_reading, 1e-7);
            }
        }
    }
    near(C_LIGHT / (T0 * rho[1]), 10.61647414, 1e-7);
}

#[test]
fn local_acceleration_margin_has_an_exact_conservative_readout_certificate() {
    // ln(199/198) > 1/199, d_CL < 101, and 997/1000 < N_L < 1.
    let c = 299_792_458_i64;
    assert!(flight_centitick_bounds(100, 200).1 < 10100);
    assert!(997_i64.pow(2) * 200 < 199 * 1000_i64.pow(2));
    let boost_den = 10_000 * 2 * 199 * 101;
    let schwarz_den = 10_000 * 2 * 200_i64.pow(2) * 997;
    assert!(100 * c > 74 * boost_den);
    assert!(1_000_000 * c < 376 * schwarz_den);
    // These strict rational bounds put all readings with +/- 0.18 on
    // opposite sides of 0.56, including either limit of the error budget.
    let threshold_milli = 560;
    let error_milli = 180;
    assert!(376 + error_milli < threshold_milli);
    assert!(740 - error_milli >= threshold_milli);
    let flat_min = C_LIGHT / (T0 * lapse(CREW_RADIUS)) * (lapse(CREW_RADIUS) / lapse(CAMERA)).ln()
        / flight(CAMERA, CREW_RADIUS);
    let schwarz = C_LIGHT / (2.0 * T0 * CREW_RADIUS.powi(2) * lapse(CREW_RADIUS));
    near(flat_min, 0.7517924009, 1e-9);
    near((flat_min - schwarz) / 2.0, 0.1880557246, 1e-9);
}
