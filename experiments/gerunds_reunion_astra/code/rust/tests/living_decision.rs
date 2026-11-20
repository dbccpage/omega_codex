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
    std::array::from_fn(|u| {
        std::array::from_fn(|y| {
            std::array::from_fn(|a| {
                std::array::from_fn(|b| {
                    let mut numerator = 0;
                    for i in 0..2 {
                        for j in 0..2 {
                            let left = I[i][j] + (1 - 2 * a as i64) * CREW[u][i][j];
                            let right = 5 * I[i][j] + (1 - 2 * b as i64) * BOB_TIMES_FIVE[y][i][j];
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

#[derive(Clone, Copy)]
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

// All times are read at Bob's station in the schedule's coordinate units.
// A None arrival represents a record that never reaches the interlock.
#[derive(Clone, Copy)]
struct InterlockSchedule {
    authenticated_x: Option<f64>,
    recorded_y: Option<f64>,
    cutoff: f64,
    bob_latch: f64,
    crew_packet: Option<f64>,
    gate: f64,
}

impl InterlockSchedule {
    fn curved() -> Self {
        Self {
            authenticated_x: Some(flight(CAMERA, BOB_RADIUS)),
            recorded_y: Some(300.5),
            cutoff: 300.5,
            bob_latch: 300.51,
            crew_packet: Some(101.0 + flight(CREW_RADIUS, BOB_RADIUS)),
            gate: 302.0,
        }
    }

    fn flat() -> Self {
        let cutoff = 300.5 * lapse(BOB_RADIUS);
        Self {
            authenticated_x: Some(BOB_RADIUS - CAMERA),
            recorded_y: Some(cutoff),
            cutoff,
            bob_latch: 300.51 * lapse(BOB_RADIUS),
            crew_packet: Some(101.0 * lapse(CREW_RADIUS) + (BOB_RADIUS - CREW_RADIUS)),
            gate: 302.0 * lapse(BOB_RADIUS),
        }
    }

    // Enumerate every issued row and every possible pair of measured bits.
    // authorize returns the actual latched commands, including refusals and overrides.
    fn score(
        self,
        crew: Policy,
        authorize: impl Fn(usize, usize) -> (Option<usize>, Option<usize>),
    ) -> (i64, i64) {
        assert!(self.cutoff <= self.bob_latch);
        let by_cutoff = self.authenticated_x.is_some_and(|t| t <= self.cutoff);
        let by_gate = |arrival: Option<f64>| arrival.is_some_and(|t| t <= self.gate);
        let inputs_present = by_gate(self.authenticated_x) && by_gate(self.recorded_y);
        let commands_delivered = by_gate(self.crew_packet) && self.bob_latch <= self.gate;
        let mut won = 0;
        let mut issued = 0;
        for (x, rows) in born_table().iter().enumerate() {
            for (y, outcomes) in rows.iter().enumerate() {
                for (a, bob_outcomes) in outcomes.iter().enumerate() {
                    for (b, &weight) in bob_outcomes.iter().enumerate() {
                        let left = match crew {
                            Communicate => 0,
                            Quantum => a,
                        };
                        let right = if by_cutoff { x * y } else { b };
                        let commands = authorize(left, right);
                        issued += weight;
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
        authenticated_x: Some(cr - 1.0),
        ..curved
    };
    assert_eq!(precursor.score(Communicate, commit_both), (80, 80));
    let later_program = InterlockSchedule {
        cutoff: 301.5,
        recorded_y: Some(301.5),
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
            authenticated_x: None,
            ..s
        },
        InterlockSchedule {
            authenticated_x: Some(s.gate + 0.01),
            ..s
        },
        InterlockSchedule {
            recorded_y: None,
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
            authenticated_x: Some(arrival),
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
