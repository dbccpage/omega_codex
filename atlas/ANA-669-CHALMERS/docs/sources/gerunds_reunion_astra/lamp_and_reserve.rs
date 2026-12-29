//! Finite controls for the ship's lamp. Ship-clock times are whole ticks.
use Action::{Conserve, Proceed};
use Color::{Green, Red};
use Wiring::{Disconnected, Inverted, Ordinary};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Color {
    Red,
    Green,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wiring {
    Ordinary,
    Inverted,
    Disconnected,
}

impl Wiring {
    fn interpret(self, seen: Color) -> Option<bool> {
        match self {
            Ordinary => Some(seen == Green),
            Inverted => Some(seen == Red),
            Disconnected => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Proceed,
    Conserve,
}

// Each intercepted pulse contributes its listed energy. Conversion is 1/2.
// The fixture uses only even total incident energies and small signed integers.
fn remaining(pulses: &[i32], action: Action) -> i32 {
    let incident: i32 = pulses.iter().sum();
    assert_eq!(incident % 2, 0);
    let operation = match action {
        Proceed => 3,
        Conserve => 0,
    };
    7 + incident / 2 - 3 - operation
}

#[derive(Clone, Copy)]
struct Notice {
    trial: u8,
    authenticated: bool,
    wiring: Wiring,
    issued: u16,
    transit: u16,
    // Time for B to relay the notice and A to inspect it.
    review: u16,
}

#[derive(Debug, PartialEq, Eq)]
struct Commitment {
    independent_names: [Color; 2],
    applied_wiring: Wiring,
    operation_preserves_reserve: Option<bool>,
    command: Action,
}

// The crew starts with the ordinary-code agreement. Neither the true wiring
// nor the energy ledger is an input. Both readers have to finish by the latch.
fn commit(trial: u8, names: [Color; 2], notice: Option<Notice>, latch: u16) -> Commitment {
    let wiring = notice
        .filter(|n| {
            n.trial == trial
                && n.authenticated
                && u32::from(n.issued) + u32::from(n.transit) + u32::from(n.review)
                    <= u32::from(latch)
        })
        .map_or(Ordinary, |n| n.wiring);
    let forecast = if names[0] == names[1] {
        wiring.interpret(names[0])
    } else {
        None
    };
    Commitment {
        independent_names: names,
        applied_wiring: wiring,
        operation_preserves_reserve: forecast,
        command: if forecast == Some(true) {
            Proceed
        } else {
            Conserve
        },
    }
}

fn maintenance(wiring: Wiring) -> Notice {
    Notice {
        trial: 7,
        authenticated: true,
        wiring,
        issued: 4,
        transit: 3,
        review: 2,
    }
}

#[test]
fn agreement_and_individual_accuracy_use_different_comparisons() {
    let reference = [Red, Green];
    for (a, b, agreements, a_correct, b_correct) in [
        ([Green, Green], [Green, Green], 2, 1, 1),
        ([Red, Green], [Red, Green], 2, 2, 2),
        ([Red, Green], [Green, Green], 1, 2, 1),
    ] {
        let matches = |left: [Color; 2], right: [Color; 2]| {
            left.iter().zip(right).filter(|(x, y)| **x == *y).count()
        };
        assert_eq!(matches(a, b), agreements);
        assert_eq!(matches(a, reference), a_correct);
        assert_eq!(matches(b, reference), b_correct);
    }
    assert_eq!(
        commit(7, [Red, Green], None, 10).operation_preserves_reserve,
        None
    );
}

#[test]
fn fixed_spectrum_control_pairs_only_matched_targets_and_changed_surrounds() {
    // Synthetic appearance matches for A and B. The numbers identify comparison
    // samples, allowing two matches that both people would still name "green".
    let conflicts = |(s1, c1, a1): ([u8; 3], u8, [u8; 2]), (s2, c2, a2): ([u8; 3], u8, [u8; 2])| {
        if s1 == s2 && c1 != c2 {
            Some([a1[0] != a2[0], a1[1] != a2[1]])
        } else {
            None
        }
    };
    let base = ([2, 8, 1], 0, [4, 4]);
    assert_eq!(conflicts(base, ([2, 8, 1], 1, [5, 4])), Some([true, false]));
    assert_eq!(
        conflicts(base, ([2, 8, 1], 1, [4, 4])),
        Some([false, false])
    );
    assert_eq!(conflicts(base, ([3, 8, 1], 1, [5, 4])), None);
    assert_eq!(conflicts(base, ([2, 8, 1], 0, [5, 4])), None);
}

#[test]
fn twenty_fair_independent_guesses_have_one_perfect_sequence() {
    let target = 0b1010_1010_1010_1010_1010_u32;
    let sequences = 1_u32 << 20;
    assert_eq!(sequences, 1_048_576);
    assert_eq!((0..sequences).filter(|guess| *guess == target).count(), 1);
}

#[test]
fn ordinary_and_inverted_wiring_preserve_the_same_reserve_predicate() {
    for (energy, wiring, displayed, forecast, command, balance) in [
        (6, Ordinary, Green, true, Proceed, 4),
        (4, Ordinary, Red, false, Conserve, 6),
        (6, Inverted, Red, true, Proceed, 4),
        (4, Inverted, Green, false, Conserve, 6),
    ] {
        let record = commit(7, [displayed; 2], Some(maintenance(wiring)), 10);
        assert_eq!(record.operation_preserves_reserve, Some(forecast));
        assert_eq!(forecast, remaining(&[energy], Proceed) >= 4);
        assert_eq!(record.command, command);
        assert_eq!(remaining(&[energy], record.command), balance);
    }
}

#[test]
fn disconnected_balanced_lamp_leaves_both_energy_states_at_each_color() {
    for seen in [Red, Green] {
        let mut inferred_from_color_alone = [0; 2];
        for energy in [4, 6] {
            let sufficient = remaining(&[energy], Proceed) >= 4;
            for (index, guess) in [false, true].into_iter().enumerate() {
                inferred_from_color_alone[index] += usize::from(guess == sufficient);
            }
            let record = commit(7, [seen; 2], Some(maintenance(Disconnected)), 10);
            assert_eq!(record.independent_names, [seen; 2]);
            assert_eq!(record.operation_preserves_reserve, None);
            assert_eq!(record.command, Conserve);
            assert!(remaining(&[energy], record.command) >= 4);
        }
        assert_eq!(inferred_from_color_alone, [1, 1]);
    }
}

#[test]
fn only_a_current_authenticated_correction_ready_by_the_latch_changes_the_action() {
    let notice = maintenance(Inverted);
    for (packet, latch, expected, balance) in [
        (None, 9, Proceed, 3),
        (Some(notice), 8, Proceed, 3), // B has it at 7. A finishes at 9.
        (Some(notice), 9, Conserve, 6),
        (Some(notice), 10, Conserve, 6),
        (
            Some(Notice {
                transit: 8,
                ..notice
            }),
            9,
            Proceed,
            3,
        ),
        (Some(Notice { trial: 6, ..notice }), 9, Proceed, 3),
        (
            Some(Notice {
                authenticated: false,
                ..notice
            }),
            9,
            Proceed,
            3,
        ),
    ] {
        let record = commit(7, [Green; 2], packet, latch);
        assert_eq!(record.independent_names, [Green; 2]);
        assert_eq!(
            record.operation_preserves_reserve,
            Some(expected == Proceed)
        );
        assert_eq!(record.command, expected);
        assert_eq!(remaining(&[4], record.command), balance);
    }
}

#[test]
fn aggregate_usable_energy_decides_even_at_the_reserve_boundary() {
    // Two identical click counts and different reserve outcomes.
    assert_eq!(remaining(&[2, 2], Proceed), 3);
    assert_eq!(remaining(&[2, 4], Proceed), 4);
    // Different click counts, same total energy and same decision boundary.
    assert_eq!(remaining(&[6], Proceed), remaining(&[2, 4], Proceed));
    assert_eq!(remaining(&[], Conserve), 4);
}

#[derive(Clone, Copy)]
enum StatedBasis {
    AppliedWiring,
    ClaimedIntercept(i32),
}

#[derive(Debug, PartialEq, Eq)]
struct ConsentReadout {
    forecast: Option<bool>,
    forecast_correct: bool,
    reason_correct: bool,
    endorsed: bool,
    sealed: Option<Action>,
    controller_success: bool,
}

// This separate agreement allows refusal. The physical ledger and true wiring
// are used for scoring only; the crew acts on the basis it actually stated.
fn assess_consent(
    report: &Commitment,
    basis: StatedBasis,
    endorsed: bool,
    actual_pulses: &[i32],
    actual_wiring: Wiring,
) -> ConsentReadout {
    let (forecast, premise_correct) = match basis {
        StatedBasis::AppliedWiring => (
            report.operation_preserves_reserve,
            report.applied_wiring == actual_wiring,
        ),
        StatedBasis::ClaimedIntercept(units) => (
            Some(remaining(&[units], Proceed) >= 4),
            units == actual_pulses.iter().sum::<i32>(),
        ),
    };
    let proposed = if forecast == Some(true) {
        Proceed
    } else {
        Conserve
    };
    let sealed = endorsed.then_some(proposed);
    let sufficient = remaining(actual_pulses, Proceed) >= 4;
    let required = if sufficient { Proceed } else { Conserve };
    let forecast_correct = forecast == Some(sufficient);
    ConsentReadout {
        forecast,
        forecast_correct,
        reason_correct: premise_correct && forecast_correct,
        endorsed,
        sealed,
        controller_success: sealed == Some(required),
    }
}

#[test]
fn a_correct_forecast_can_be_refused_and_a_success_can_have_a_false_premise() {
    let correction = maintenance(Inverted);
    let shared = commit(7, [Red; 2], Some(correction), 9);
    let authorized = assess_consent(&shared, StatedBasis::AppliedWiring, true, &[6], Inverted);
    let refused = assess_consent(&shared, StatedBasis::AppliedWiring, false, &[6], Inverted);
    assert_eq!(authorized.forecast, Some(true));
    assert_eq!(refused.forecast, authorized.forecast);
    assert!(authorized.forecast_correct && refused.forecast_correct);
    assert!(authorized.reason_correct && refused.reason_correct);
    assert!(authorized.endorsed && !refused.endorsed);
    assert_eq!(authorized.sealed, Some(Proceed));
    assert_eq!(refused.sealed, None);
    assert!(authorized.controller_success && !refused.controller_success);

    // Eight claimed units and six actual units both cover the operation.
    let false_premise = assess_consent(
        &shared,
        StatedBasis::ClaimedIntercept(8),
        true,
        &[6],
        Inverted,
    );
    assert_eq!(false_premise.sealed, authorized.sealed);
    assert!(false_premise.controller_success && false_premise.forecast_correct);
    assert!(!false_premise.reason_correct);
}
