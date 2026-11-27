//! Direct truth-table check of the finite Boolean model in ProjectionFactor.lean.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    chart: bool,
    leftover: bool,
}

fn retract(s: State) -> State {
    State {
        chart: s.chart,
        leftover: false,
    }
}

fn ambient_step(s: State) -> State {
    State {
        chart: s.chart,
        leftover: true,
    }
}

#[test]
fn all_boolean_states_have_idempotent_retraction_and_the_expected_hidden_step() {
    for chart in [false, true] {
        for leftover in [false, true] {
            let state = State { chart, leftover };
            assert_eq!(retract(retract(state)), retract(state));
            assert!(!retract(state).leftover);
            let next = ambient_step(state);
            assert!(next.leftover);
            if !leftover {
                assert_eq!(retract(next), state);
                assert_ne!(next, state);
            }
        }
    }
}
