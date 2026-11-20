//! Exhaustive census for COMP-C5-SMALL-MACHINES-CHECKED: every two-state two-symbol TM0 machine
//! (9^4 = 6561 transition tables) runs 20 steps from the blank tape, or until it halts, with the
//! rewriting simulation checked in both directions at every step.
//! Replaces the removed Python census in code/python/tests/test_genesis_tm.py.
//! AuthorityEffect: None.
//!
//! Scope fence: 20 steps from the blank tape only; no halting claim for any machine.

use std::collections::BTreeMap;
use tfqm_wdp::genesis_tm::{run_both, Config, Dir, Machine, Stmt};

/// Halt, or one of 2 next states times {write 0, write 1, left, right}.
fn options() -> Vec<Option<(u32, Stmt)>> {
    let mut out = vec![None];
    for q in 0..2 {
        for s in [Stmt::Write(0), Stmt::Write(1), Stmt::Move(Dir::Left), Stmt::Move(Dir::Right)] {
            out.push(Some((q, s)));
        }
    }
    out
}

fn all_two_state_machines() -> Vec<Machine> {
    let opts = options();
    let keys = [(0, 0), (0, 1), (1, 0), (1, 1)];
    let mut out = Vec::new();
    for code in 0..opts.len().pow(4) {
        let mut delta = BTreeMap::new();
        let mut c = code;
        for key in keys {
            if let Some(t) = opts[c % opts.len()] {
                delta.insert(key, t);
            }
            c /= opts.len();
        }
        out.push(Machine { n_states: 2, n_symbols: 2, delta });
    }
    out
}

#[test]
fn all_6561_two_state_machines_simulate_for_20_steps() {
    let machines = all_two_state_machines();
    assert_eq!(machines.len(), 6561);
    let mut halted = 0;
    for m in &machines {
        if run_both(m, &Config::init(&[]), 20).expect("step simulation holds").is_some() {
            halted += 1;
        }
    }
    // A machine whose (0, 0) entry halts stops at once: 9^3 of them at least.
    assert!(halted >= 729, "halted = {halted}");
    assert!(halted < 6561);
}
