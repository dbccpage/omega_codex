//! Independent checks for the paper 001 contextual-prediction node.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M02 node id leaves the allowed bands.

#[path = "cw_common/harness.rs"]
mod harness;

fn hh(prev: u32, payload: u32) -> u32 {
    2 * prev + payload + 1
}

fn envelope_one(initial: u32, eta: u32, k: u32) -> u32 {
    initial + k * eta
}

fn gate(proposer: u32, evaluator: u32, authorizer: u32, prose: bool, root: Option<u32>) -> bool {
    proposer != authorizer
        && evaluator != authorizer
        && proposer != evaluator
        && !prose
        && match root {
            None => false,
            Some(r) => r == 4 && r != proposer && r != evaluator,
        }
}

#[test]
fn paper001_fixtures_recompute() {
    assert_eq!(hh(0, 5), 6);
    assert_eq!(hh(6, 7), 20);
    assert_eq!(envelope_one(2, 3, 4), 14);
    assert_eq!(envelope_one(2, 3, 5), 17);
    assert!(envelope_one(2, 3, 4) <= 14);
    assert!(envelope_one(2, 3, 5) > 14);
    let same_report = (false, false);
    let other = (false, true);
    assert_eq!(same_report.0, other.0);
    assert_ne!(same_report.1, other.1);
    assert!(gate(1, 2, 3, false, Some(4)));
    assert!(!gate(1, 2, 1, false, Some(4)));
    assert_eq!((5 - 2) * 4, 12);
}

#[test]
fn paper001_axioms_and_node_ids() {
    harness::check_module(
        "fm/lean/CognitiveWarfare/Paper001Contextual.lean",
        "CognitiveWarfare.Paper001Contextual",
        "Paper001Contextual",
        33,
        "CW-M02-",
        &[
            "DER-10509", "DER-10510", "DER-10511", "DER-10512", "OWE-8003", "OWE-8004", "OWE-8005",
        ],
    );
}

