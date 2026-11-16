//! Host-rule checks for C32–C34, including the out-of-model witness.
use omega_codex_kernels::lggr_recovery::batch01::host::{Decision, Space};

#[test]
fn c32_in_model_never_false_accepts_or_rejects() {
    for preds in 0u32..64 {
        for verdicts in 0u8..8 {
            let space = Space {
                predicted: (0..3)
                    .map(|h| (0..2).map(|c| ((preds >> (2 * h + c)) & 1) as u8).collect())
                    .collect(),
                verdict: (0..3).map(|h| (verdicts >> h) & 1 == 1).collect(),
            };
            for truth in 0..3 {
                for mask in 0u8..4 {
                    let obs: Vec<(usize, u8)> = (0..2)
                        .filter(|c| (mask >> c) & 1 == 1)
                        .map(|c| (c, space.predicted[truth][c]))
                        .collect();
                    let d = space.host_rule(&obs);
                    assert_ne!(d, Decision::ModelMismatch);
                    if d == Decision::Accept {
                        assert!(space.verdict[truth]);
                    }
                    if d == Decision::Reject {
                        assert!(!space.verdict[truth]);
                    }
                }
            }
        }
    }
}

#[test]
fn c33_out_of_model_false_accept() {
    let space = Space { predicted: vec![vec![1], vec![0]], verdict: vec![true, false] };
    // Observation 1 matches only hypothesis 0, which passes. The failing world is not a row.
    assert_eq!(space.host_rule(&[(0, 1)]), Decision::Accept);
    assert_eq!(space.alive(&[(0, 1)]), vec![0]);
    assert!(space.verdict[0]);
    assert!(!space.verdict[1]);
}

#[test]
fn c34_pairs_vanish_exactly_when_resolved() {
    for verdicts in 0u8..16 {
        for alive_mask in 1u8..16 {
            let space = Space {
                predicted: vec![vec![]; 4],
                verdict: (0..4).map(|h| (verdicts >> h) & 1 == 1).collect(),
            };
            let alive: Vec<usize> = (0..4).filter(|h| (alive_mask >> h) & 1 == 1).collect();
            let pass = alive.iter().filter(|h| space.verdict[**h]).count();
            let resolved = pass == 0 || pass == alive.len();
            assert_eq!(space.verdict_pairs(&alive) == 0, resolved);
        }
    }
    let empty = Space { predicted: vec![], verdict: vec![] };
    assert_eq!(empty.host_rule(&[]), Decision::ModelMismatch);
}

#[test]
fn mutated_observation_can_drop_the_true_hypothesis() {
    let space = Space {
        predicted: vec![vec![0, 1], vec![1, 1]],
        verdict: vec![false, true],
    };
    let faithful = [(0usize, 0u8)];
    assert_eq!(space.host_rule(&faithful), Decision::Reject);
    let corrupted = [(0usize, 1u8)];
    assert_eq!(space.host_rule(&corrupted), Decision::Accept);
}
