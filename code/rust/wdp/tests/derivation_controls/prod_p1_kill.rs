//! Companion Rust witness for PROD-P1-KILL (Evaluate P1 kill conditions on pilot arenas).

pub fn evaluate_p1_kill(state_count: usize, distinct_decisions: usize, loss_cert_verified: bool) -> (bool, bool, bool, bool) {
    let kill_size = state_count > 64;
    let kill_decisions = distinct_decisions < 3;
    let kill_loss = !loss_cert_verified;
    let any_kill = kill_size || kill_decisions || kill_loss;
    (kill_size, kill_decisions, kill_loss, any_kill)
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pilot_p1_kill_conditions_do_not_hold() {
        assert_eq!(evaluate_p1_kill(4, 3, true), (false, false, false, false));
        assert_eq!(evaluate_p1_kill(100, 3, true), (true, false, false, true));
        assert_eq!(evaluate_p1_kill(4, 1, true), (false, true, false, true));
        assert_eq!(evaluate_p1_kill(4, 3, false), (false, false, true, true));
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KillCensus { state_count: u64, distinct_decisions: u64, any_kill: bool }
pub fn try_kill_census(state_count: usize, distinct_decisions: usize, loss_cert_verified: bool) -> Result<KillCensus, &'static str> {
    if distinct_decisions > state_count {
        return Err("distinct decisions exceed the state count");
    }
    let (kill_size, kill_decisions, kill_loss, any_kill) = evaluate_p1_kill(state_count, distinct_decisions, loss_cert_verified);
    let size_flag = state_count > 64;
    let decision_flag = distinct_decisions < 3;
    let loss_flag = !loss_cert_verified;
    if kill_size != size_flag || kill_decisions != decision_flag || kill_loss != loss_flag {
        return Err("kill flags disagree with the thresholds");
    }
    if any_kill != (size_flag || decision_flag || loss_flag) {
        return Err("the aggregate kill flag is not the disjunction");
    }
    Ok(KillCensus {
        state_count: u64::try_from(state_count).map_err(|_| "state count exceeds u64")?,
        distinct_decisions: u64::try_from(distinct_decisions).map_err(|_| "decision count exceeds u64")?,
        any_kill,
    })
}
#[test]
fn decisions_cannot_exceed_states() {
    let census = try_kill_census(4, 3, true);
    assert_eq!(census.as_ref().map(|item| item.any_kill), Ok(false));
    assert_eq!(try_kill_census(4, 5, true).map(|_| ()), Err("distinct decisions exceed the state count"));
}
