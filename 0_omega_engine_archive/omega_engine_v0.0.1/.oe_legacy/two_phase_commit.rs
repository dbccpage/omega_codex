

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Participant {
    pub id: usize,
    pub can_commit: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Vote {
    Yes,
    No,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    Commit,
    Abort,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransactionPhase {
    Init,
    Prepared,
    PreCommitted,
    Committed,
    Aborted,
    Blocked,
}

#[derive(Debug, Clone)]
pub struct TransactionVerdict {
    pub decision: Decision,
    pub phase: TransactionPhase,
    pub unanimous_yes: bool,
    pub h1_obstruction: f64,
}

pub fn collect_votes(participants: &[Participant]) -> Vec<Vote> {
    participants
        .iter()
        .map(|p| match p.can_commit {
            true => Vote::Yes,
            false => Vote::No,
        })
        .collect()
}

pub fn two_phase_commit(votes: &[Vote]) -> TransactionVerdict {
    let all_yes = votes.iter().all(|v| *v == Vote::Yes);

    match all_yes {
        true => TransactionVerdict {
            decision: Decision::Commit,
            phase: TransactionPhase::Committed,
            unanimous_yes: true,
            h1_obstruction: 0.0,
        },
        false => TransactionVerdict {
            decision: Decision::Abort,
            phase: TransactionPhase::Aborted,
            unanimous_yes: false,
            h1_obstruction: 0.0, // Abort is a clean decision
        },
    }
}

pub fn two_phase_coordinator_crash(votes: &[Vote]) -> TransactionVerdict {
    let all_yes = votes.iter().all(|v| *v == Vote::Yes);

    TransactionVerdict {
        decision: Decision::Abort, // Cannot decide!
        phase: TransactionPhase::Blocked,
        unanimous_yes: all_yes,
        h1_obstruction: 1.0, // Permanent blocking = H¹ tear
    }
}

pub fn three_phase_commit(votes: &[Vote]) -> TransactionVerdict {
    let all_yes = votes.iter().all(|v| *v == Vote::Yes);

    match all_yes {
        true => TransactionVerdict {
            decision: Decision::Commit,
            phase: TransactionPhase::PreCommitted, // Extra phase before commit
            unanimous_yes: true,
            h1_obstruction: 0.0, // No blocking possible
        },
        false => TransactionVerdict {
            decision: Decision::Abort,
            phase: TransactionPhase::Aborted,
            unanimous_yes: false,
            h1_obstruction: 0.0,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_2pc_unanimous_commit() {
        let votes = vec![Vote::Yes, Vote::Yes, Vote::Yes];
        let verdict = two_phase_commit(&votes);
        assert_eq!(verdict.decision, Decision::Commit);
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_2pc_one_no_aborts() {
        let votes = vec![Vote::Yes, Vote::No, Vote::Yes];
        let verdict = two_phase_commit(&votes);
        assert_eq!(
            verdict.decision,
            Decision::Abort,
            "One NO → abort (sheaf gluing condition violated)"
        );
    }

    #[test]
    fn test_2pc_blocking_h1() {
        let votes = vec![Vote::Yes, Vote::Yes, Vote::Yes];
        let verdict = two_phase_coordinator_crash(&votes);
        assert_eq!(verdict.phase, TransactionPhase::Blocked);
        assert_eq!(
            verdict.h1_obstruction, 1.0,
            "Coordinator crash after prepare → H¹ = 1 (permanent block)"
        );
    }

    #[test]
    fn test_3pc_no_blocking() {
        let votes = vec![Vote::Yes, Vote::Yes, Vote::Yes];
        let verdict = three_phase_commit(&votes);
        assert_eq!(verdict.phase, TransactionPhase::PreCommitted);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "3PC: pre-commit phase eliminates blocking (H¹ = 0)"
        );
    }
}
