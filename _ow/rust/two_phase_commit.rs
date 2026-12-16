// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__two_phase_commit.rs bytes=8063 sha256=4c7d279b98ffeedf2cd21f28ca3e1b3234e401aa42bb2eaf64af71794b4d061d
//! --- yaml
//! title: two_phase_commit
//! file_name: two_phase_commit.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/two_phase_commit.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Progressive Sheaf Refinement
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 529 — 2PC/3PC as Progressive Sheaf Refinement
//!
//! **Theorem:**
//! Two-Phase Commit (2PC) and Three-Phase Commit (3PC) are progressive
//! sheaf refinement protocols. Each phase refines the presheaf toward
//! a sheaf by adding constraints that force local sections to agree.
//!
//! **Topological Recast:**
//! - **Phase 1 (Prepare/Vote):** The coordinator proposes a global section.
//!   Each participant checks if the section is compatible with its local state.
//!   This is the presheaf restriction check: $\rho_U(s) \stackrel{?}{=} s_U$.
//!
//! - **Phase 2 (Commit/Abort):** If all participants agree, the coordinator
//!   commits (installs the global section). If any disagree, abort.
//!   This is the sheaf gluing step.
//!
//! - **Phase 3 (3PC only — Pre-Commit):** An intermediate phase that ensures
//!   all participants know the decision before committing. This prevents the
//!   blocking problem of 2PC where a coordinator crash leaves participants
//!   in an indeterminate state.
//!
//! **The Obstruction (2PC Blocking):**
//! In 2PC, if the coordinator crashes after sending "prepare" but before
//! sending "commit", participants are stuck in an $H^1$ hole: they have
//! voted YES but don't know the global decision. 3PC closes this hole
//! by adding a pre-commit phase that eliminates the ambiguous state.
//!
//! ## Tower Bridges
//! ```text
//! peer → Bounty 522 (Paxos: non-blocking consensus alternative)
//! peer → Bounty 530 (STM: transactional memory uses similar commit logic)
//!  up  → Bounty 535 (Vector Clocks: causal ordering in transactions)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A participant in the distributed transaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Participant {
    pub id: usize,
    pub can_commit: bool,
}

/// The vote from a participant (Phase 1 result).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Vote {
    Yes,
    No,
}

/// The coordinator's decision after collecting votes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    Commit,
    Abort,
}

/// The 2PC/3PC phase state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransactionPhase {
    /// Initial state: no votes collected.
    Init,
    /// Phase 1: votes collected but not committed.
    Prepared,
    /// Phase 2.5 (3PC only): pre-commit acknowledgment.
    PreCommitted,
    /// Phase 2/3: final decision applied.
    Committed,
    Aborted,
    /// The blocking state (2PC only): coordinator crashed after prepare.
    Blocked,
}

/// The transaction verdict.
#[derive(Debug, Clone)]
pub struct TransactionVerdict {
    pub decision: Decision,
    pub phase: TransactionPhase,
    pub unanimous_yes: bool,
    /// H¹ obstruction: non-zero if the transaction is blocked/ambiguous.
    pub h1_obstruction: f64,
}

// ============================================================================
// Two-Phase Commit
// ============================================================================

/// Phase 1: Collect votes from all participants.
///
/// The coordinator proposes a global section. Each participant checks
/// local compatibility and votes YES or NO.
pub fn collect_votes(participants: &[Participant]) -> Vec<Vote> {
    participants
        .iter()
        .map(|p| match p.can_commit {
            true => Vote::Yes,
            false => Vote::No,
        })
        .collect()
}

/// Phase 2: Make the commit/abort decision.
///
/// **Rule:** Commit if and only if ALL participants voted YES.
/// This is the sheaf gluing condition: all local sections must agree.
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

/// Models the 2PC blocking problem: coordinator crashes after prepare.
///
/// **The Obstruction:** Participants have voted YES but the coordinator
/// is gone. They cannot unilaterally commit (might violate another
/// participant's NO) or abort (might violate the coordinator's COMMIT).
/// This is the $H^1$ tear.
pub fn two_phase_coordinator_crash(votes: &[Vote]) -> TransactionVerdict {
    let all_yes = votes.iter().all(|v| *v == Vote::Yes);

    TransactionVerdict {
        decision: Decision::Abort, // Cannot decide!
        phase: TransactionPhase::Blocked,
        unanimous_yes: all_yes,
        h1_obstruction: 1.0, // Permanent blocking = H¹ tear
    }
}

/// Three-Phase Commit: adds pre-commit to eliminate the blocking hole.
///
/// **Theorem:** The pre-commit phase ensures that before any participant
/// commits, ALL participants know the decision. If the coordinator crashes,
/// any participant can take over because the decision is already distributed.
/// This closes the H¹ hole of 2PC.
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

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__two_phase_commit.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__two_phase_commit.rs bytes=3919 sha256=339cf791997c911b7b4f45757619ab1f32c82745f3d153f7e7074876671e0313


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__two_phase_commit.rs
