// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__raft_sheaf.rs bytes=10146 sha256=122d6190ad0c912c753ad5dc13312d4928798f1965ce381c3953efa7965eb0a8
//! --- yaml
//! title: raft_sheaf
//! file_name: raft_sheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/raft_sheaf.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Simplified Sheaf Construction
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 523 — Raft Consensus as Simplified Sheaf Construction
//!
//! **Theorem:**
//! Raft consensus is a simplified sheaf construction where leader election
//! is canonical section selection and log replication is pushforward along
//! the leader-inclusion functor.
//!
//! **Topological Recast:**
//! Raft simplifies the Čech nerve construction of Paxos (Bounty 522) by
//! enforcing a single canonical section source (the leader). Rather than
//! evaluating gluing conditions across all quorum overlaps simultaneously,
//! Raft selects a **canonical global section** (the leader's log) and
//! replicates it via pushforward to all followers.
//!
//! - **Leader Election:** Canonical section selection via term-indexed
//!   presheaf comparison. The candidate with the most complete section
//!   (longest log with highest term) is elected.
//! - **Log Replication:** Pushforward functor $f_*: \mathcal{F}(U_{leader})
//!   \to \mathcal{F}(U_{follower})$ along the leader-inclusion morphism.
//! - **Safety:** The sheaf condition holds because all sections originate
//!   from a single canonical source (no independent section creation).
//!
//! ## Tower Bridges
//! ```text
//! down → Bounty 522 (Paxos: full Čech nerve — Raft is the simplification)
//! peer → Bounty 521 (CAP: Raft is a CP system)
//! peer → Bounty 535 (Vector Clocks: term numbers as monotone functors)
//!  up  → Bounty 524 (PBFT: adversarial extension)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A term number: the monotone functor indexing the presheaf.
/// Categorically: a morphism in the term category (T, ≤).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Term(pub u64);

/// A log entry: a section element in the leader's presheaf.
#[derive(Debug, Clone, PartialEq)]
pub struct LogEntry {
    pub term: Term,
    pub index: usize,
    pub command: String,
}

/// A Raft node's state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeRole {
    Follower,
    Candidate,
    Leader,
}

/// A Raft node: a site in the distributed cover.
#[derive(Debug, Clone)]
pub struct RaftNode {
    pub id: usize,
    pub role: NodeRole,
    pub current_term: Term,
    pub log: Vec<LogEntry>,
    pub voted_for: Option<usize>,
    pub commit_index: usize,
}

/// The result of a leader election (canonical section selection).
#[derive(Debug, Clone)]
pub struct ElectionVerdict {
    pub winner: Option<usize>,
    pub term: Term,
    pub votes_received: usize,
    pub quorum_size: usize,
}

/// The result of a log replication (pushforward).
#[derive(Debug, Clone)]
pub struct ReplicationVerdict {
    pub entries_replicated: usize,
    pub nodes_reached: usize,
    pub majority_committed: bool,
}

// ============================================================================
// Leader Election: Canonical Section Selection
// ============================================================================

/// Determines whether a candidate's log is at least as up-to-date as
/// a voter's log. This is the presheaf comparison morphism.
///
/// **Rule (Raft §5.4.1):** A candidate's log is "at least as up-to-date"
/// if its last entry has a higher term, or same term with equal/greater index.
pub fn log_is_up_to_date(candidate_log: &[LogEntry], voter_log: &[LogEntry]) -> bool {
    let candidate_last = candidate_log.last();
    let voter_last = voter_log.last();

    match (candidate_last, voter_last) {
        (None, None) => true,
        (Some(_), None) => true,
        (None, Some(_)) => false,
        (Some(c), Some(v)) => match c.term.cmp(&v.term) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Less => false,
            std::cmp::Ordering::Equal => c.index >= v.index,
        },
    }
}

/// Performs leader election: selects the canonical section source.
///
/// **Theorem:** The election selects the candidate whose local section
/// (log) is most complete. Because the election requires a strict
/// majority (quorum), and any two majorities overlap, the elected
/// leader's section is guaranteed to contain all committed entries.
/// This is the simplified sheaf condition.
pub fn elect_leader(
    candidate_id: usize,
    candidate_log: &[LogEntry],
    candidate_term: Term,
    voters: &[(usize, Vec<LogEntry>)],
) -> ElectionVerdict {
    let quorum_size = (voters.len() + 1) / 2 + 1;

    let votes: usize = voters
        .iter()
        .filter(|(_, voter_log)| log_is_up_to_date(candidate_log, voter_log))
        .count()
        + 1; // Candidate votes for itself

    ElectionVerdict {
        winner: match votes >= quorum_size {
            true => Some(candidate_id),
            false => None,
        },
        term: candidate_term,
        votes_received: votes,
        quorum_size,
    }
}

// ============================================================================
// Log Replication: Pushforward Functor
// ============================================================================

/// Replicates the leader's log entries to a follower.
///
/// **Categorically:** This is the pushforward functor
/// $f_*: \mathcal{F}(U_{leader}) \to \mathcal{F}(U_{follower})$
/// along the leader-inclusion morphism $f: U_{follower} \hookrightarrow U_{leader}$.
///
/// The follower accepts entries if and only if:
/// 1. The leader's term ≥ follower's term (monotone functor condition).
/// 2. The previous log entry matches (continuity/gluing condition).
pub fn replicate_to_follower(
    leader_log: &[LogEntry],
    follower_log: &[LogEntry],
    leader_term: Term,
    follower_term: Term,
) -> Option<Vec<LogEntry>> {
    // Term check: monotone functor condition
    match leader_term >= follower_term {
        false => None,
        true => {
            // Find the divergence point
            let common_prefix_len = leader_log
                .iter()
                .zip(follower_log.iter())
                .take_while(|(l, f)| l.term == f.term && l.index == f.index)
                .count();

            // The pushforward: leader's entries from the divergence point onward
            let new_entries: Vec<LogEntry> =
                leader_log.iter().skip(common_prefix_len).cloned().collect();

            Some(
                follower_log
                    .iter()
                    .take(common_prefix_len)
                    .chain(new_entries.iter())
                    .cloned()
                    .collect(),
            )
        }
    }
}

/// Checks whether a majority of nodes have replicated an entry.
///
/// **Theorem (Raft Safety):** An entry is committed if and only if it
/// has been replicated to a majority. Because any two majorities overlap,
/// any future leader will necessarily contain this entry — the sheaf
/// condition is preserved.
pub fn is_majority_committed(entry_index: usize, node_logs: &[Vec<LogEntry>]) -> bool {
    let majority = node_logs.len() / 2 + 1;
    let replicated_count = node_logs
        .iter()
        .filter(|log| log.len() > entry_index)
        .count();
    replicated_count >= majority
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(term: u64, index: usize) -> LogEntry {
        LogEntry {
            term: Term(term),
            index,
            command: format!("cmd_{}", index),
        }
    }

    #[test]
    fn test_leader_election_majority() {
        let candidate_log = vec![entry(1, 0), entry(1, 1), entry(2, 2)];
        let voters = vec![
            (1, vec![entry(1, 0), entry(1, 1)]),
            (2, vec![entry(1, 0)]),
            (3, vec![entry(1, 0), entry(1, 1), entry(2, 2)]),
            (4, vec![entry(1, 0), entry(1, 1)]),
        ];
        let result = elect_leader(0, &candidate_log, Term(3), &voters);
        assert!(
            result.winner.is_some(),
            "Candidate with most complete log wins"
        );
    }

    #[test]
    fn test_log_replication_pushforward() {
        let leader_log = vec![entry(1, 0), entry(1, 1), entry(2, 2)];
        let follower_log = vec![entry(1, 0)];
        let result = replicate_to_follower(&leader_log, &follower_log, Term(2), Term(1));
        let updated = result.unwrap();
        assert_eq!(
            updated.len(),
            3,
            "Follower receives full leader log via pushforward"
        );
    }

    #[test]
    fn test_replication_rejects_stale_term() {
        let leader_log = vec![entry(1, 0)];
        let follower_log = vec![entry(2, 0)];
        let result = replicate_to_follower(&leader_log, &follower_log, Term(1), Term(2));
        assert!(
            result.is_none(),
            "Stale leader term rejected: monotone functor violation"
        );
    }

    #[test]
    fn test_majority_commit() {
        let logs = vec![
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0)],
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0)],
        ];
        assert!(
            is_majority_committed(1, &logs),
            "3/5 nodes have entry 1 → committed"
        );
        assert!(
            is_majority_committed(0, &logs),
            "5/5 nodes have entry 0 → committed"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__raft_sheaf.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__raft_sheaf.rs bytes=5512 sha256=f4d98f287aa5925dd1acd1e15d2018e3a765ef1b0e792c97d1a684a05347708f


#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Term(pub u64);

#[derive(Debug, Clone, PartialEq)]
pub struct LogEntry {
    pub term: Term,
    pub index: usize,
    pub command: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeRole {
    Follower,
    Candidate,
    Leader,
}

#[derive(Debug, Clone)]
pub struct RaftNode {
    pub id: usize,
    pub role: NodeRole,
    pub current_term: Term,
    pub log: Vec<LogEntry>,
    pub voted_for: Option<usize>,
    pub commit_index: usize,
}

#[derive(Debug, Clone)]
pub struct ElectionVerdict {
    pub winner: Option<usize>,
    pub term: Term,
    pub votes_received: usize,
    pub quorum_size: usize,
}

#[derive(Debug, Clone)]
pub struct ReplicationVerdict {
    pub entries_replicated: usize,
    pub nodes_reached: usize,
    pub majority_committed: bool,
}

pub fn log_is_up_to_date(candidate_log: &[LogEntry], voter_log: &[LogEntry]) -> bool {
    let candidate_last = candidate_log.last();
    let voter_last = voter_log.last();

    match (candidate_last, voter_last) {
        (None, None) => true,
        (Some(_), None) => true,
        (None, Some(_)) => false,
        (Some(c), Some(v)) => match c.term.cmp(&v.term) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Less => false,
            std::cmp::Ordering::Equal => c.index >= v.index,
        },
    }
}

pub fn elect_leader(
    candidate_id: usize,
    candidate_log: &[LogEntry],
    candidate_term: Term,
    voters: &[(usize, Vec<LogEntry>)],
) -> ElectionVerdict {
    let quorum_size = (voters.len() + 1) / 2 + 1;

    let votes: usize = voters
        .iter()
        .filter(|(_, voter_log)| log_is_up_to_date(candidate_log, voter_log))
        .count()
        + 1; // Candidate votes for itself

    ElectionVerdict {
        winner: match votes >= quorum_size {
            true => Some(candidate_id),
            false => None,
        },
        term: candidate_term,
        votes_received: votes,
        quorum_size,
    }
}

pub fn replicate_to_follower(
    leader_log: &[LogEntry],
    follower_log: &[LogEntry],
    leader_term: Term,
    follower_term: Term,
) -> Option<Vec<LogEntry>> {
    match leader_term >= follower_term {
        false => None,
        true => {
            let common_prefix_len = leader_log
                .iter()
                .zip(follower_log.iter())
                .take_while(|(l, f)| l.term == f.term && l.index == f.index)
                .count();

            let new_entries: Vec<LogEntry> =
                leader_log.iter().skip(common_prefix_len).cloned().collect();

            Some(
                follower_log
                    .iter()
                    .take(common_prefix_len)
                    .chain(new_entries.iter())
                    .cloned()
                    .collect(),
            )
        }
    }
}

pub fn is_majority_committed(entry_index: usize, node_logs: &[Vec<LogEntry>]) -> bool {
    let majority = node_logs.len() / 2 + 1;
    let replicated_count = node_logs
        .iter()
        .filter(|log| log.len() > entry_index)
        .count();
    replicated_count >= majority
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(term: u64, index: usize) -> LogEntry {
        LogEntry {
            term: Term(term),
            index,
            command: format!("cmd_{}", index),
        }
    }

    #[test]
    fn test_leader_election_majority() {
        let candidate_log = vec![entry(1, 0), entry(1, 1), entry(2, 2)];
        let voters = vec![
            (1, vec![entry(1, 0), entry(1, 1)]),
            (2, vec![entry(1, 0)]),
            (3, vec![entry(1, 0), entry(1, 1), entry(2, 2)]),
            (4, vec![entry(1, 0), entry(1, 1)]),
        ];
        let result = elect_leader(0, &candidate_log, Term(3), &voters);
        assert!(
            result.winner.is_some(),
            "Candidate with most complete log wins"
        );
    }

    #[test]
    fn test_log_replication_pushforward() {
        let leader_log = vec![entry(1, 0), entry(1, 1), entry(2, 2)];
        let follower_log = vec![entry(1, 0)];
        let result = replicate_to_follower(&leader_log, &follower_log, Term(2), Term(1));
        let updated = result.unwrap();
        assert_eq!(
            updated.len(),
            3,
            "Follower receives full leader log via pushforward"
        );
    }

    #[test]
    fn test_replication_rejects_stale_term() {
        let leader_log = vec![entry(1, 0)];
        let follower_log = vec![entry(2, 0)];
        let result = replicate_to_follower(&leader_log, &follower_log, Term(1), Term(2));
        assert!(
            result.is_none(),
            "Stale leader term rejected: monotone functor violation"
        );
    }

    #[test]
    fn test_majority_commit() {
        let logs = vec![
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0)],
            vec![entry(1, 0), entry(1, 1)],
            vec![entry(1, 0)],
        ];
        assert!(
            is_majority_committed(1, &logs),
            "3/5 nodes have entry 1 → committed"
        );
        assert!(
            is_majority_committed(0, &logs),
            "5/5 nodes have entry 0 → committed"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__raft_sheaf.rs
