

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
