
use std::collections::{BTreeMap, BTreeSet};

pub type ProcessId = u64;

pub type Term = u64;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Value(pub String);

impl Value {
    pub fn new(s: &str) -> Self {
        Value(s.to_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ByzantineFault {
    Crash,
    Equivocation,
    Arbitrary,
    TimingViolation,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProcessState {
    Honest,
    Faulty(ByzantineFault),
    Unknown,
}

#[derive(Debug, Clone)]
pub struct BftConfig {
    pub n: usize,
    pub f: usize,
    pub states: BTreeMap<ProcessId, ProcessState>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BftVerdict {
    pub threshold_satisfied: bool,
    pub honest_count: usize,
    pub required_honest: usize,
    pub consensus_possible: bool,
    pub h1_obstruction: f64,
}

pub fn verify_bft_threshold(config: &BftConfig) -> BftVerdict {
    let honest_count = config
        .states
        .values()
        .filter(|s| **s == ProcessState::Honest)
        .count();

    let threshold_satisfied = config.n > 3 * config.f;
    let required_honest = 2 * config.f + 1;
    let consensus_possible = threshold_satisfied && honest_count >= required_honest;

    let h1_obstruction = match consensus_possible {
        true => 0.0,
        false => (required_honest.saturating_sub(honest_count) as f64) / (config.n.max(1) as f64),
    };

    BftVerdict {
        threshold_satisfied,
        honest_count,
        required_honest,
        consensus_possible,
        h1_obstruction,
    }
}

pub fn compute_quorum_size(n: usize, f: usize, byzantine: bool) -> usize {
    match byzantine {
        false => n / 2 + 1,
        true => 2 * f + 1,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PaxosPhase {
    Prepare,
    Promise,
    Accept,
    Accepted,
    Learn,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ballot {
    pub number: u64,
    pub proposer: ProcessId,
}

impl Ballot {
    pub fn new(number: u64, proposer: ProcessId) -> Self {
        Ballot { number, proposer }
    }

    pub fn supersedes(&self, other: &Ballot) -> bool {
        (self.number, self.proposer) > (other.number, other.proposer)
    }
}

#[derive(Debug, Clone)]
pub struct AcceptorState {
    pub promised: Option<Ballot>,
    pub accepted: Option<(Ballot, Value)>,
}

impl AcceptorState {
    pub fn new() -> Self {
        AcceptorState {
            promised: None,
            accepted: None,
        }
    }

    pub fn can_promise(&self, b: &Ballot) -> bool {
        self.promised
            .as_ref()
            .map(|p| b.supersedes(p))
            .unwrap_or(true)
    }

    pub fn receive_prepare(&self, b: &Ballot) -> Option<AcceptorState> {
        self.can_promise(b).then(|| AcceptorState {
            promised: Some(b.clone()),
            accepted: self.accepted.clone(),
        })
    }

    pub fn can_accept(&self, b: &Ballot) -> bool {
        self.promised
            .as_ref()
            .map(|p| b.number >= p.number && b.proposer >= p.proposer)
            .unwrap_or(true)
    }

    pub fn receive_accept(&self, b: &Ballot, v: &Value) -> Option<AcceptorState> {
        self.can_accept(b).then(|| AcceptorState {
            promised: Some(b.clone()),
            accepted: Some((b.clone(), v.clone())),
        })
    }
}

impl Default for AcceptorState {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct ProposerState {
    pub ballot: Ballot,
    pub phase: PaxosPhase,
    pub proposed_value: Option<Value>,
    pub promises_received: BTreeSet<ProcessId>,
    pub accepts_received: BTreeSet<ProcessId>,
    pub highest_accepted: Option<(Ballot, Value)>,
}

impl ProposerState {
    pub fn new(ballot: Ballot, value: Option<Value>) -> Self {
        ProposerState {
            ballot,
            phase: PaxosPhase::Prepare,
            proposed_value: value,
            promises_received: BTreeSet::new(),
            accepts_received: BTreeSet::new(),
            highest_accepted: None,
        }
    }

    pub fn receive_promise(
        &self,
        from: ProcessId,
        accepted: Option<(Ballot, Value)>,
    ) -> ProposerState {
        let mut promises = self.promises_received.clone();
        promises.insert(from);

        let highest = match (&self.highest_accepted, &accepted) {
            (None, Some(a)) => Some(a.clone()),
            (Some(h), Some(a)) => Some(match a.0.supersedes(&h.0) {
                true => a.clone(),
                false => h.clone(),
            }),
            (h, None) => h.clone(),
        };

        ProposerState {
            ballot: self.ballot.clone(),
            phase: self.phase.clone(),
            proposed_value: self.proposed_value.clone(),
            promises_received: promises,
            accepts_received: self.accepts_received.clone(),
            highest_accepted: highest,
        }
    }

    pub fn has_promise_quorum(&self, quorum_size: usize) -> bool {
        self.promises_received.len() >= quorum_size
    }

    pub fn value_to_propose(&self) -> Option<Value> {
        self.highest_accepted
            .as_ref()
            .map(|(_, v)| v.clone())
            .or_else(|| self.proposed_value.clone())
    }

    pub fn transition_to_accept(&self) -> ProposerState {
        ProposerState {
            ballot: self.ballot.clone(),
            phase: PaxosPhase::Accept,
            proposed_value: self.value_to_propose(),
            promises_received: self.promises_received.clone(),
            accepts_received: BTreeSet::new(),
            highest_accepted: self.highest_accepted.clone(),
        }
    }

    pub fn receive_accepted(&self, from: ProcessId) -> ProposerState {
        let mut accepts = self.accepts_received.clone();
        accepts.insert(from);

        ProposerState {
            ballot: self.ballot.clone(),
            phase: self.phase.clone(),
            proposed_value: self.proposed_value.clone(),
            promises_received: self.promises_received.clone(),
            accepts_received: accepts,
            highest_accepted: self.highest_accepted.clone(),
        }
    }

    pub fn has_accept_quorum(&self, quorum_size: usize) -> bool {
        self.accepts_received.len() >= quorum_size
    }
}

#[derive(Debug, Clone)]
pub struct PaxosVerdict {
    pub consensus_reached: bool,
    pub decided_value: Option<Value>,
    pub phase_reached: PaxosPhase,
    pub quorum_size: usize,
    pub promise_count: usize,
    pub accept_count: usize,
}

pub fn evaluate_paxos_round(proposer: &ProposerState, quorum_size: usize) -> PaxosVerdict {
    let promise_quorum = proposer.has_promise_quorum(quorum_size);
    let accept_quorum = proposer.has_accept_quorum(quorum_size);

    let (consensus_reached, phase_reached) = match (&proposer.phase, promise_quorum, accept_quorum)
    {
        (PaxosPhase::Prepare, false, _) => (false, PaxosPhase::Prepare),
        (PaxosPhase::Prepare, true, _) => (false, PaxosPhase::Promise),
        (PaxosPhase::Accept, _, false) => (false, PaxosPhase::Accept),
        (PaxosPhase::Accept, _, true) => (true, PaxosPhase::Learn),
        (phase, _, _) => (phase == &PaxosPhase::Learn, phase.clone()),
    };

    PaxosVerdict {
        consensus_reached,
        decided_value: consensus_reached
            .then(|| proposer.value_to_propose())
            .flatten(),
        phase_reached,
        quorum_size,
        promise_count: proposer.promises_received.len(),
        accept_count: proposer.accepts_received.len(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RaftRole {
    Follower,
    Candidate,
    Leader,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogEntry {
    pub term: Term,
    pub index: u64,
    pub command: Value,
}

#[derive(Debug, Clone)]
pub struct RaftState {
    pub id: ProcessId,
    pub role: RaftRole,
    pub current_term: Term,
    pub voted_for: Option<ProcessId>,
    pub log: Vec<LogEntry>,
    pub commit_index: u64,
    pub last_applied: u64,
    pub next_index: BTreeMap<ProcessId, u64>,
    pub match_index: BTreeMap<ProcessId, u64>,
    pub votes_received: BTreeSet<ProcessId>,
}

impl RaftState {
    pub fn new(id: ProcessId) -> Self {
        RaftState {
            id,
            role: RaftRole::Follower,
            current_term: 0,
            voted_for: None,
            log: Vec::new(),
            commit_index: 0,
            last_applied: 0,
            next_index: BTreeMap::new(),
            match_index: BTreeMap::new(),
            votes_received: BTreeSet::new(),
        }
    }

    pub fn last_log_index(&self) -> u64 {
        self.log.last().map(|e| e.index).unwrap_or(0)
    }

    pub fn last_log_term(&self) -> Term {
        self.log.last().map(|e| e.term).unwrap_or(0)
    }

    pub fn start_election(&self) -> RaftState {
        let new_term = self.current_term + 1;
        let mut votes = BTreeSet::new();
        votes.insert(self.id); // Vote for self

        RaftState {
            id: self.id,
            role: RaftRole::Candidate,
            current_term: new_term,
            voted_for: Some(self.id),
            log: self.log.clone(),
            commit_index: self.commit_index,
            last_applied: self.last_applied,
            next_index: BTreeMap::new(),
            match_index: BTreeMap::new(),
            votes_received: votes,
        }
    }

    pub fn receive_vote(&self, from: ProcessId) -> RaftState {
        let mut votes = self.votes_received.clone();
        votes.insert(from);

        RaftState {
            id: self.id,
            role: self.role.clone(),
            current_term: self.current_term,
            voted_for: self.voted_for,
            log: self.log.clone(),
            commit_index: self.commit_index,
            last_applied: self.last_applied,
            next_index: self.next_index.clone(),
            match_index: self.match_index.clone(),
            votes_received: votes,
        }
    }

    pub fn has_majority(&self, cluster_size: usize) -> bool {
        self.votes_received.len() > cluster_size / 2
    }

    pub fn become_leader(&self, peers: &[ProcessId]) -> RaftState {
        let next_idx = self.last_log_index() + 1;
        let next_index: BTreeMap<_, _> = peers.iter().map(|&p| (p, next_idx)).collect();
        let match_index: BTreeMap<_, _> = peers.iter().map(|&p| (p, 0)).collect();

        RaftState {
            id: self.id,
            role: RaftRole::Leader,
            current_term: self.current_term,
            voted_for: self.voted_for,
            log: self.log.clone(),
            commit_index: self.commit_index,
            last_applied: self.last_applied,
            next_index,
            match_index,
            votes_received: self.votes_received.clone(),
        }
    }

    pub fn can_grant_vote(
        &self,
        candidate: ProcessId,
        candidate_term: Term,
        candidate_last_log_index: u64,
        candidate_last_log_term: Term,
    ) -> bool {
        let term_ok = candidate_term > self.current_term
            || (candidate_term == self.current_term
                && self.voted_for.map(|v| v == candidate).unwrap_or(true));

        let log_up_to_date = candidate_last_log_term > self.last_log_term()
            || (candidate_last_log_term == self.last_log_term()
                && candidate_last_log_index >= self.last_log_index());

        term_ok && log_up_to_date
    }

    pub fn append_entry(&self, command: Value) -> RaftState {
        let entry = LogEntry {
            term: self.current_term,
            index: self.last_log_index() + 1,
            command,
        };
        let mut log = self.log.clone();
        log.push(entry);

        RaftState {
            id: self.id,
            role: self.role.clone(),
            current_term: self.current_term,
            voted_for: self.voted_for,
            log,
            commit_index: self.commit_index,
            last_applied: self.last_applied,
            next_index: self.next_index.clone(),
            match_index: self.match_index.clone(),
            votes_received: self.votes_received.clone(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct RaftElectionVerdict {
    pub election_won: bool,
    pub votes_received: usize,
    pub votes_needed: usize,
    pub new_term: Term,
}

pub fn evaluate_raft_election(state: &RaftState, cluster_size: usize) -> RaftElectionVerdict {
    let votes_needed = cluster_size / 2 + 1;
    RaftElectionVerdict {
        election_won: state.has_majority(cluster_size),
        votes_received: state.votes_received.len(),
        votes_needed,
        new_term: state.current_term,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CapProperty {
    Consistency,
    Availability,
    PartitionTolerance,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapClassification {
    CA,
    CP,
    AP,
}

#[derive(Debug, Clone)]
pub struct SystemProperties {
    pub linearizable: bool,
    pub always_responds: bool,
    pub distributed: bool,
}

#[derive(Debug, Clone)]
pub struct CapVerdict {
    pub classification: CapClassification,
    pub achieved: Vec<CapProperty>,
    pub sacrificed: CapProperty,
    pub h1_obstruction: bool,
}

pub fn classify_cap(props: &SystemProperties) -> CapVerdict {
    let classification = match (props.linearizable, props.always_responds, props.distributed) {
        (true, true, false) => CapClassification::CA,
        (true, false, true) => CapClassification::CP,
        (false, true, true) => CapClassification::AP,
        (true, true, true) => CapClassification::CP, // Impossible, favor consistency
        (false, false, _) => CapClassification::CP,  // Neither A nor C, broken system
        (false, true, false) => CapClassification::AP,
        (true, false, false) => CapClassification::CP,
    };

    let (achieved, sacrificed) = match classification {
        CapClassification::CA => (
            vec![CapProperty::Consistency, CapProperty::Availability],
            CapProperty::PartitionTolerance,
        ),
        CapClassification::CP => (
            vec![CapProperty::Consistency, CapProperty::PartitionTolerance],
            CapProperty::Availability,
        ),
        CapClassification::AP => (
            vec![CapProperty::Availability, CapProperty::PartitionTolerance],
            CapProperty::Consistency,
        ),
    };

    CapVerdict {
        classification,
        achieved,
        sacrificed,
        h1_obstruction: true, // Always present: CAP is fundamental
    }
}

#[derive(Debug, Clone)]
pub struct FlpConfig {
    pub asynchronous: bool,
    pub n: usize,
    pub min_faults: usize,
    pub termination_required: bool,
}

#[derive(Debug, Clone)]
pub struct FlpVerdict {
    pub flp_applies: bool,
    pub reason: String,
    pub consensus_possible_with_relaxation: bool,
    pub relaxation: Option<String>,
}

pub fn check_flp_impossibility(config: &FlpConfig) -> FlpVerdict {
    let flp_applies = config.asynchronous && config.min_faults >= 1 && config.termination_required;

    let reason = match (
        config.asynchronous,
        config.min_faults,
        config.termination_required,
    ) {
        (false, _, _) => "System is synchronous: FLP does not apply".into(),
        (_, 0, _) => "No faults possible: FLP does not apply".into(),
        (_, _, false) => "Termination not required: FLP does not apply".into(),
        (true, f, true) => format!(
            "FLP applies: async + {} possible faults + termination required",
            f
        ),
    };

    let (consensus_possible, relaxation) = match flp_applies {
        false => (true, None),
        true => (
            true,
            Some("Use randomization (Ben-Or) or partial synchrony (DLS)".into()),
        ),
    };

    FlpVerdict {
        flp_applies,
        reason,
        consensus_possible_with_relaxation: consensus_possible,
        relaxation,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SafetyProperty {
    Agreement,
    Validity,
    Integrity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LivenessProperty {
    Termination,
    WeakValidity,
    Progress,
}

#[derive(Debug, Clone)]
pub struct ConsensusTrace {
    pub proposals: BTreeMap<ProcessId, Value>,
    pub decisions: BTreeMap<ProcessId, Option<Value>>,
    pub faulty: BTreeSet<ProcessId>,
}

#[derive(Debug, Clone)]
pub struct SafetyVerdict {
    pub agreement_satisfied: bool,
    pub validity_satisfied: bool,
    pub integrity_satisfied: bool,
    pub all_satisfied: bool,
    pub violations: Vec<String>,
}

pub fn verify_safety(trace: &ConsensusTrace) -> SafetyVerdict {
    let decided_values: BTreeSet<_> = trace
        .decisions
        .values()
        .filter_map(|d| d.as_ref())
        .collect();

    let proposed_values: BTreeSet<_> = trace.proposals.values().collect();

    let non_faulty_decisions: Vec<_> = trace
        .decisions
        .iter()
        .filter(|(p, _)| !trace.faulty.contains(p))
        .filter_map(|(_, d)| d.as_ref())
        .collect();
    let distinct_non_faulty: BTreeSet<_> = non_faulty_decisions.iter().collect();
    let agreement_satisfied = distinct_non_faulty.len() <= 1;

    let validity_satisfied = decided_values.iter().all(|v| proposed_values.contains(v));

    let integrity_satisfied = true;

    let mut violations = Vec::new();
    (!agreement_satisfied)
        .then(|| violations.push("Agreement violated: multiple distinct decisions".into()));
    (!validity_satisfied)
        .then(|| violations.push("Validity violated: decided value not proposed".into()));

    SafetyVerdict {
        agreement_satisfied,
        validity_satisfied,
        integrity_satisfied,
        all_satisfied: agreement_satisfied && validity_satisfied && integrity_satisfied,
        violations,
    }
}

#[derive(Debug, Clone)]
pub struct LivenessVerdict {
    pub termination_satisfied: bool,
    pub undecided_correct: usize,
    pub total_correct: usize,
    pub progress_ratio: f64,
}

pub fn verify_liveness(trace: &ConsensusTrace) -> LivenessVerdict {
    let correct_processes: Vec<_> = trace
        .decisions
        .keys()
        .filter(|p| !trace.faulty.contains(p))
        .collect();

    let decided_correct: Vec<_> = correct_processes
        .iter()
        .filter(|&&p| trace.decisions.get(p).map(|d| d.is_some()).unwrap_or(false))
        .collect();

    let total_correct = correct_processes.len();
    let undecided_correct = total_correct - decided_correct.len();
    let termination_satisfied = undecided_correct == 0;

    let progress_ratio = match total_correct {
        0 => 1.0,
        n => decided_correct.len() as f64 / n as f64,
    };

    LivenessVerdict {
        termination_satisfied,
        undecided_correct,
        total_correct,
        progress_ratio,
    }
}

#[derive(Debug, Clone)]
pub struct LocalView {
    pub process: ProcessId,
    pub proposed: Option<Value>,
    pub decided: Option<Value>,
    pub log: Vec<Value>,
}

#[derive(Debug, Clone)]
pub struct ConsensusColimit {
    pub value: Option<Value>,
    pub agreeing_views: BTreeSet<ProcessId>,
    pub h1_norm: f64,
}

pub fn compute_consensus_colimit(views: &[LocalView]) -> ConsensusColimit {
    let decided_values: BTreeMap<Value, Vec<ProcessId>> = views
        .iter()
        .filter_map(|v| v.decided.as_ref().map(|d| (d.clone(), v.process)))
        .fold(BTreeMap::new(), |mut acc, (val, proc)| {
            acc.entry(val).or_default().push(proc);
            acc
        });

    let total_decided = views.iter().filter(|v| v.decided.is_some()).count();

    let majority_threshold = views.len() / 2 + 1;

    let (value, agreeing) = decided_values
        .iter()
        .filter(|(_, procs)| procs.len() >= majority_threshold)
        .max_by_key(|(_, procs)| procs.len())
        .map(|(v, procs)| (Some(v.clone()), procs.iter().copied().collect()))
        .unwrap_or_else(|| (None, BTreeSet::new()));

    let h1_norm = match total_decided {
        0 => 1.0, // No decisions yet
        n => {
            let max_agreement = decided_values.values().map(|v| v.len()).max().unwrap_or(0);
            1.0 - (max_agreement as f64 / n as f64)
        }
    };

    ConsensusColimit {
        value,
        agreeing_views: agreeing,
        h1_norm,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bft_threshold_satisfied() {
        let states: BTreeMap<_, _> = (0..4)
            .map(|i| (i as ProcessId, ProcessState::Honest))
            .collect();

        let config = BftConfig { n: 4, f: 1, states };
        let verdict = verify_bft_threshold(&config);

        assert!(verdict.threshold_satisfied, "n=4 > 3*1=3");
        assert!(verdict.consensus_possible);
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_bft_threshold_violated() {
        let states: BTreeMap<_, _> = (0..3)
            .map(|i| (i as ProcessId, ProcessState::Honest))
            .collect();

        let config = BftConfig { n: 3, f: 1, states };
        let verdict = verify_bft_threshold(&config);

        assert!(!verdict.threshold_satisfied, "n=3 is not > 3*1=3");
    }

    #[test]
    fn test_paxos_ballot_ordering() {
        let b1 = Ballot::new(1, 0);
        let b2 = Ballot::new(2, 0);
        let b3 = Ballot::new(2, 1);

        assert!(b2.supersedes(&b1));
        assert!(b3.supersedes(&b2));
        assert!(!b1.supersedes(&b2));
    }

    #[test]
    fn test_paxos_acceptor_promise() {
        let acc = AcceptorState::new();
        let b1 = Ballot::new(1, 0);

        let acc2 = acc.receive_prepare(&b1).expect("Should promise");
        assert_eq!(acc2.promised, Some(b1.clone()));

        let b_lower = Ballot::new(0, 0);
        assert!(
            acc2.receive_prepare(&b_lower).is_none(),
            "Should reject lower ballot"
        );
    }

    #[test]
    fn test_paxos_quorum() {
        let ballot = Ballot::new(1, 0);
        let proposer = ProposerState::new(ballot, Some(Value::new("v1")));

        let proposer = proposer.receive_promise(1, None);
        let proposer = proposer.receive_promise(2, None);

        assert!(!proposer.has_promise_quorum(3));

        let proposer = proposer.receive_promise(3, None);
        assert!(proposer.has_promise_quorum(3));
    }

    #[test]
    fn test_raft_election() {
        let state = RaftState::new(0);
        let state = state.start_election();

        assert_eq!(state.role, RaftRole::Candidate);
        assert_eq!(state.current_term, 1);
        assert!(state.votes_received.contains(&0), "Voted for self");

        let state = state.receive_vote(1);
        let state = state.receive_vote(2);

        assert!(state.has_majority(5), "3 votes in 5-node cluster");

        let verdict = evaluate_raft_election(&state, 5);
        assert!(verdict.election_won);
        assert_eq!(verdict.votes_received, 3);
    }

    #[test]
    fn test_cap_classification_cp() {
        let props = SystemProperties {
            linearizable: true,
            always_responds: false,
            distributed: true,
        };
        let verdict = classify_cap(&props);

        assert_eq!(verdict.classification, CapClassification::CP);
        assert_eq!(verdict.sacrificed, CapProperty::Availability);
        assert!(verdict.h1_obstruction);
    }

    #[test]
    fn test_cap_classification_ap() {
        let props = SystemProperties {
            linearizable: false,
            always_responds: true,
            distributed: true,
        };
        let verdict = classify_cap(&props);

        assert_eq!(verdict.classification, CapClassification::AP);
        assert_eq!(verdict.sacrificed, CapProperty::Consistency);
    }

    #[test]
    fn test_flp_applies() {
        let config = FlpConfig {
            asynchronous: true,
            n: 5,
            min_faults: 1,
            termination_required: true,
        };
        let verdict = check_flp_impossibility(&config);

        assert!(verdict.flp_applies);
        assert!(verdict.relaxation.is_some());
    }

    #[test]
    fn test_flp_does_not_apply_synchronous() {
        let config = FlpConfig {
            asynchronous: false,
            n: 5,
            min_faults: 1,
            termination_required: true,
        };
        let verdict = check_flp_impossibility(&config);

        assert!(!verdict.flp_applies);
    }

    #[test]
    fn test_safety_agreement_satisfied() {
        let mut proposals = BTreeMap::new();
        proposals.insert(0, Value::new("v1"));
        proposals.insert(1, Value::new("v2"));
        proposals.insert(2, Value::new("v1"));

        let mut decisions = BTreeMap::new();
        decisions.insert(0, Some(Value::new("v1")));
        decisions.insert(1, Some(Value::new("v1")));
        decisions.insert(2, Some(Value::new("v1")));

        let trace = ConsensusTrace {
            proposals,
            decisions,
            faulty: BTreeSet::new(),
        };

        let verdict = verify_safety(&trace);
        assert!(verdict.agreement_satisfied);
        assert!(verdict.validity_satisfied);
        assert!(verdict.all_satisfied);
    }

    #[test]
    fn test_safety_agreement_violated() {
        let mut proposals = BTreeMap::new();
        proposals.insert(0, Value::new("v1"));
        proposals.insert(1, Value::new("v2"));

        let mut decisions = BTreeMap::new();
        decisions.insert(0, Some(Value::new("v1")));
        decisions.insert(1, Some(Value::new("v2")));

        let trace = ConsensusTrace {
            proposals,
            decisions,
            faulty: BTreeSet::new(),
        };

        let verdict = verify_safety(&trace);
        assert!(!verdict.agreement_satisfied);
        assert!(!verdict.all_satisfied);
    }

    #[test]
    fn test_liveness_termination() {
        let mut proposals = BTreeMap::new();
        proposals.insert(0, Value::new("v1"));
        proposals.insert(1, Value::new("v1"));
        proposals.insert(2, Value::new("v1"));

        let mut decisions = BTreeMap::new();
        decisions.insert(0, Some(Value::new("v1")));
        decisions.insert(1, Some(Value::new("v1")));
        decisions.insert(2, None); // Undecided

        let trace = ConsensusTrace {
            proposals,
            decisions,
            faulty: BTreeSet::new(),
        };

        let verdict = verify_liveness(&trace);
        assert!(!verdict.termination_satisfied);
        assert_eq!(verdict.undecided_correct, 1);
    }

    #[test]
    fn test_consensus_colimit() {
        let views = vec![
            LocalView {
                process: 0,
                proposed: Some(Value::new("v1")),
                decided: Some(Value::new("v1")),
                log: vec![],
            },
            LocalView {
                process: 1,
                proposed: Some(Value::new("v2")),
                decided: Some(Value::new("v1")),
                log: vec![],
            },
            LocalView {
                process: 2,
                proposed: Some(Value::new("v1")),
                decided: Some(Value::new("v1")),
                log: vec![],
            },
        ];

        let colimit = compute_consensus_colimit(&views);
        assert_eq!(colimit.value, Some(Value::new("v1")));
        assert_eq!(colimit.h1_norm, 0.0); // Perfect agreement
    }

    #[test]
    fn test_quorum_sizes() {
        assert_eq!(compute_quorum_size(5, 2, false), 3); // Crash: majority
        assert_eq!(compute_quorum_size(5, 2, true), 5); // Byzantine: 2f+1 with n=3f+1=7 -> here 2*2+1=5
        assert_eq!(compute_quorum_size(7, 2, true), 5); // Byzantine: 2*2+1 = 5
        assert_eq!(compute_quorum_size(4, 1, true), 3); // Byzantine: 2*1+1 = 3
    }
}
