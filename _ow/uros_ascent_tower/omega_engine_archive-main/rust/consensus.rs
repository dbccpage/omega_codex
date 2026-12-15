// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l447_distributed_consensus__consensus.rs bytes=39403 sha256=ffe255a07531230d648130f9dd752f4c9812a797b74c61d4d103ad79b56e5dd3
//! --- yaml
//! title: distributed_consensus
//! lambda: L447
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Distributed Systems / Byzantine Fault Tolerance / Consensus
//! substrate: Rust
//! ---
//! # L447 — Distributed Consensus
//!
//! Byzantine fault tolerance, Paxos, Raft, and CAP theorem as categorical morphisms.
//! Consensus = colimit in the category of process states.
//!
//! ## Categorical Interpretation
//!
//! A distributed system forms a category **Proc** where:
//! - Objects are process states (local views)
//! - Morphisms are message deliveries (state transitions)
//! - Consensus is the colimit: the universal state agreeing with all local views
//!
//! The **FLP impossibility** is the non-existence of this colimit under
//! asynchronous timing with even one crash fault.
//!
//! ## Key Results
//!
//! 1. **BFT Threshold**: n > 3f required for Byzantine consensus (H^1 obstruction)
//! 2. **Paxos**: Two-phase colimit construction (prepare/accept)
//! 3. **Raft**: Leader-based colimit with term-indexed morphisms
//! 4. **CAP**: The three properties form a non-glueable cover
//! 5. **FLP**: Asynchrony + 1 fault => no terminating consensus
//!
//! Tower bridges:
//!   down -> L070_3 (Concurrency Grand Unification)
//!   across -> L418 (Consensus Mechanism BFT threshold)
//!   up -> L114 (Computing/AI Topological Bounds)

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Core Types: Process States and Messages
// ============================================================================

/// Unique identifier for a process in the distributed system.
pub type ProcessId = u64;

/// Monotonically increasing logical clock / term number.
pub type Term = u64;

/// A value being proposed for consensus.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Value(pub String);

impl Value {
    pub fn new(s: &str) -> Self {
        Value(s.to_string())
    }
}

/// Byzantine fault types that a process can exhibit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ByzantineFault {
    /// Process stops responding (crash).
    Crash,
    /// Process sends conflicting messages to different peers.
    Equivocation,
    /// Process sends arbitrary invalid messages.
    Arbitrary,
    /// Process delays messages beyond timing bounds.
    TimingViolation,
}

/// Process state in a BFT system.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProcessState {
    /// Process is functioning correctly.
    Honest,
    /// Process is exhibiting a fault.
    Faulty(ByzantineFault),
    /// Process state is unknown (partition).
    Unknown,
}

// ============================================================================
// BFT Consensus Model
// ============================================================================

/// Configuration for a BFT consensus system.
#[derive(Debug, Clone)]
pub struct BftConfig {
    /// Total number of processes.
    pub n: usize,
    /// Maximum number of faulty processes tolerated.
    pub f: usize,
    /// Process states (honest, faulty, unknown).
    pub states: BTreeMap<ProcessId, ProcessState>,
}

/// Verdict on whether BFT consensus is achievable.
#[derive(Debug, Clone, PartialEq)]
pub struct BftVerdict {
    /// Is the n > 3f threshold satisfied?
    pub threshold_satisfied: bool,
    /// Actual honest count.
    pub honest_count: usize,
    /// Required honest count for consensus.
    pub required_honest: usize,
    /// Can consensus be reached with current honest processes?
    pub consensus_possible: bool,
    /// The H^1 obstruction: 0 if consensus possible, positive otherwise.
    pub h1_obstruction: f64,
}

/// Verify BFT consensus achievability.
///
/// **Theorem (PBFT):** Byzantine consensus requires n > 3f, where f is the
/// maximum number of Byzantine faults. With n = 3f + 1, we need 2f + 1
/// honest processes to form a quorum.
///
/// The categorical interpretation: the intersection of any two quorums
/// must contain at least one honest process (pigeonhole on 2(2f+1) - n > f).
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

/// Compute the quorum size for a given n and f.
///
/// For crash faults: quorum = floor(n/2) + 1 (majority).
/// For Byzantine faults: quorum = 2f + 1 (with n = 3f + 1).
pub fn compute_quorum_size(n: usize, f: usize, byzantine: bool) -> usize {
    match byzantine {
        false => n / 2 + 1,
        true => 2 * f + 1,
    }
}

// ============================================================================
// Paxos Protocol Model
// ============================================================================

/// Phase of the Paxos protocol.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PaxosPhase {
    /// Proposer sends PREPARE(n) to acceptors.
    Prepare,
    /// Acceptor responds with PROMISE(n, v?) or NACK.
    Promise,
    /// Proposer sends ACCEPT(n, v) after receiving quorum of promises.
    Accept,
    /// Acceptor responds with ACCEPTED(n, v).
    Accepted,
    /// Learners learn the decided value.
    Learn,
}

/// A Paxos ballot (proposal number).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ballot {
    pub number: u64,
    pub proposer: ProcessId,
}

impl Ballot {
    pub fn new(number: u64, proposer: ProcessId) -> Self {
        Ballot { number, proposer }
    }

    /// Total ordering: (number, proposer) lexicographic.
    pub fn supersedes(&self, other: &Ballot) -> bool {
        (self.number, self.proposer) > (other.number, other.proposer)
    }
}

/// State of a Paxos acceptor.
#[derive(Debug, Clone)]
pub struct AcceptorState {
    /// Highest ballot promised (will not accept lower).
    pub promised: Option<Ballot>,
    /// Highest ballot accepted with its value.
    pub accepted: Option<(Ballot, Value)>,
}

impl AcceptorState {
    pub fn new() -> Self {
        AcceptorState {
            promised: None,
            accepted: None,
        }
    }

    /// Can this acceptor promise ballot b?
    pub fn can_promise(&self, b: &Ballot) -> bool {
        self.promised
            .as_ref()
            .map(|p| b.supersedes(p))
            .unwrap_or(true)
    }

    /// Process a PREPARE message, returning Promise or None (NACK).
    pub fn receive_prepare(&self, b: &Ballot) -> Option<AcceptorState> {
        self.can_promise(b).then(|| AcceptorState {
            promised: Some(b.clone()),
            accepted: self.accepted.clone(),
        })
    }

    /// Can this acceptor accept (b, v)?
    pub fn can_accept(&self, b: &Ballot) -> bool {
        self.promised
            .as_ref()
            .map(|p| b.number >= p.number && b.proposer >= p.proposer)
            .unwrap_or(true)
    }

    /// Process an ACCEPT message, returning new state or None (reject).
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

/// State of a Paxos proposer.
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

    /// Record a promise from an acceptor.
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

    /// Check if we have a quorum of promises.
    pub fn has_promise_quorum(&self, quorum_size: usize) -> bool {
        self.promises_received.len() >= quorum_size
    }

    /// Determine the value to propose (highest accepted or own value).
    pub fn value_to_propose(&self) -> Option<Value> {
        self.highest_accepted
            .as_ref()
            .map(|(_, v)| v.clone())
            .or_else(|| self.proposed_value.clone())
    }

    /// Transition to Accept phase.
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

    /// Record an ACCEPTED from an acceptor.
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

    /// Check if we have a quorum of accepts.
    pub fn has_accept_quorum(&self, quorum_size: usize) -> bool {
        self.accepts_received.len() >= quorum_size
    }
}

/// Verdict on Paxos round completion.
#[derive(Debug, Clone)]
pub struct PaxosVerdict {
    /// Did consensus complete?
    pub consensus_reached: bool,
    /// The decided value (if any).
    pub decided_value: Option<Value>,
    /// Current phase reached.
    pub phase_reached: PaxosPhase,
    /// Quorum size required.
    pub quorum_size: usize,
    /// Promises collected.
    pub promise_count: usize,
    /// Accepts collected.
    pub accept_count: usize,
}

/// Evaluate a Paxos round given proposer state and quorum requirement.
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

// ============================================================================
// Raft Protocol Model
// ============================================================================

/// Role of a Raft node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RaftRole {
    Follower,
    Candidate,
    Leader,
}

/// A log entry in Raft.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogEntry {
    pub term: Term,
    pub index: u64,
    pub command: Value,
}

/// State of a Raft node.
#[derive(Debug, Clone)]
pub struct RaftState {
    pub id: ProcessId,
    pub role: RaftRole,
    pub current_term: Term,
    pub voted_for: Option<ProcessId>,
    pub log: Vec<LogEntry>,
    pub commit_index: u64,
    pub last_applied: u64,
    /// For leaders: index of next entry to send to each follower.
    pub next_index: BTreeMap<ProcessId, u64>,
    /// For leaders: highest log index known to be replicated on each follower.
    pub match_index: BTreeMap<ProcessId, u64>,
    /// Votes received (for candidates).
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

    /// Last log index.
    pub fn last_log_index(&self) -> u64 {
        self.log.last().map(|e| e.index).unwrap_or(0)
    }

    /// Last log term.
    pub fn last_log_term(&self) -> Term {
        self.log.last().map(|e| e.term).unwrap_or(0)
    }

    /// Transition to candidate and start election.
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

    /// Process a vote grant.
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

    /// Check if we have majority votes.
    pub fn has_majority(&self, cluster_size: usize) -> bool {
        self.votes_received.len() > cluster_size / 2
    }

    /// Become leader.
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

    /// Can we grant vote to candidate?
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

    /// Append entry as leader.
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

/// Verdict on Raft leader election.
#[derive(Debug, Clone)]
pub struct RaftElectionVerdict {
    pub election_won: bool,
    pub votes_received: usize,
    pub votes_needed: usize,
    pub new_term: Term,
}

/// Evaluate a Raft election.
pub fn evaluate_raft_election(state: &RaftState, cluster_size: usize) -> RaftElectionVerdict {
    let votes_needed = cluster_size / 2 + 1;
    RaftElectionVerdict {
        election_won: state.has_majority(cluster_size),
        votes_received: state.votes_received.len(),
        votes_needed,
        new_term: state.current_term,
    }
}

// ============================================================================
// CAP Theorem Classifier
// ============================================================================

/// The three CAP properties.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CapProperty {
    /// Linearizability: all reads see most recent write.
    Consistency,
    /// Every request receives a response.
    Availability,
    /// System operates despite network partitions.
    PartitionTolerance,
}

/// CAP system classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapClassification {
    /// Consistent + Available (single node, no partition tolerance).
    CA,
    /// Consistent + Partition-tolerant (may block during partition).
    CP,
    /// Available + Partition-tolerant (eventual consistency).
    AP,
}

/// System properties for CAP classification.
#[derive(Debug, Clone)]
pub struct SystemProperties {
    /// Does the system guarantee linearizability?
    pub linearizable: bool,
    /// Does the system always respond (no blocking)?
    pub always_responds: bool,
    /// Does the system span multiple failure domains?
    pub distributed: bool,
}

/// CAP classification verdict.
#[derive(Debug, Clone)]
pub struct CapVerdict {
    pub classification: CapClassification,
    pub achieved: Vec<CapProperty>,
    pub sacrificed: CapProperty,
    /// The H^1 obstruction: CAP is fundamentally a 2-of-3 cover.
    pub h1_obstruction: bool,
}

/// Classify a system according to CAP theorem.
///
/// **Theorem (Brewer/Gilbert-Lynch):** No distributed system can
/// simultaneously guarantee Consistency, Availability, and Partition
/// Tolerance. This is the H^1 obstruction: the covering {C, A, P}
/// has no global section.
pub fn classify_cap(props: &SystemProperties) -> CapVerdict {
    let classification = match (props.linearizable, props.always_responds, props.distributed) {
        (true, true, false) => CapClassification::CA,
        (true, false, true) => CapClassification::CP,
        (false, true, true) => CapClassification::AP,
        // Degenerate cases: assume distributed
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

// ============================================================================
// FLP Impossibility Checker
// ============================================================================

/// Configuration for FLP analysis.
#[derive(Debug, Clone)]
pub struct FlpConfig {
    /// Is the system fully asynchronous (no timing bounds)?
    pub asynchronous: bool,
    /// Number of processes.
    pub n: usize,
    /// Minimum faults possible (0 = no crashes possible).
    pub min_faults: usize,
    /// Is consensus required to terminate?
    pub termination_required: bool,
}

/// FLP impossibility verdict.
#[derive(Debug, Clone)]
pub struct FlpVerdict {
    /// Does FLP impossibility apply?
    pub flp_applies: bool,
    /// Reason for verdict.
    pub reason: String,
    /// Is consensus possible (probabilistically or with timing assumptions)?
    pub consensus_possible_with_relaxation: bool,
    /// Suggested relaxation.
    pub relaxation: Option<String>,
}

/// Check if FLP impossibility applies to a configuration.
///
/// **Theorem (Fischer-Lynch-Paterson, 1985):**
/// No deterministic consensus protocol can guarantee termination in
/// an asynchronous system if even one process may crash.
///
/// The categorical interpretation: the colimit (consensus) does not
/// exist in the category of asynchronous process states with crash
/// morphisms, because we cannot distinguish a slow process from a
/// crashed one.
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

// ============================================================================
// Safety and Liveness Properties
// ============================================================================

/// Safety property: nothing bad happens.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SafetyProperty {
    /// Two processes never decide different values.
    Agreement,
    /// Only proposed values can be decided.
    Validity,
    /// Each process decides at most once.
    Integrity,
}

/// Liveness property: something good eventually happens.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LivenessProperty {
    /// Every correct process eventually decides.
    Termination,
    /// If all processes propose the same value, that value is decided.
    WeakValidity,
    /// Progress is made despite minority faults.
    Progress,
}

/// A trace of decisions made by processes.
#[derive(Debug, Clone)]
pub struct ConsensusTrace {
    /// Proposals: process -> proposed value.
    pub proposals: BTreeMap<ProcessId, Value>,
    /// Decisions: process -> decided value (None if undecided).
    pub decisions: BTreeMap<ProcessId, Option<Value>>,
    /// Faulty processes.
    pub faulty: BTreeSet<ProcessId>,
}

/// Safety verification verdict.
#[derive(Debug, Clone)]
pub struct SafetyVerdict {
    pub agreement_satisfied: bool,
    pub validity_satisfied: bool,
    pub integrity_satisfied: bool,
    pub all_satisfied: bool,
    pub violations: Vec<String>,
}

/// Verify safety properties of a consensus trace.
pub fn verify_safety(trace: &ConsensusTrace) -> SafetyVerdict {
    let decided_values: BTreeSet<_> = trace
        .decisions
        .values()
        .filter_map(|d| d.as_ref())
        .collect();

    let proposed_values: BTreeSet<_> = trace.proposals.values().collect();

    // Agreement: at most one distinct decision value (among non-faulty)
    let non_faulty_decisions: Vec<_> = trace
        .decisions
        .iter()
        .filter(|(p, _)| !trace.faulty.contains(p))
        .filter_map(|(_, d)| d.as_ref())
        .collect();
    let distinct_non_faulty: BTreeSet<_> = non_faulty_decisions.iter().collect();
    let agreement_satisfied = distinct_non_faulty.len() <= 1;

    // Validity: decided values are subset of proposed values
    let validity_satisfied = decided_values.iter().all(|v| proposed_values.contains(v));

    // Integrity: each non-faulty process decides at most once
    // (In our model, the map structure ensures this, so always true)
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

/// Liveness verification verdict.
#[derive(Debug, Clone)]
pub struct LivenessVerdict {
    pub termination_satisfied: bool,
    pub undecided_correct: usize,
    pub total_correct: usize,
    pub progress_ratio: f64,
}

/// Verify liveness properties of a consensus trace.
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

// ============================================================================
// Consensus Colimit (Categorical Interpretation)
// ============================================================================

/// A process state in the consensus category.
#[derive(Debug, Clone)]
pub struct LocalView {
    pub process: ProcessId,
    pub proposed: Option<Value>,
    pub decided: Option<Value>,
    pub log: Vec<Value>,
}

/// The consensus colimit: the universal state agreeing with all local views.
#[derive(Debug, Clone)]
pub struct ConsensusColimit {
    /// The decided value (if consensus reached).
    pub value: Option<Value>,
    /// Local views that agree with the colimit.
    pub agreeing_views: BTreeSet<ProcessId>,
    /// The H^1 obstruction (disagreement measure).
    pub h1_norm: f64,
}

/// Compute the consensus colimit from local views.
///
/// **Categorical Semantics:**
/// Consensus is the colimit in the category Proc where objects are
/// local views and morphisms are message deliveries. The colimit
/// exists iff there is a universal state (decided value) with
/// morphisms from all local views.
pub fn compute_consensus_colimit(views: &[LocalView]) -> ConsensusColimit {
    // Collect all decided values
    let decided_values: BTreeMap<Value, Vec<ProcessId>> = views
        .iter()
        .filter_map(|v| v.decided.as_ref().map(|d| (d.clone(), v.process)))
        .fold(BTreeMap::new(), |mut acc, (val, proc)| {
            acc.entry(val).or_default().push(proc);
            acc
        });

    // Find majority decision (if any)
    let total_decided = views.iter().filter(|v| v.decided.is_some()).count();

    let majority_threshold = views.len() / 2 + 1;

    let (value, agreeing) = decided_values
        .iter()
        .filter(|(_, procs)| procs.len() >= majority_threshold)
        .max_by_key(|(_, procs)| procs.len())
        .map(|(v, procs)| (Some(v.clone()), procs.iter().copied().collect()))
        .unwrap_or_else(|| (None, BTreeSet::new()));

    // H^1 norm: measure of disagreement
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

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l447_distributed_consensus__consensus.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__consensus.rs bytes=28798 sha256=807a5e4d088be114b34992ad8199b8becc0688663fa816423c71918f9b717452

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__consensus.rs
