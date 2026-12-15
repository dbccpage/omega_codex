
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type Name = String;

pub type ProcessId = usize;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CCSAction {
    Send(Name),
    Recv(Name),
    Tau,
}

impl CCSAction {
    pub fn complement(&self) -> Self {
        match self {
            CCSAction::Send(n) => CCSAction::Recv(n.clone()),
            CCSAction::Recv(n) => CCSAction::Send(n.clone()),
            CCSAction::Tau => CCSAction::Tau,
        }
    }

    pub fn is_visible(&self) -> bool {
        !matches!(self, CCSAction::Tau)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CSPEvent(pub Name);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PiAction {
    FreeOutput { channel: Name, sent_name: Name },
    BoundOutput { channel: Name, bound_name: Name },
    Input { channel: Name, received_name: Name },
    Tau,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Transition<A> {
    pub source: ProcessId,
    pub action: A,
    pub target: ProcessId,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LTS<A: Ord + Clone> {
    pub num_processes: usize,
    pub transitions: BTreeSet<Transition<A>>,
    pub names: BTreeMap<ProcessId, String>,
}

impl<A: Ord + Clone> LTS<A> {
    pub fn new(n: usize) -> Self {
        Self {
            num_processes: n,
            transitions: BTreeSet::new(),
            names: BTreeMap::new(),
        }
    }

    pub fn add_transition(&mut self, src: ProcessId, action: A, tgt: ProcessId) {
        self.transitions.insert(Transition {
            source: src,
            action,
            target: tgt,
        });
    }

    pub fn name_process(&mut self, id: ProcessId, name: &str) {
        self.names.insert(id, name.to_string());
    }

    pub fn transitions_from(&self, p: ProcessId) -> Vec<&Transition<A>> {
        self.transitions.iter().filter(|t| t.source == p).collect()
    }

    pub fn successors_via(&self, p: ProcessId, a: &A) -> BTreeSet<ProcessId>
    where
        A: Eq,
    {
        self.transitions_from(p)
            .into_iter()
            .filter(|t| &t.action == a)
            .map(|t| t.target)
            .collect()
    }

    pub fn alphabet(&self) -> BTreeSet<A> {
        self.transitions.iter().map(|t| t.action.clone()).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CCSProcess {
    Nil,
    Prefix(CCSAction, Box<CCSProcess>),
    Choice(Box<CCSProcess>, Box<CCSProcess>),
    Parallel(Box<CCSProcess>, Box<CCSProcess>),
    Restrict(Box<CCSProcess>, BTreeSet<Name>),
    Relabel(Box<CCSProcess>, BTreeMap<Name, Name>),
    Var(String),
}

impl CCSProcess {
    pub fn nil() -> Self {
        CCSProcess::Nil
    }

    pub fn prefix(a: CCSAction, p: CCSProcess) -> Self {
        CCSProcess::Prefix(a, Box::new(p))
    }

    pub fn choice(p: CCSProcess, q: CCSProcess) -> Self {
        CCSProcess::Choice(Box::new(p), Box::new(q))
    }

    pub fn parallel(p: CCSProcess, q: CCSProcess) -> Self {
        CCSProcess::Parallel(Box::new(p), Box::new(q))
    }

    pub fn restrict(p: CCSProcess, names: BTreeSet<Name>) -> Self {
        CCSProcess::Restrict(Box::new(p), names)
    }

    pub fn relabel(p: CCSProcess, f: BTreeMap<Name, Name>) -> Self {
        CCSProcess::Relabel(Box::new(p), f)
    }

    pub fn var(name: &str) -> Self {
        CCSProcess::Var(name.to_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Trace(pub Vec<CSPEvent>);

impl Trace {
    pub fn empty() -> Self {
        Trace(Vec::new())
    }

    pub fn singleton(e: CSPEvent) -> Self {
        Trace(vec![e])
    }

    pub fn append(&self, e: CSPEvent) -> Self {
        let mut new_trace = self.0.clone();
        new_trace.push(e);
        Trace(new_trace)
    }

    pub fn concat(&self, other: &Trace) -> Self {
        let mut combined = self.0.clone();
        combined.extend(other.0.iter().cloned());
        Trace(combined)
    }

    pub fn is_prefix_of(&self, other: &Trace) -> bool {
        self.0.len() <= other.0.len() && self.0.iter().zip(other.0.iter()).all(|(a, b)| a == b)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CSPSemantics {
    pub traces: BTreeSet<Trace>,
    pub alphabet: BTreeSet<CSPEvent>,
}

impl CSPSemantics {
    pub fn refines(&self, other: &CSPSemantics) -> bool {
        self.traces.iter().all(|t| other.traces.contains(t))
    }

    pub fn trace_equivalent(&self, other: &CSPSemantics) -> bool {
        self.traces == other.traces
    }

    pub fn is_prefix_closed(&self) -> bool {
        self.traces.iter().all(|trace| {
            (0..trace.len()).all(|i| {
                let prefix = Trace(trace.0[..i].to_vec());
                self.traces.contains(&prefix)
            })
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum PiProcess {
    Nil,
    Output {
        channel: Name,
        sent: Name,
        continuation: Box<PiProcess>,
    },
    Input {
        channel: Name,
        bound_var: Name,
        continuation: Box<PiProcess>,
    },
    Parallel(Box<PiProcess>, Box<PiProcess>),
    Restriction { name: Name, process: Box<PiProcess> },
    Replication(Box<PiProcess>),
    Match {
        left: Name,
        right: Name,
        then_branch: Box<PiProcess>,
    },
    Var(String),
}

impl PiProcess {
    pub fn free_names(&self) -> BTreeSet<Name> {
        match self {
            PiProcess::Nil => BTreeSet::new(),
            PiProcess::Output {
                channel,
                sent,
                continuation,
            } => {
                let mut fns = continuation.free_names();
                fns.insert(channel.clone());
                fns.insert(sent.clone());
                fns
            }
            PiProcess::Input {
                channel,
                bound_var,
                continuation,
            } => {
                let mut fns = continuation.free_names();
                fns.remove(bound_var);
                fns.insert(channel.clone());
                fns
            }
            PiProcess::Parallel(p, q) => {
                let mut fns = p.free_names();
                fns.extend(q.free_names());
                fns
            }
            PiProcess::Restriction { name, process } => {
                let mut fns = process.free_names();
                fns.remove(name);
                fns
            }
            PiProcess::Replication(p) => p.free_names(),
            PiProcess::Match {
                left,
                right,
                then_branch,
            } => {
                let mut fns = then_branch.free_names();
                fns.insert(left.clone());
                fns.insert(right.clone());
                fns
            }
            PiProcess::Var(_) => BTreeSet::new(),
        }
    }

    pub fn bound_names(&self) -> BTreeSet<Name> {
        match self {
            PiProcess::Nil | PiProcess::Var(_) => BTreeSet::new(),
            PiProcess::Output { continuation, .. } => continuation.bound_names(),
            PiProcess::Input {
                bound_var,
                continuation,
                ..
            } => {
                let mut bns = continuation.bound_names();
                bns.insert(bound_var.clone());
                bns
            }
            PiProcess::Parallel(p, q) => {
                let mut bns = p.bound_names();
                bns.extend(q.bound_names());
                bns
            }
            PiProcess::Restriction { name, process } => {
                let mut bns = process.bound_names();
                bns.insert(name.clone());
                bns
            }
            PiProcess::Replication(p) => p.bound_names(),
            PiProcess::Match { then_branch, .. } => then_branch.bound_names(),
        }
    }

    pub fn scope_extrusion_applicable(&self) -> bool {
        match self {
            PiProcess::Restriction {
                name,
                process: inner,
            } => {
                matches!(inner.as_ref(), PiProcess::Parallel(p, q)
                    if (!p.free_names().contains(name) && q.free_names().contains(name))
                    || (p.free_names().contains(name) && !q.free_names().contains(name)))
            }
            _ => false,
        }
    }
}

pub type ProcessRelation = BTreeSet<(ProcessId, ProcessId)>;

pub fn strong_bisimulation_classes<A: Ord + Clone + Eq>(lts: &LTS<A>) -> Vec<BTreeSet<ProcessId>> {
    let all_processes: BTreeSet<ProcessId> = (0..lts.num_processes).collect();
    let mut partition = vec![all_processes];

    let mut changed = true;
    let max_iterations = lts.num_processes * lts.alphabet().len() + 1;

    (0..max_iterations).fold(partition.clone(), |current_partition, _| {
        if !changed {
            return current_partition;
        }
        changed = false;
        let new_partition: Vec<BTreeSet<ProcessId>> = current_partition
            .iter()
            .flat_map(|block| {
                let alphabet: Vec<_> = lts.alphabet().into_iter().collect();
                let split = split_block(lts, block, &current_partition, &alphabet);
                split
            })
            .filter(|b| !b.is_empty())
            .collect();

        if new_partition.len() != current_partition.len() {
            changed = true;
        }
        partition = new_partition.clone();
        new_partition
    });

    partition
}

fn split_block<A: Ord + Clone + Eq>(
    lts: &LTS<A>,
    block: &BTreeSet<ProcessId>,
    partition: &[BTreeSet<ProcessId>],
    alphabet: &[A],
) -> Vec<BTreeSet<ProcessId>> {
    let signatures: BTreeMap<ProcessId, Vec<BTreeSet<usize>>> = block
        .iter()
        .map(|&p| {
            let sig: Vec<BTreeSet<usize>> = alphabet
                .iter()
                .map(|a| {
                    let targets = lts.successors_via(p, a);
                    targets
                        .iter()
                        .filter_map(|t| partition.iter().position(|b| b.contains(t)))
                        .collect()
                })
                .collect();
            (p, sig)
        })
        .collect();

    let mut groups: BTreeMap<Vec<BTreeSet<usize>>, BTreeSet<ProcessId>> = BTreeMap::new();
    signatures.into_iter().for_each(|(p, sig)| {
        groups.entry(sig).or_default().insert(p);
    });

    groups.into_values().collect()
}

pub fn strongly_bisimilar<A: Ord + Clone + Eq>(lts: &LTS<A>, p: ProcessId, q: ProcessId) -> bool {
    let classes = strong_bisimulation_classes(lts);
    classes
        .iter()
        .any(|class| class.contains(&p) && class.contains(&q))
}

pub fn weak_transitions(lts: &LTS<CCSAction>) -> LTS<CCSAction> {
    let tau_closure = compute_tau_closure(lts);

    let mut weak_lts = LTS::new(lts.num_processes);

    for p in 0..lts.num_processes {
        for a in lts.alphabet().iter().filter(|a| a.is_visible()) {
            let empty_set = BTreeSet::new();
            let p_primes = tau_closure.get(&p).unwrap_or(&empty_set);
            for &p_prime in p_primes {
                for &q_prime in &lts.successors_via(p_prime, a) {
                    let qs = tau_closure.get(&q_prime).unwrap_or(&empty_set);
                    for &q in qs {
                        weak_lts.add_transition(p, a.clone(), q);
                    }
                }
            }
        }
    }

    weak_lts
}

fn compute_tau_closure(lts: &LTS<CCSAction>) -> BTreeMap<ProcessId, BTreeSet<ProcessId>> {
    let tau = CCSAction::Tau;
    let mut closure: BTreeMap<ProcessId, BTreeSet<ProcessId>> = (0..lts.num_processes)
        .map(|p| {
            let mut reachable = BTreeSet::new();
            reachable.insert(p);
            (p, reachable)
        })
        .collect();

    let max_iters = lts.num_processes + 1;
    for _ in 0..max_iters {
        let mut changed = false;
        for p in 0..lts.num_processes {
            let reachable: Vec<ProcessId> = closure
                .get(&p)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .collect();
            for r in reachable {
                let new_targets: Vec<ProcessId> = lts.successors_via(r, &tau).into_iter().collect();
                for t in new_targets {
                    if !closure.get(&p).map_or(false, |s| s.contains(&t)) {
                        closure.entry(p).or_default().insert(t);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    closure
}

pub fn weakly_bisimilar(lts: &LTS<CCSAction>, p: ProcessId, q: ProcessId) -> bool {
    let weak_lts = weak_transitions(lts);
    strongly_bisimilar(&weak_lts, p, q)
}

pub fn compute_traces<A: Ord + Clone>(
    lts: &LTS<A>,
    start: ProcessId,
    max_depth: usize,
) -> BTreeSet<Vec<A>> {
    let initial: BTreeSet<(ProcessId, Vec<A>)> = [(start, vec![])].into_iter().collect();

    let final_traces = (0..max_depth).fold(initial, |current, _| {
        current
            .iter()
            .flat_map(|(p, trace)| {
                let continuations: Vec<(ProcessId, Vec<A>)> = lts
                    .transitions_from(*p)
                    .into_iter()
                    .map(|t| {
                        let mut new_trace = trace.clone();
                        new_trace.push(t.action.clone());
                        (t.target, new_trace)
                    })
                    .collect();

                std::iter::once((p.clone(), trace.clone())).chain(continuations)
            })
            .collect()
    });

    final_traces.into_iter().map(|(_, t)| t).collect()
}

pub fn trace_equivalent<A: Ord + Clone>(
    lts: &LTS<A>,
    p: ProcessId,
    q: ProcessId,
    max_depth: usize,
) -> bool {
    let traces_p = compute_traces(lts, p, max_depth);
    let traces_q = compute_traces(lts, q, max_depth);
    traces_p == traces_q
}

pub fn trace_included<A: Ord + Clone>(
    lts: &LTS<A>,
    p: ProcessId,
    q: ProcessId,
    max_depth: usize,
) -> bool {
    let traces_p = compute_traces(lts, p, max_depth);
    let traces_q = compute_traces(lts, q, max_depth);
    traces_p.iter().all(|t| traces_q.contains(t))
}

pub fn is_deadlocked<A: Ord + Clone>(lts: &LTS<A>, p: ProcessId) -> bool {
    let transitions = lts.transitions_from(p);
    transitions.is_empty() || transitions.iter().all(|t| t.target == p)
}

pub fn deadlocked_processes<A: Ord + Clone>(lts: &LTS<A>) -> BTreeSet<ProcessId> {
    (0..lts.num_processes)
        .filter(|&p| is_deadlocked(lts, p))
        .collect()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WaitForGraph {
    pub nodes: BTreeSet<ProcessId>,
    pub edges: BTreeSet<(ProcessId, ProcessId)>,
}

impl WaitForGraph {
    pub fn new() -> Self {
        Self {
            nodes: BTreeSet::new(),
            edges: BTreeSet::new(),
        }
    }

    pub fn add_wait(&mut self, waiter: ProcessId, blocked_on: ProcessId) {
        self.nodes.insert(waiter);
        self.nodes.insert(blocked_on);
        self.edges.insert((waiter, blocked_on));
    }

    pub fn detect_cycle(&self) -> Option<Vec<ProcessId>> {
        let nodes: Vec<ProcessId> = self.nodes.iter().copied().collect();
        let mut visited: BTreeSet<ProcessId> = BTreeSet::new();
        let mut rec_stack: BTreeSet<ProcessId> = BTreeSet::new();
        let mut path: Vec<ProcessId> = Vec::new();

        nodes
            .iter()
            .find_map(|&start| self.dfs_cycle(start, &mut visited, &mut rec_stack, &mut path))
    }

    fn dfs_cycle(
        &self,
        node: ProcessId,
        visited: &mut BTreeSet<ProcessId>,
        rec_stack: &mut BTreeSet<ProcessId>,
        path: &mut Vec<ProcessId>,
    ) -> Option<Vec<ProcessId>> {
        if rec_stack.contains(&node) {
            let cycle_start = path.iter().position(|&n| n == node).unwrap_or(0);
            return Some(path[cycle_start..].to_vec());
        }
        if visited.contains(&node) {
            return None;
        }

        visited.insert(node);
        rec_stack.insert(node);
        path.push(node);

        let result = self
            .edges
            .iter()
            .filter(|(src, _)| *src == node)
            .find_map(|(_, tgt)| self.dfs_cycle(*tgt, visited, rec_stack, path));

        path.pop();
        rec_stack.remove(&node);
        result
    }
}

pub type Place = usize;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct PetriTransition {
    pub name: String,
    pub inputs: BTreeMap<Place, usize>,
    pub outputs: BTreeMap<Place, usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PetriNet {
    pub num_places: usize,
    pub transitions: Vec<PetriTransition>,
    pub marking: BTreeMap<Place, usize>,
}

impl PetriNet {
    pub fn new(num_places: usize) -> Self {
        Self {
            num_places,
            transitions: Vec::new(),
            marking: BTreeMap::new(),
        }
    }

    pub fn set_tokens(&mut self, place: Place, count: usize) {
        self.marking.insert(place, count);
    }

    pub fn tokens(&self, place: Place) -> usize {
        self.marking.get(&place).copied().unwrap_or(0)
    }

    pub fn add_transition(&mut self, t: PetriTransition) {
        self.transitions.push(t);
    }

    pub fn is_enabled(&self, t: &PetriTransition) -> bool {
        t.inputs
            .iter()
            .all(|(place, required)| self.tokens(*place) >= *required)
    }

    pub fn fire(&self, t: &PetriTransition) -> Option<PetriNet> {
        if !self.is_enabled(t) {
            return None;
        }

        let mut new_net = self.clone();

        t.inputs.iter().for_each(|(place, count)| {
            let current = new_net.tokens(*place);
            new_net.set_tokens(*place, current - count);
        });

        t.outputs.iter().for_each(|(place, count)| {
            let current = new_net.tokens(*place);
            new_net.set_tokens(*place, current + count);
        });

        Some(new_net)
    }

    pub fn enabled_transitions(&self) -> Vec<&PetriTransition> {
        self.transitions
            .iter()
            .filter(|t| self.is_enabled(t))
            .collect()
    }

    pub fn is_deadlocked(&self) -> bool {
        self.enabled_transitions().is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Operation {
    pub thread_id: usize,
    pub call_time: u64,
    pub return_time: u64,
    pub method: String,
    pub argument: String,
    pub result: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConcurrentHistory {
    pub operations: Vec<Operation>,
}

impl ConcurrentHistory {
    pub fn overlaps(op1: &Operation, op2: &Operation) -> bool {
        !(op1.return_time < op2.call_time || op2.return_time < op1.call_time)
    }

    pub fn precedence_graph(&self) -> BTreeMap<usize, BTreeSet<usize>> {
        let n = self.operations.len();
        (0..n)
            .map(|i| {
                let successors: BTreeSet<usize> = (0..n)
                    .filter(|&j| {
                        i != j && self.operations[i].return_time < self.operations[j].call_time
                    })
                    .collect();
                (i, successors)
            })
            .collect()
    }

    pub fn respects_precedence(&self, linearization: &[usize]) -> bool {
        let precedence = self.precedence_graph();
        let position: BTreeMap<usize, usize> = linearization
            .iter()
            .enumerate()
            .map(|(pos, &op)| (op, pos))
            .collect();

        precedence.iter().all(|(&op, successors)| {
            let op_pos = position.get(&op).copied().unwrap_or(usize::MAX);
            successors
                .iter()
                .all(|&succ| position.get(&succ).copied().unwrap_or(0) > op_pos)
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SequentialSpec {
    pub valid_sequences: BTreeSet<Vec<(String, String, String)>>,
}

impl SequentialSpec {
    pub fn matches(&self, history: &ConcurrentHistory, linearization: &[usize]) -> bool {
        let sequence: Vec<(String, String, String)> = linearization
            .iter()
            .map(|&i| {
                let op = &history.operations[i];
                (op.method.clone(), op.argument.clone(), op.result.clone())
            })
            .collect();

        self.valid_sequences.contains(&sequence)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinearizabilityVerdict {
    pub is_linearizable: bool,
    pub witness_linearization: Option<Vec<usize>>,
}

pub fn check_linearizability(
    history: &ConcurrentHistory,
    spec: &SequentialSpec,
) -> LinearizabilityVerdict {
    let n = history.operations.len();
    let ops: Vec<usize> = (0..n).collect();

    let witness = permutations(&ops)
        .into_iter()
        .find(|perm| history.respects_precedence(perm) && spec.matches(history, perm));

    LinearizabilityVerdict {
        is_linearizable: witness.is_some(),
        witness_linearization: witness,
    }
}

fn permutations(items: &[usize]) -> Vec<Vec<usize>> {
    let n = items.len();
    if n <= 1 {
        return vec![items.to_vec()];
    }

    let mut result = Vec::new();
    let mut arr = items.to_vec();
    let mut c = vec![0usize; n];
    result.push(arr.clone());

    let mut i = 0;
    while i < n {
        if c[i] < i {
            if i % 2 == 0 {
                arr.swap(0, i);
            } else {
                arr.swap(c[i], i);
            }
            result.push(arr.clone());
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }

    result
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SessionType {
    End,
    Send {
        payload: String,
        continuation: Box<SessionType>,
    },
    Recv {
        payload: String,
        continuation: Box<SessionType>,
    },
    Select {
        branches: BTreeMap<String, SessionType>,
    },
    Offer {
        branches: BTreeMap<String, SessionType>,
    },
    Rec { var: String, body: Box<SessionType> },
    Var(String),
}

impl SessionType {
    pub fn dual(&self) -> SessionType {
        match self {
            SessionType::End => SessionType::End,
            SessionType::Send {
                payload,
                continuation,
            } => SessionType::Recv {
                payload: payload.clone(),
                continuation: Box::new(continuation.dual()),
            },
            SessionType::Recv {
                payload,
                continuation,
            } => SessionType::Send {
                payload: payload.clone(),
                continuation: Box::new(continuation.dual()),
            },
            SessionType::Select { branches } => SessionType::Offer {
                branches: branches
                    .iter()
                    .map(|(k, v)| (k.clone(), v.dual()))
                    .collect(),
            },
            SessionType::Offer { branches } => SessionType::Select {
                branches: branches
                    .iter()
                    .map(|(k, v)| (k.clone(), v.dual()))
                    .collect(),
            },
            SessionType::Rec { var, body } => SessionType::Rec {
                var: var.clone(),
                body: Box::new(body.dual()),
            },
            SessionType::Var(x) => SessionType::Var(x.clone()),
        }
    }

    pub fn is_dual_of(&self, other: &SessionType) -> bool {
        self.dual() == *other
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SessionTypingVerdict {
    pub well_typed: bool,
    pub duality_preserved: bool,
    pub deadlock_free: bool,
}

pub fn check_session_types(client: &SessionType, server: &SessionType) -> SessionTypingVerdict {
    let duality = client.is_dual_of(server);

    SessionTypingVerdict {
        well_typed: duality,
        duality_preserved: duality,
        deadlock_free: duality,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConcurrencyVerdict {
    pub bisimulation_classes: usize,
    pub deadlocked_count: usize,
    pub has_deadlock_cycle: bool,
    pub trace_equivalences: Vec<(ProcessId, ProcessId, bool)>,
}

pub fn analyze_lts(lts: &LTS<CCSAction>) -> ConcurrencyVerdict {
    let classes = strong_bisimulation_classes(lts);
    let deadlocked = deadlocked_processes(lts);

    ConcurrencyVerdict {
        bisimulation_classes: classes.len(),
        deadlocked_count: deadlocked.len(),
        has_deadlock_cycle: false, // Would need wait-for graph
        trace_equivalences: vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_action_complement() {
        let send = CCSAction::Send("a".to_string());
        let recv = CCSAction::Recv("a".to_string());
        assert_eq!(send.complement(), recv);
        assert_eq!(recv.complement(), send);
        assert_eq!(CCSAction::Tau.complement(), CCSAction::Tau);
    }

    #[test]
    fn test_action_visibility() {
        assert!(CCSAction::Send("x".into()).is_visible());
        assert!(CCSAction::Recv("x".into()).is_visible());
        assert!(!CCSAction::Tau.is_visible());
    }

    #[test]
    fn test_lts_basic() {
        let mut lts: LTS<CCSAction> = LTS::new(3);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(1, CCSAction::Recv("b".into()), 2);

        assert_eq!(lts.transitions.len(), 2);
        assert_eq!(lts.transitions_from(0).len(), 1);
        assert_eq!(lts.transitions_from(2).len(), 0);
    }

    #[test]
    fn test_lts_alphabet() {
        let mut lts: LTS<CCSAction> = LTS::new(3);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(1, CCSAction::Tau, 2);

        let alphabet = lts.alphabet();
        assert_eq!(alphabet.len(), 2);
        assert!(alphabet.contains(&CCSAction::Send("a".into())));
        assert!(alphabet.contains(&CCSAction::Tau));
    }

    #[test]
    fn test_bisimilar_identical_processes() {
        let mut lts: LTS<CCSAction> = LTS::new(4);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(2, CCSAction::Send("a".into()), 3);

        assert!(strongly_bisimilar(&lts, 0, 2));
        assert!(strongly_bisimilar(&lts, 1, 3));
    }

    #[test]
    fn test_not_bisimilar_different_actions() {
        let mut lts: LTS<CCSAction> = LTS::new(4);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(2, CCSAction::Send("b".into()), 3);

        assert!(!strongly_bisimilar(&lts, 0, 2));
    }

    #[test]
    fn test_bisimulation_with_branching() {
        let mut lts: LTS<CCSAction> = LTS::new(6);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(0, CCSAction::Send("b".into()), 2);
        lts.add_transition(3, CCSAction::Send("a".into()), 4);
        lts.add_transition(3, CCSAction::Send("b".into()), 5);

        assert!(strongly_bisimilar(&lts, 0, 3));
    }

    #[test]
    fn test_trace_prefix() {
        let t1 = Trace(vec![CSPEvent("a".into()), CSPEvent("b".into())]);
        let t2 = Trace(vec![
            CSPEvent("a".into()),
            CSPEvent("b".into()),
            CSPEvent("c".into()),
        ]);

        assert!(t1.is_prefix_of(&t2));
        assert!(!t2.is_prefix_of(&t1));
        assert!(Trace::empty().is_prefix_of(&t1));
    }

    #[test]
    fn test_trace_equivalence() {
        let mut lts: LTS<CCSAction> = LTS::new(4);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);
        lts.add_transition(1, CCSAction::Send("b".into()), 2);

        let traces = compute_traces(&lts, 0, 3);
        assert!(traces.contains(&vec![])); // Empty trace
        assert!(traces.contains(&vec![CCSAction::Send("a".into())]));
        assert!(traces.contains(&vec![
            CCSAction::Send("a".into()),
            CCSAction::Send("b".into())
        ]));
    }

    #[test]
    fn test_deadlock_detection() {
        let mut lts: LTS<CCSAction> = LTS::new(3);
        lts.add_transition(0, CCSAction::Send("a".into()), 1);

        let deadlocked = deadlocked_processes(&lts);
        assert!(deadlocked.contains(&1));
        assert!(deadlocked.contains(&2));
        assert!(!deadlocked.contains(&0));
    }

    #[test]
    fn test_wait_for_cycle() {
        let mut wfg = WaitForGraph::new();
        wfg.add_wait(0, 1);
        wfg.add_wait(1, 2);
        wfg.add_wait(2, 0); // Cycle: 0 -> 1 -> 2 -> 0

        let cycle = wfg.detect_cycle();
        assert!(cycle.is_some());
        let c = cycle.unwrap();
        assert!(c.len() >= 3);
    }

    #[test]
    fn test_no_cycle() {
        let mut wfg = WaitForGraph::new();
        wfg.add_wait(0, 1);
        wfg.add_wait(1, 2);

        assert!(wfg.detect_cycle().is_none());
    }

    #[test]
    fn test_petri_net_firing() {
        let mut net = PetriNet::new(3);
        net.set_tokens(0, 1);
        net.set_tokens(1, 1);

        let t = PetriTransition {
            name: "t1".into(),
            inputs: [(0, 1), (1, 1)].into_iter().collect(),
            outputs: [(2, 1)].into_iter().collect(),
        };
        net.add_transition(t.clone());

        assert!(net.is_enabled(&t));

        let fired = net.fire(&t).unwrap();
        assert_eq!(fired.tokens(0), 0);
        assert_eq!(fired.tokens(1), 0);
        assert_eq!(fired.tokens(2), 1);
    }

    #[test]
    fn test_petri_net_disabled() {
        let mut net = PetriNet::new(2);
        net.set_tokens(0, 0); // No tokens

        let t = PetriTransition {
            name: "t1".into(),
            inputs: [(0, 1)].into_iter().collect(),
            outputs: [(1, 1)].into_iter().collect(),
        };

        assert!(!net.is_enabled(&t));
        assert!(net.fire(&t).is_none());
    }

    #[test]
    fn test_session_type_duality() {
        let client = SessionType::Send {
            payload: "int".into(),
            continuation: Box::new(SessionType::Recv {
                payload: "bool".into(),
                continuation: Box::new(SessionType::End),
            }),
        };

        let server = client.dual();

        match &server {
            SessionType::Recv {
                payload,
                continuation,
            } => {
                assert_eq!(payload, "int");
                match continuation.as_ref() {
                    SessionType::Send { payload, .. } => assert_eq!(payload, "bool"),
                    _ => panic!("Expected Send"),
                }
            }
            _ => panic!("Expected Recv"),
        }

        assert!(client.is_dual_of(&server));
    }

    #[test]
    fn test_session_type_select_offer_duality() {
        let client = SessionType::Select {
            branches: [
                ("add".into(), SessionType::End),
                ("sub".into(), SessionType::End),
            ]
            .into_iter()
            .collect(),
        };

        let server = client.dual();
        assert!(matches!(server, SessionType::Offer { .. }));
        assert!(client.is_dual_of(&server));
    }

    #[test]
    fn test_session_typing_verdict() {
        let client = SessionType::Send {
            payload: "request".into(),
            continuation: Box::new(SessionType::Recv {
                payload: "response".into(),
                continuation: Box::new(SessionType::End),
            }),
        };
        let server = client.dual();

        let verdict = check_session_types(&client, &server);
        assert!(verdict.well_typed);
        assert!(verdict.duality_preserved);
        assert!(verdict.deadlock_free);
    }

    #[test]
    fn test_pi_free_names() {
        let p = PiProcess::Output {
            channel: "x".into(),
            sent: "y".into(),
            continuation: Box::new(PiProcess::Nil),
        };

        let fns = p.free_names();
        assert!(fns.contains("x"));
        assert!(fns.contains("y"));
    }

    #[test]
    fn test_pi_bound_names() {
        let p = PiProcess::Input {
            channel: "x".into(),
            bound_var: "z".into(),
            continuation: Box::new(PiProcess::Nil),
        };

        let bns = p.bound_names();
        assert!(bns.contains("z"));
        assert!(!p.free_names().contains("z"));
    }

    #[test]
    fn test_pi_restriction_names() {
        let inner = PiProcess::Output {
            channel: "x".into(),
            sent: "y".into(),
            continuation: Box::new(PiProcess::Nil),
        };
        let p = PiProcess::Restriction {
            name: "x".into(),
            process: Box::new(inner),
        };

        assert!(p.free_names().contains("y"));
        assert!(!p.free_names().contains("x"));
        assert!(p.bound_names().contains("x"));
    }

    #[test]
    fn test_csp_refinement() {
        let p = CSPSemantics {
            traces: [
                Trace::empty(),
                Trace::singleton(CSPEvent("a".into())),
                Trace(vec![CSPEvent("a".into()), CSPEvent("b".into())]),
            ]
            .into_iter()
            .collect(),
            alphabet: [CSPEvent("a".into()), CSPEvent("b".into())]
                .into_iter()
                .collect(),
        };

        let q = CSPSemantics {
            traces: [
                Trace::empty(),
                Trace::singleton(CSPEvent("a".into())),
                Trace(vec![CSPEvent("a".into()), CSPEvent("b".into())]),
                Trace(vec![CSPEvent("a".into()), CSPEvent("c".into())]),
            ]
            .into_iter()
            .collect(),
            alphabet: [
                CSPEvent("a".into()),
                CSPEvent("b".into()),
                CSPEvent("c".into()),
            ]
            .into_iter()
            .collect(),
        };

        assert!(p.refines(&q));
        assert!(!q.refines(&p));
    }

    #[test]
    fn test_csp_prefix_closed() {
        let p = CSPSemantics {
            traces: [
                Trace::empty(),
                Trace::singleton(CSPEvent("a".into())),
                Trace(vec![CSPEvent("a".into()), CSPEvent("b".into())]),
            ]
            .into_iter()
            .collect(),
            alphabet: [CSPEvent("a".into()), CSPEvent("b".into())]
                .into_iter()
                .collect(),
        };

        assert!(p.is_prefix_closed());
    }

    #[test]
    fn test_linearizable_simple() {
        let history = ConcurrentHistory {
            operations: vec![
                Operation {
                    thread_id: 0,
                    call_time: 0,
                    return_time: 2,
                    method: "enq".into(),
                    argument: "1".into(),
                    result: "ok".into(),
                },
                Operation {
                    thread_id: 1,
                    call_time: 3,
                    return_time: 5,
                    method: "deq".into(),
                    argument: "".into(),
                    result: "1".into(),
                },
            ],
        };

        let spec = SequentialSpec {
            valid_sequences: [vec![
                ("enq".into(), "1".into(), "ok".into()),
                ("deq".into(), "".into(), "1".into()),
            ]]
            .into_iter()
            .collect(),
        };

        let verdict = check_linearizability(&history, &spec);
        assert!(verdict.is_linearizable);
    }

    #[test]
    fn test_not_linearizable() {
        let history = ConcurrentHistory {
            operations: vec![
                Operation {
                    thread_id: 0,
                    call_time: 5,
                    return_time: 10,
                    method: "enq".into(),
                    argument: "1".into(),
                    result: "ok".into(),
                },
                Operation {
                    thread_id: 1,
                    call_time: 0,
                    return_time: 2,
                    method: "deq".into(),
                    argument: "".into(),
                    result: "1".into(),
                },
            ],
        };

        let spec = SequentialSpec {
            valid_sequences: [vec![
                ("enq".into(), "1".into(), "ok".into()),
                ("deq".into(), "".into(), "1".into()),
            ]]
            .into_iter()
            .collect(),
        };

        let verdict = check_linearizability(&history, &spec);
        assert!(!verdict.is_linearizable);
    }
}
