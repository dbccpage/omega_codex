//! Autopoietic self-reference refusal form (ASRF).
//!
//! Ports `normal_forms/domain/asrf.py` (contract `nf.recursion.asrf`). A
//! caller that certifies the state it just generated is refused: identical
//! hashes, or a directed cycle in the declared call graph through caller and
//! target. The check composes declared hashes and a declared call graph only.

use std::collections::{HashMap, HashSet, VecDeque};

/// Verification result for ASRF.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsrfResult {
    /// `Accept` or `SelfReferenceRefusal`.
    pub terminal: String,
    /// `Preserve` or `Refuse`.
    pub action: String,
    /// Not refused.
    pub admitted: bool,
    /// Detailed status.
    pub status: String,
    /// Why.
    pub reason: String,
    /// A cycle was found.
    pub cycle_detected: bool,
    /// The cycle, when found.
    pub detected_cycle: Option<Vec<String>>,
    /// Caller hash (stripped).
    pub caller_hash: String,
    /// Target hash (stripped).
    pub target_hash: String,
    /// Number of call-graph nodes.
    pub call_graph_nodes: usize,
    /// Number of call-graph links.
    pub call_graph_links: usize,
}

/// A declared call graph.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum CallGraph {
    /// No call graph.
    #[default]
    Absent,
    /// Source to targets, in declaration order.
    Mapping(Vec<(String, Vec<String>)>),
    /// `(source, target)` pairs.
    Pairs(Vec<(String, String)>),
}

struct Context {
    caller: String,
    target: String,
    adjacency: HashMap<String, Vec<String>>,
    links: usize,
}

fn result(ctx: &Context, status: &str, reason: String, cycle: Option<Vec<String>>) -> AsrfResult {
    let refused = status != "Accept";
    AsrfResult {
        terminal: if refused { "SelfReferenceRefusal" } else { "Accept" }.to_string(),
        action: if refused { "Refuse" } else { "Preserve" }.to_string(),
        admitted: !refused,
        status: status.to_string(),
        reason,
        cycle_detected: cycle.is_some(),
        detected_cycle: cycle,
        caller_hash: ctx.caller.clone(),
        target_hash: ctx.target.clone(),
        call_graph_nodes: ctx.adjacency.len(),
        call_graph_links: ctx.links,
    }
}

fn normalize(graph: &CallGraph) -> (HashMap<String, Vec<String>>, usize) {
    let pairs: Vec<(&String, &String)> = match graph {
        CallGraph::Absent => Vec::new(),
        CallGraph::Mapping(m) => m.iter().flat_map(|(s, ts)| ts.iter().map(move |t| (s, t))).collect(),
        CallGraph::Pairs(p) => p.iter().map(|(s, t)| (s, t)).collect(),
    };
    let mut adjacency: HashMap<String, Vec<String>> = HashMap::new();
    let mut links = 0;
    for (s, t) in pairs {
        let (s, t) = (s.trim().to_string(), t.trim().to_string());
        adjacency.entry(s).or_default().push(t.clone());
        adjacency.entry(t).or_default();
        links += 1;
    }
    (adjacency, links)
}

fn find_path(adjacency: &HashMap<String, Vec<String>>, start: &str, goal: &str) -> Option<Vec<String>> {
    if !adjacency.contains_key(start) {
        return None;
    }
    let mut visited: HashSet<String> = HashSet::new();
    let mut queue: VecDeque<Vec<String>> = VecDeque::from([vec![start.to_string()]]);
    while let Some(path) = queue.pop_front() {
        let current = path.last().expect("paths are nonempty").clone();
        if current == goal && path.len() > 1 {
            return Some(path);
        }
        if !visited.insert(current.clone()) {
            continue;
        }
        for next in adjacency.get(&current).map(Vec::as_slice).unwrap_or(&[]) {
            if next == goal {
                let mut p = path.clone();
                p.push(next.clone());
                return Some(p);
            }
            if !visited.contains(next) {
                let mut p = path.clone();
                p.push(next.clone());
                queue.push_back(p);
            }
        }
    }
    None
}

/// ASRF: accept only when the hashes differ and no directed cycle joins caller and target.
pub fn verify_asrf(caller_hash: &str, target_hash: &str, call_graph: &CallGraph) -> AsrfResult {
    if caller_hash.trim().is_empty() || target_hash.trim().is_empty() {
        let ctx = Context {
            caller: caller_hash.to_string(),
            target: target_hash.to_string(),
            adjacency: HashMap::new(),
            links: 0,
        };
        return result(
            &ctx,
            "SelfReferenceRefusal_MalformedDeclaration",
            "Caller and target hashes must be nonempty strings.".to_string(),
            None,
        );
    }
    let (adjacency, links) = normalize(call_graph);
    let ctx = Context { caller: caller_hash.trim().to_string(), target: target_hash.trim().to_string(), adjacency, links };
    let (c, t) = (ctx.caller.clone(), ctx.target.clone());
    if c == t {
        return result(
            &ctx,
            "SelfReferenceRefusal_IdenticalHashes",
            "Caller hash equals target hash: direct self-certification cycle refused.".to_string(),
            Some(vec![c.clone(), t.clone()]),
        );
    }
    if let Some(path) = find_path(&ctx.adjacency, &t, &c) {
        let mut cycle = vec![c.clone()];
        cycle.extend(path);
        let reason = format!("Directed cycle detected through caller and target: {}", cycle.join(" -> "));
        return result(&ctx, "SelfReferenceRefusal_CallGraphCycle", reason, Some(cycle));
    }
    if let Some(path) = find_path(&ctx.adjacency, &c, &c) {
        let reason = format!("Directed self-loop on caller detected: {}", path.join(" -> "));
        return result(&ctx, "SelfReferenceRefusal_CallGraphCycle", reason, Some(path));
    }
    result(
        &ctx,
        "Accept",
        "Caller hash differs from target hash and call graph contains no cycle through caller and target.".to_string(),
        None,
    )
}
