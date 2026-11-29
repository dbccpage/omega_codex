//! Autopoietic self-reference refusal form (ASRF).
//!
//! Compares trimmed declared hashes and checks the declared call graph for cycles.
//! Full ASRF guard evidence also includes authenticated producer/evaluator roles
//! and a target digest bound to the evaluated artifact.

use std::collections::{HashMap, HashSet};

/// Verification result for ASRF.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsrfResult {
    /// `Accept` or `SelfReferenceRefusal`.
    pub terminal: String,
    /// `Preserve` or `Refuse`.
    pub action: String,
    /// The declared-hash and graph screen passed.
    pub admitted: bool,
    /// Detailed status.
    pub status: String,
    /// Why.
    pub reason: String,
    /// A directed cycle witness was found in the declared graph.
    pub cycle_detected: bool,
    /// A closed path of graph edges when a cycle is detected.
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

fn find_cycle(adjacency: &HashMap<String, Vec<String>>) -> Option<Vec<String>> {
    let mut roots: Vec<&str> = adjacency.keys().map(String::as_str).collect();
    roots.sort_unstable();
    let mut visited = HashSet::new();
    let mut active_positions = HashMap::new();
    let mut stack = Vec::new();
    for root in roots {
        if !visited.insert(root) {
            continue;
        }
        active_positions.insert(root, 0);
        stack.push((root, 0));
        while let Some((node, next_index)) = stack.pop() {
            let neighbors = &adjacency[node];
            if next_index == neighbors.len() {
                active_positions.remove(node);
                continue;
            }
            let next = neighbors[next_index].as_str();
            stack.push((node, next_index + 1));
            if let Some(&start) = active_positions.get(next) {
                let mut cycle: Vec<String> =
                    stack[start..].iter().map(|(ancestor, _)| (*ancestor).to_string()).collect();
                cycle.push(next.to_string());
                return Some(cycle);
            }
            if visited.insert(next) {
                active_positions.insert(next, stack.len());
                stack.push((next, 0));
            }
        }
    }
    None
}

/// ASRF declared-hash and graph screen: unequal hashes and an acyclic call graph.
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
    let (c, t) = (&ctx.caller, &ctx.target);
    if c == t {
        return result(
            &ctx,
            "SelfReferenceRefusal_IdenticalHashes",
            "Caller hash equals target hash: identical declarations refused.".to_string(),
            None,
        );
    }
    if let Some(cycle) = find_cycle(&ctx.adjacency) {
        let reason = format!("Directed cycle detected in declared call graph: {}", cycle.join(" -> "));
        return result(&ctx, "SelfReferenceRefusal_CallGraphCycle", reason, Some(cycle));
    }
    result(
        &ctx,
        "Accept",
        "Caller hash differs from target hash and the declared call graph is acyclic.".to_string(),
        None,
    )
}
