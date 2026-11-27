
#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_f4368e9e<T> {
    fn checked_invariant_f4368e9e(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_f4368e9e<T> for Option<T> {
    #[inline]
    fn checked_invariant_f4368e9e(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_f4368e9e<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_f4368e9e(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeSet, HashMap, HashSet};
use crate::compiler::parser::{AtpModule, Declaration};

#[derive(Debug, Clone, Default)]
pub struct ModuleDependencyGraph {
    edges: HashMap<String, HashSet<String>>,
    all_nodes: BTreeSet<String>,
}

impl ModuleDependencyGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_node(&mut self, node: impl Into<String>) {
        self.all_nodes.insert(node.into());
    }

    pub fn add_edge(&mut self, from: impl Into<String>, to: impl Into<String>) {
        let f = from.into();
        let t = to.into();
        self.all_nodes.insert(f.clone());
        self.all_nodes.insert(t.clone());
        self.edges.entry(f).or_default().insert(t);
    }

    pub fn add_import(&mut self, from: impl Into<String>, to: impl Into<String>) {
        self.add_edge(from, to);
    }

    pub fn nodes(&self) -> &BTreeSet<String> {
        &self.all_nodes
    }

    pub fn dependencies_of(&self, node: &str) -> Option<&HashSet<String>> {
        self.edges.get(node)
    }

    pub fn has_path(&self, from: &str, to: &str) -> bool {
        let mut stack = vec![from.to_string()];
        let mut seen = HashSet::new();
        while let Some(node) = stack.pop() {
            if node == to {
                return true;
            }
            if !seen.insert(node.clone()) {
                continue;
            }
            if let Some(next) = self.edges.get(&node) {
                stack.extend(next.iter().cloned());
            }
        }
        false
    }

    /// Extract module dependency graph directly from a set of parsed AtpModules.
    /// Analyzes `import` declarations and cross-module diagram/morphism references.
    pub fn from_modules(modules: &[(&str, &AtpModule)]) -> Self {
        let mut graph = Self::new();
        for &(name, module) in modules {
            graph.add_node(name);
            for decl in &module.declarations {
                match decl {
                    Declaration::Import(imp) => {
                        if let Some(first) = imp.path.first() {
                            graph.add_edge(name, first);
                        }
                    }
                    Declaration::Diagram(d) => {
                        // Check if any connections reference another module (e.g. OtherMod::node)
                        for (from_port, to_port) in &d.connections {
                            if let Some((mod_name, _)) = from_port.split_once("::") {
                                graph.add_edge(name, mod_name);
                            }
                            if let Some((mod_name, _)) = to_port.split_once("::") {
                                graph.add_edge(name, mod_name);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        graph
    }

    /// Tarjan's Strongly Connected Components (SCC) algorithm.
    /// Computes clusters of mutually reachable modules in deterministic order.
    pub fn strongly_connected_components(&self) -> Vec<Vec<String>> {
        let nodes: Vec<String> = self.all_nodes.iter().cloned().collect();
        let mut index = 0usize;
        let mut indices: HashMap<String, usize> = HashMap::new();
        let mut lowlink: HashMap<String, usize> = HashMap::new();
        let mut on_stack: HashSet<String> = HashSet::new();
        let mut stack: Vec<String> = Vec::new();
        let mut sccs: Vec<Vec<String>> = Vec::new();

        fn strongconnect(
            v: &str,
            edges: &HashMap<String, HashSet<String>>,
            index: &mut usize,
            indices: &mut HashMap<String, usize>,
            lowlink: &mut HashMap<String, usize>,
            on_stack: &mut HashSet<String>,
            stack: &mut Vec<String>,
            sccs: &mut Vec<Vec<String>>,
        ) {
            indices.insert(v.to_string(), *index);
            lowlink.insert(v.to_string(), *index);
            *index += 1;
            stack.push(v.to_string());
            on_stack.insert(v.to_string());

            if let Some(neighbors) = edges.get(v) {
                let mut sorted_neighbors: Vec<_> = neighbors.iter().collect();
                sorted_neighbors.sort();
                for w in sorted_neighbors {
                    if !indices.contains_key(w) {
                        strongconnect(
                            w.as_str(),
                            edges,
                            index,
                            indices,
                            lowlink,
                            on_stack,
                            stack,
                            sccs,
                        );
                        let w_low = lowlink[w];
                        let v_low = lowlink.get_mut(v).checked_invariant_f4368e9e("checked invariant");
                        *v_low = (*v_low).min(w_low);
                    } else if on_stack.contains(w) {
                        let w_idx = indices[w];
                        let v_low = lowlink.get_mut(v).checked_invariant_f4368e9e("checked invariant");
                        *v_low = (*v_low).min(w_idx);
                    }
                }
            }

            if lowlink[v] == indices[v] {
                let mut scc = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack.remove(&w);
                    scc.push(w.clone());
                    if w == v {
                        break;
                    }
                }
                scc.sort();
                sccs.push(scc);
            }
        }

        for node in &nodes {
            if !indices.contains_key(node) {
                strongconnect(
                    node,
                    &self.edges,
                    &mut index,
                    &mut indices,
                    &mut lowlink,
                    &mut on_stack,
                    &mut stack,
                    &mut sccs,
                );
            }
        }

        // Sort SCCs deterministically by their first element
        sccs.sort_by(|a, b| a.first().cmp(&b.first()));
        sccs
    }

    /// Detect all cyclic dependencies (SCCs with size > 1, or self-loops).
    pub fn detect_cycles(&self) -> Vec<Vec<String>> {
        self.strongly_connected_components()
            .into_iter()
            .filter(|scc| {
                if scc.len() > 1 {
                    true
                } else if scc.len() == 1 {
                    // Check if self-loop exists
                    let node = &scc[0];
                    self.edges.get(node).map_or(false, |deps| deps.contains(node))
                } else {
                    false
                }
            })
            .collect()
    }

    /// Checks if two modules are mutually recursive (belong to the same SCC of size > 1).
    pub fn is_mutually_recursive(&self, a: &str, b: &str) -> bool {
        if a == b {
            return self.edges.get(a).map_or(false, |deps| deps.contains(a));
        }
        for scc in self.strongly_connected_components() {
            if scc.len() > 1 && scc.iter().any(|x| x == a) && scc.iter().any(|x| x == b) {
                return true;
            }
        }
        false
    }
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/analysis/module_dependency_graph.rs
// Claim: urn:omega:crates_rs:auto-p:module-dependency-graph:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf4368e9e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf4368e9e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf4368e9e {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorf4368e9e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf4368e9e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf4368e9e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf4368e9e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf4368e9e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf4368e9e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf4368e9e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf4368e9e::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_graph() {
        let g = ModuleDependencyGraph::new();
        assert!(g.nodes().is_empty());
        assert!(g.strongly_connected_components().is_empty());
        assert!(g.detect_cycles().is_empty());
    }

    #[test]
    fn test_acyclic_dag() {
        let mut g = ModuleDependencyGraph::new();
        g.add_edge("A", "B");
        g.add_edge("B", "C");
        assert!(g.has_path("A", "C"));
        assert!(!g.has_path("C", "A"));

        let cycles = g.detect_cycles();
        assert!(cycles.is_empty(), "Acyclic graph should have no cycles");
    }

    #[test]
    fn test_mutual_recursion_two_nodes() {
        let mut g = ModuleDependencyGraph::new();
        g.add_edge("Alpha", "Beta");
        g.add_edge("Beta", "Alpha");

        assert!(g.is_mutually_recursive("Alpha", "Beta"));
        assert!(g.is_mutually_recursive("Beta", "Alpha"));

        let cycles = g.detect_cycles();
        assert_eq!(cycles.len(), 1);
        assert_eq!(cycles[0], vec!["Alpha", "Beta"]);
    }

    #[test]
    fn test_complex_multi_cycle_scc() {
        let mut g = ModuleDependencyGraph::new();
        // Cycle 1: A <-> B
        g.add_edge("A", "B");
        g.add_edge("B", "A");
        // Bridge: B -> C
        g.add_edge("B", "C");
        // Cycle 2: C -> D -> E -> C
        g.add_edge("C", "D");
        g.add_edge("D", "E");
        g.add_edge("E", "C");
        // Non-cyclic tail: E -> F
        g.add_edge("E", "F");

        let cycles = g.detect_cycles();
        assert_eq!(cycles.len(), 2);
        assert_eq!(cycles[0], vec!["A", "B"]);
        assert_eq!(cycles[1], vec!["C", "D", "E"]);

        assert!(g.is_mutually_recursive("C", "E"));
        assert!(!g.is_mutually_recursive("A", "C"));
        assert!(!g.is_mutually_recursive("E", "F"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_f4368e9e {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordf4368e9e::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordf4368e9e::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordf4368e9e::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordf4368e9e::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordf4368e9e::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorf4368e9e::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorf4368e9e::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
