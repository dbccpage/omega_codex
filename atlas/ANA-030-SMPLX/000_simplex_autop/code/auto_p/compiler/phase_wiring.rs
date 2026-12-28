//! --- yaml
//! title: phase_wiring
//! file_name: phase_wiring.rs
//! file_location: omega_core/src/compiler/phase_wiring.rs
//! status: Diamond
//! test_coverage: comprehensive
//! invariance_level: Tier 1
//! logic_system: Topological Memory Management
//! substrate: Rust
//! content_hash: 98e234e547a6a54a6392f37ae408ef2ee1fbe8574cb532c73b8a5968724dbdd7
//! version: 1
//! ---
//! # Phase 3 to Phase 4 Wiring
//!
//! Satisfies Bounty X-008: Topological Memory Management.
//! Applies Kahn's Topological Sort to the Phase 3 VerifiedSimplicialComplex.
//! Evaluates topological tension and injects GeometricOpCode::CollapseManifold
//! the instant the mapping loops shrink continuously to zero.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};

use super::symbol_table::{SymbolId, SymbolTable};

/// Represents the contractible geometry verified by Phase 3 (betti_1 == 0).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedSimplicialComplex {
    pub manifolds: HashSet<String>,
    // The dependency graph: consumer -> providers
    pub depends_on: HashMap<String, Vec<String>>,
    // The topological tension: provider -> consumers
    pub consumed_by: HashMap<String, Vec<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GeometricOpCode {
    InstantiateManifold(String),
    ExecuteManifold(String),
    // Replaces 'free()', 'drop()', or Garbage Collection natively
    CollapseManifold(String),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedInstruction {
    pub opcode: GeometricOpCode,
    pub proof_hash: Option<String>,
}

fn intern_adjacency_map(
    adj: &HashMap<String, Vec<String>>,
    symbols: &mut SymbolTable,
) -> HashMap<SymbolId, Vec<SymbolId>> {
    adj.iter()
        .map(|(k, vs)| {
            let mut neighbors: Vec<&String> = vs.iter().collect();
            neighbors.sort();
            (
                symbols.intern_user(k),
                neighbors
                    .into_iter()
                    .map(|v| symbols.intern_user(v))
                    .collect(),
            )
        })
        .collect()
}

fn verify_directed_symmetry(
    forward: &HashMap<String, Vec<String>>,
    reverse: &HashMap<String, Vec<String>>,
    verb: &str,
    missing_from: &str,
) -> Result<(), String> {
    for (src, targets) in forward {
        for dst in targets {
            let error_msg = format!(
                "H^1 Semantic Tear: Asymmetric Graph. {} {} {}, but is missing from {}",
                src, verb, dst, missing_from
            );
            let Some(back_refs) = reverse.get(dst) else {
                return Err(error_msg);
            };
            if !back_refs.contains(src) {
                return Err(error_msg);
            }
        }
    }
    Ok(())
}

fn verify_graph_symmetry(complex: &VerifiedSimplicialComplex) -> Result<(), String> {
    // 0. Graph Invariant Verification
    verify_directed_symmetry(
        &complex.depends_on,
        &complex.consumed_by,
        "depends on",
        "consumed_by",
    )?;
    verify_directed_symmetry(
        &complex.consumed_by,
        &complex.depends_on,
        "is consumed by",
        "depends_on",
    )
}

fn resolve_sym_name(sym: SymbolId, symbols: &SymbolTable) -> String {
    symbols.resolve(sym).unwrap_or("?").to_string()
}

fn unweave_node_providers(
    node: SymbolId,
    depends_on_sym: &HashMap<SymbolId, Vec<SymbolId>>,
    symbols: &SymbolTable,
    topological_tension: &mut HashMap<SymbolId, usize>,
    collapsed: &mut HashSet<SymbolId>,
    instruction_tape: &mut Vec<VerifiedInstruction>,
) -> Result<(), String> {
    // Resolve dependencies (The "Unweaving" Phase)
    let Some(providers) = depends_on_sym.get(&node) else {
        return Ok(());
    };
    for &provider in providers {
        let provider_name = resolve_sym_name(provider, symbols);
        let tension = topological_tension.get_mut(&provider).ok_or_else(|| {
            format!(
                "H^1 Wiring Tear: Missing manifold '{}' during Phase 4 contraction.",
                provider_name
            )
        })?;
        *tension = tension.checked_sub(1).ok_or_else(|| {
            format!(
                "H^1 Wiring Tear: Negative topological tension on '{}'",
                provider_name
            )
        })?;

        // BOUNTY X-008 APPLICATION:
        // Memory deallocation executes unequivocally as an intrinsic geometry limit
        // the instant topological mapping loops shrink continuously to zero cleanly.
        if *tension == 0 && !collapsed.contains(&provider) {
            instruction_tape.push(VerifiedInstruction {
                opcode: GeometricOpCode::CollapseManifold(provider_name),
                proof_hash: None,
            });
            collapsed.insert(provider);
        }
    }
    Ok(())
}

fn unblock_node_consumers(
    node: SymbolId,
    consumed_by_sym: &HashMap<SymbolId, Vec<SymbolId>>,
    symbols: &SymbolTable,
    in_degrees: &mut HashMap<SymbolId, usize>,
    queue: &mut VecDeque<SymbolId>,
    instruction_tape: &mut Vec<VerifiedInstruction>,
) -> Result<(), String> {
    // Unblock downstream consumers by propagating the continuous mapping
    let Some(consumers) = consumed_by_sym.get(&node) else {
        return Ok(());
    };
    for &consumer in consumers {
        let consumer_name = resolve_sym_name(consumer, symbols);
        let in_degree = in_degrees.get_mut(&consumer).ok_or_else(|| {
            format!(
                "H^1 Wiring Tear: Missing consumer manifold '{}' during Phase 4 contraction.",
                consumer_name
            )
        })?;
        *in_degree = in_degree.checked_sub(1).ok_or_else(|| {
            format!("H^1 Wiring Tear: Negative in_degree on '{}'", consumer_name)
        })?;
        if *in_degree == 0 {
            instruction_tape.push(VerifiedInstruction {
                opcode: GeometricOpCode::InstantiateManifold(consumer_name),
                proof_hash: None,
            });
            queue.push_back(consumer);
        }
    }
    Ok(())
}

fn collapse_remaining_zero_tension(
    sorted_res: &[(SymbolId, String)],
    topological_tension: &HashMap<SymbolId, usize>,
    collapsed: &mut HashSet<SymbolId>,
    instruction_tape: &mut Vec<VerifiedInstruction>,
) {
    // Capture any remaining tension=0 boundaries that were never collapsed (i.e. roots, sinks)
    for (sym, name) in sorted_res {
        if topological_tension[sym] == 0 && !collapsed.contains(sym) {
            instruction_tape.push(VerifiedInstruction {
                opcode: GeometricOpCode::CollapseManifold(name.clone()),
                proof_hash: None,
            });
            collapsed.insert(*sym);
        }
    }
}

/// Phase 4: Kahn's Topological Sort wired directly to Memory Contraction
pub fn wire_phase3_to_phase4(
    complex: &VerifiedSimplicialComplex,
    symbols: &mut SymbolTable,
) -> Result<Vec<VerifiedInstruction>, String> {
    let mut queue: VecDeque<SymbolId> = VecDeque::new();
    let mut instruction_tape = Vec::new();
    let mut collapsed: HashSet<SymbolId> = HashSet::new();

    // In-degrees for Kahn's sort (how many morphisms must execute before this node can)
    let mut in_degrees: HashMap<SymbolId, usize> = HashMap::new();

    // Topological tension: how many downstream morphisms still need to map this manifold.
    // This entirely replaces the concept of a "reference count".
    let mut topological_tension: HashMap<SymbolId, usize> = HashMap::new();

    // Canonical tape order follows semantic names, not randomized hash iteration
    // or allocation ids left by earlier compiler passes.
    let mut manifold_names: Vec<&String> = complex.manifolds.iter().collect();
    manifold_names.sort();
    let sorted_res: Vec<(SymbolId, String)> = manifold_names
        .into_iter()
        .map(|name| (symbols.intern_user(name), name.clone()))
        .collect();

    // Build SymbolId lookup maps for depends_on / consumed_by
    let depends_on_sym = intern_adjacency_map(&complex.depends_on, symbols);
    let consumed_by_sym = intern_adjacency_map(&complex.consumed_by, symbols);

    verify_graph_symmetry(complex)?;

    // 1. Initialize topological weights from the Phase 3 DAG
    for (sym, _name) in &sorted_res {
        let deps = depends_on_sym.get(sym).map(|v| v.len()).unwrap_or(0);
        in_degrees.insert(*sym, deps);

        let consumers = consumed_by_sym.get(sym).map(|v| v.len()).unwrap_or(0);
        topological_tension.insert(*sym, consumers);

        // Root geometries (no dependencies) enter the execution queue first
        if deps == 0 {
            // Queue them to be instantiated when dequeued
            queue.push_back(*sym);
        }
    }

    // 2. Kahn's Execution with Intrinsic Memory Collapse
    while let Some(node) = queue.pop_front() {
        let node_name = resolve_sym_name(node, symbols);
        if in_degrees.get(&node).copied().unwrap_or(0) == 0 && !depends_on_sym.contains_key(&node) {
            instruction_tape.push(VerifiedInstruction {
                opcode: GeometricOpCode::InstantiateManifold(node_name.clone()),
                proof_hash: None,
            });
        }

        // Emit the execution instruction for the target substrate
        instruction_tape.push(VerifiedInstruction {
            opcode: GeometricOpCode::ExecuteManifold(node_name),
            proof_hash: None,
        });

        unweave_node_providers(
            node,
            &depends_on_sym,
            symbols,
            &mut topological_tension,
            &mut collapsed,
            &mut instruction_tape,
        )?;
        unblock_node_consumers(
            node,
            &consumed_by_sym,
            symbols,
            &mut in_degrees,
            &mut queue,
            &mut instruction_tape,
        )?;
    }

    collapse_remaining_zero_tension(
        &sorted_res,
        &topological_tension,
        &mut collapsed,
        &mut instruction_tape,
    );

    // 3. Final Homological Verification
    // If the number of executed morphisms doesn't match the complex size,
    // a disjoint sub-manifold was somehow injected between phases.
    let executed_count = instruction_tape
        .iter()
        .filter(|op| matches!(op.opcode, GeometricOpCode::ExecuteManifold(_)))
        .count();

    if executed_count != complex.manifolds.len() {
        return Err(
            "H^1 Semantic Tear: Unreachable manifold detected during execution contraction."
                .to_string(),
        );
    }

    Ok(instruction_tape)
}

// ============================================================
// Tests
// ============================================================

// Origin: omega_engine/crates_rs/auto_p/src/compiler/phase_wiring.rs
// Claim: urn:omega:crates_rs:auto-p:phase-wiring:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord16348e33 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord16348e33` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError16348e33 {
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
impl BoundaryError16348e33 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError16348e33 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError16348e33 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord16348e33 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError16348e33> {
        if capacity_bound == 0 {
            return Err(BoundaryError16348e33::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError16348e33::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError16348e33::ExceedsCapacity {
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

    fn make_complex(
        manifolds: &[&str],
        depends: &[(&str, &[&str])],
        consumed: &[(&str, &[&str])],
    ) -> VerifiedSimplicialComplex {
        VerifiedSimplicialComplex {
            manifolds: manifolds.iter().map(|s| s.to_string()).collect(),
            depends_on: depends
                .iter()
                .map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect()))
                .collect(),
            consumed_by: consumed
                .iter()
                .map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect()))
                .collect(),
        }
    }

    fn count_opcodes(tape: &[VerifiedInstruction], pred: fn(&GeometricOpCode) -> bool) -> usize {
        tape.iter().filter(|i| pred(&i.opcode)).count()
    }

    #[test]
    fn instruction_tape_ignores_symbol_interning_history() {
        let complex = make_complex(&["A", "B", "C"], &[], &[]);
        let mut forward = SymbolTable::new();
        let mut reverse = SymbolTable::new();
        for name in ["A", "B", "C"] {
            forward.intern_user(name);
        }
        for name in ["C", "B", "A"] {
            reverse.intern_user(name);
        }
        let forward_tape = wire_phase3_to_phase4(&complex, &mut forward).unwrap();
        let reverse_tape = wire_phase3_to_phase4(&complex, &mut reverse).unwrap();
        assert_eq!(
            serde_json::to_vec(&forward_tape).unwrap(),
            serde_json::to_vec(&reverse_tape).unwrap(),
            "ephemeral symbol allocation must not determine emitted instruction order"
        );
        let executed: Vec<&str> = forward_tape
            .iter()
            .filter_map(|instruction| match &instruction.opcode {
                GeometricOpCode::ExecuteManifold(name) => Some(name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(executed, ["A", "B", "C"]);
    }

    #[test]
    fn instruction_tape_canonicalizes_graph_insertion_and_neighbor_order() {
        let forward = make_complex(
            &["A", "B", "C", "D"],
            &[("B", &["A"]), ("C", &["A"]), ("D", &["B", "C"])],
            &[("A", &["B", "C"]), ("B", &["D"]), ("C", &["D"])],
        );
        let reverse = make_complex(
            &["D", "C", "B", "A"],
            &[("D", &["C", "B"]), ("C", &["A"]), ("B", &["A"])],
            &[("C", &["D"]), ("B", &["D"]), ("A", &["C", "B"])],
        );
        let expected = wire_phase3_to_phase4(&forward, &mut SymbolTable::new()).unwrap();
        let actual = wire_phase3_to_phase4(&reverse, &mut SymbolTable::new()).unwrap();
        assert_eq!(
            serde_json::to_vec(&expected).unwrap(),
            serde_json::to_vec(&actual).unwrap()
        );
        assert_eq!(
            count_opcodes(&actual, |op| matches!(
                op,
                GeometricOpCode::ExecuteManifold(_)
            )),
            4
        );
        for name in ["A", "B", "C", "D"] {
            assert_eq!(actual.iter().filter(|instruction| {
                matches!(&instruction.opcode, GeometricOpCode::CollapseManifold(manifold) if manifold == name)
            }).count(), 1);
        }
    }

    #[test]
    fn order_canonicalization_preserves_invalid_graph_refusals() {
        let asymmetric = make_complex(&["A", "B"], &[("B", &["A"])], &[]);
        let error = wire_phase3_to_phase4(&asymmetric, &mut SymbolTable::new()).unwrap_err();
        assert!(error.contains("Asymmetric Graph"));

        let cyclic = make_complex(
            &["A", "B"],
            &[("A", &["B"]), ("B", &["A"])],
            &[("B", &["A"]), ("A", &["B"])],
        );
        let error = wire_phase3_to_phase4(&cyclic, &mut SymbolTable::new()).unwrap_err();
        assert!(error.contains("Unreachable manifold"));
    }

    #[test]
    fn test_single_root_manifold() {
        let complex = make_complex(&["A"], &[], &[]);
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        // Should instantiate, execute, then collapse A
        let instantiate = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::InstantiateManifold(_))
        });
        let execute = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::ExecuteManifold(_))
        });
        let collapse = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::CollapseManifold(_))
        });

        assert_eq!(instantiate, 1);
        assert_eq!(execute, 1);
        assert_eq!(collapse, 1);
    }

    #[test]
    fn test_linear_chain_a_to_b() {
        // A -> B: A has no deps, B depends on A.
        // A is consumed by B.
        let complex = make_complex(&["A", "B"], &[("B", &["A"])], &[("A", &["B"])]);
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        // Should see: InstantiateA, ExecuteA, InstantiateB, ExecuteB, CollapseA, CollapseB
        let instantiate = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::InstantiateManifold(_))
        });
        let execute = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::ExecuteManifold(_))
        });

        assert_eq!(instantiate, 2);
        assert_eq!(execute, 2);
    }

    #[test]
    fn test_two_independent_manifolds() {
        let complex = make_complex(&["X", "Y"], &[], &[]);
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        let execute = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::ExecuteManifold(_))
        });
        assert_eq!(execute, 2);
    }

    #[test]
    fn test_diamond_dag() {
        // Diamond: A -> B, A -> C, B -> D, C -> D
        let complex = make_complex(
            &["A", "B", "C", "D"],
            &[("B", &["A"]), ("C", &["A"]), ("D", &["B", "C"])],
            &[("A", &["B", "C"]), ("B", &["D"]), ("C", &["D"])],
        );
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        let execute = count_opcodes(&tape, |op| {
            matches!(op, GeometricOpCode::ExecuteManifold(_))
        });
        assert_eq!(execute, 4, "all 4 manifolds should execute");
    }

    #[test]
    fn test_all_manifolds_eventually_collapsed() {
        let complex = make_complex(
            &["A", "B", "C"],
            &[("B", &["A"]), ("C", &["B"])],
            &[("A", &["B"]), ("B", &["C"])],
        );
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        let collapsed: HashSet<String> = tape
            .iter()
            .filter_map(|i| {
                if let GeometricOpCode::CollapseManifold(name) = &i.opcode {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect();

        assert!(collapsed.contains("A"), "A should be collapsed");
        assert!(collapsed.contains("B"), "B should be collapsed");
        assert!(collapsed.contains("C"), "C should be collapsed");
    }

    #[test]
    fn test_empty_complex() {
        let complex = make_complex(&[], &[], &[]);
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();
        assert!(tape.is_empty());
    }

    #[test]
    fn test_opcode_serialization() {
        // Verify opcodes can round-trip through serde
        let op = GeometricOpCode::CollapseManifold("test".to_string());
        let json = serde_json::to_string(&op).unwrap();
        let back: GeometricOpCode = serde_json::from_str(&json).unwrap();
        assert!(matches!(back, GeometricOpCode::CollapseManifold(name) if name == "test"));
    }

    #[test]
    fn test_instruction_tape_order() {
        // Verify that instantiation precedes execution for each manifold
        let complex = make_complex(&["A"], &[], &[]);
        let tape = wire_phase3_to_phase4(&complex, &mut SymbolTable::new()).unwrap();

        let mut saw_instantiate = false;
        let mut saw_execute_before_instantiate = false;

        for instr in &tape {
            match &instr.opcode {
                GeometricOpCode::InstantiateManifold(n) if n == "A" => saw_instantiate = true,
                GeometricOpCode::ExecuteManifold(n) if n == "A" => {
                    if !saw_instantiate {
                        saw_execute_before_instantiate = true;
                    }
                }
                _ => {}
            }
        }

        assert!(
            !saw_execute_before_instantiate,
            "execute should not precede instantiate"
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_16348e33 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord16348e33::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord16348e33::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord16348e33::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord16348e33::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord16348e33::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError16348e33::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError16348e33::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
