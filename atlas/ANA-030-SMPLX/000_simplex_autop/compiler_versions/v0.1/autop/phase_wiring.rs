//! CRITICAL BOUNDARY:
//! This module previously implemented execution scheduling and validation.
//! It is now restricted to structural diagnostics only.
//! It MUST NOT:
//!   - define execution order
//!   - emit instruction tapes
//!   - accept/reject states
//!   - act as evaluator or engine

use super::symbol_table::{SymbolId, SymbolTable};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedSimplicialComplex {
    pub manifolds: HashSet<String>,
    pub depends_on: HashMap<String, Vec<String>>,
    pub consumed_by: HashMap<String, Vec<String>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GeometricOpCode {
    InstantiateManifold(String),
    ExecuteManifold(String),
    CollapseManifold(String),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedInstruction {
    pub opcode: GeometricOpCode,
    pub proof_hash: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct GraphReport {
    pub errors: Vec<String>,
    pub unreachable_manifolds: bool,
    pub topological_tension: HashMap<SymbolId, usize>,
    pub in_degrees: HashMap<SymbolId, usize>,
}

pub fn analyze_phase3_structure(
    complex: &VerifiedSimplicialComplex,
    symbols: &mut SymbolTable,
) -> GraphReport {
    let mut report = GraphReport::default();

    let mut in_degrees: HashMap<SymbolId, usize> = HashMap::new();
    let mut topological_tension: HashMap<SymbolId, usize> = HashMap::new();
    let mut sorted_res: Vec<(SymbolId, String)> = complex
        .manifolds
        .iter()
        .map(|name| (symbols.intern_user(name), name.clone()))
        .collect();
    sorted_res.sort_by_key(|(sym, _)| *sym);

    // Build SymbolId lookup maps for depends_on / consumed_by
    let depends_on_sym: HashMap<SymbolId, Vec<SymbolId>> = complex
        .depends_on
        .iter()
        .map(|(k, vs)| {
            (
                symbols.intern_user(k),
                vs.iter().map(|v| symbols.intern_user(v)).collect(),
            )
        })
        .collect();
    let consumed_by_sym: HashMap<SymbolId, Vec<SymbolId>> = complex
        .consumed_by
        .iter()
        .map(|(k, vs)| {
            (
                symbols.intern_user(k),
                vs.iter().map(|v| symbols.intern_user(v)).collect(),
            )
        })
        .collect();

    // 0. Graph Invariant Verification (Observational only)
    for (consumer, providers) in &complex.depends_on {
        for provider in providers {
            let error_msg = format!("H^1 Semantic Tear: Asymmetric Graph. {} depends on {}, but is missing from consumed_by", consumer, provider);
            match complex.consumed_by.get(provider) {
                Some(consumers) => {
                    if !consumers.contains(consumer) {
                        report.errors.push(error_msg);
                    }
                }
                None => {
                    report.errors.push(error_msg);
                }
            }
        }
    }

    for (provider, consumers) in &complex.consumed_by {
        for consumer in consumers {
            let error_msg = format!("H^1 Semantic Tear: Asymmetric Graph. {} is consumed by {}, but is missing from depends_on", provider, consumer);
            match complex.depends_on.get(consumer) {
                Some(providers) => {
                    if !providers.contains(provider) {
                        report.errors.push(error_msg);
                    }
                }
                None => {
                    report.errors.push(error_msg);
                }
            }
        }
    }

    // 1. Initialize topological weights from the Phase 3 DAG
    for (sym, _name) in &sorted_res {
        let deps = depends_on_sym.get(sym).map(|v| v.len()).unwrap_or(0);
        in_degrees.insert(*sym, deps);

        let consumers = consumed_by_sym.get(sym).map(|v| v.len()).unwrap_or(0);
        topological_tension.insert(*sym, consumers);
    }

    report.topological_tension = topological_tension;
    report.in_degrees = in_degrees;

    // Check for unreachable manifolds
    // We do a simple structural check: a manifold is unreachable if it has dependencies but no path from any root.
    // For pure observation without execution, we verify if there's any orphaned component.
    let mut visited = HashSet::new();
    let mut stack = Vec::new();

    // Find all roots
    for (sym, _name) in &sorted_res {
        if report.in_degrees.get(sym).copied().unwrap_or(0) == 0 {
            stack.push(*sym);
        }
    }

    while let Some(node) = stack.pop() {
        if visited.insert(node) {
            if let Some(consumers) = consumed_by_sym.get(&node) {
                for consumer in consumers {
                    stack.push(*consumer);
                }
            }
        }
    }

    if visited.len() != complex.manifolds.len() {
        report.unreachable_manifolds = true;
    } else {
        report.unreachable_manifolds = false;
    }

    report
}

// ============================================================
// Tests
// ============================================================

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

    #[test]
    fn test_single_root_manifold_analysis() {
        let complex = make_complex(&["A"], &[], &[]);
        let report = analyze_phase3_structure(&complex, &mut SymbolTable::new());

        assert!(report.errors.is_empty());
        assert!(!report.unreachable_manifolds);
    }

    #[test]
    fn test_asymmetric_graph_tear() {
        // A depends on B, but B is not consumed by A
        let complex = make_complex(&["A", "B"], &[("A", &["B"])], &[]);
        let report = analyze_phase3_structure(&complex, &mut SymbolTable::new());

        assert_eq!(report.errors.len(), 1);
        assert!(report.errors[0].contains("Asymmetric Graph"));
    }

    #[test]
    fn test_unreachable_components() {
        // A -> B cycle with no root, but complex has C as root.
        // C is separate. A and B will not be visited from roots since they have in_degree > 0.
        let complex = make_complex(
            &["A", "B", "C"],
            &[("A", &["B"]), ("B", &["A"])],
            &[("A", &["B"]), ("B", &["A"])],
        );
        let report = analyze_phase3_structure(&complex, &mut SymbolTable::new());

        // Cycle makes them unreachable from roots
        assert!(report.unreachable_manifolds);
    }

    #[test]
    fn test_empty_complex() {
        let complex = make_complex(&[], &[], &[]);
        let report = analyze_phase3_structure(&complex, &mut SymbolTable::new());
        assert!(report.errors.is_empty());
        assert!(!report.unreachable_manifolds);
    }

    #[test]
    fn test_opcode_serialization() {
        // Verify opcodes can round-trip through serde
        let op = GeometricOpCode::CollapseManifold("test".to_string());
        let json = serde_json::to_string(&op).unwrap();
        let back: GeometricOpCode = serde_json::from_str(&json).unwrap();
        assert!(matches!(back, GeometricOpCode::CollapseManifold(name) if name == "test"));
    }
}
