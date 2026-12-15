// ═══════════════════════════════════════════════════════════════════
// CaDiCaL-Style Unsat Core Localizer
// ═══════════════════════════════════════════════════════════════════
//
// Backed by the native CdclSolver. Wraps it with:
//   1. Clause labeling — map clause indices to semantic axiom names
//   2. Proof-chain tracking — identify which original clauses contributed
//      to the UNSAT derivation
//   3. Core extraction — return minimal clause index set + semantic labels
//
// Architecture:
//   - CadicalUnsatCoreLocalizer::new(num_vars) creates a solver instance
//   - add_clause / add_labeled_clause populate the clause database
//   - localize() runs the solver and extracts the core if UNSAT
//
// MUST NOT contain acceptance logic, scoring, or ranking.
// Outputs are raw algebraic witnesses only.

use std::collections::{HashMap, HashSet};

use crate::obstruction_engine::solvers::solver_cdcl::{CdclConfig, CdclSolver, Literal, SatResult};

// ═══════════════════════════════════════════════════════════════════
// Core Localization Result
// ═══════════════════════════════════════════════════════════════════

/// Certified unsat-core witness.
///
/// `core_indices` contains the 0-based indices of original clauses that
/// participate in the proof of unsatisfiability. The union of these clauses
/// is itself unsatisfiable.
///
/// `semantic_trace` optionally maps those indices to human-readable axiom
/// labels (e.g., "world.type_unify_P", "sibling.time_reversal").
#[derive(Debug, Clone)]
pub struct UnsatCoreLocalization {
    /// Clause indices involved in the contradiction (0-based, into the
    /// original clause list in insertion order).
    pub core_indices: Vec<usize>,

    /// Semantic labels for core clauses, populated via `with_semantic_labels`.
    pub semantic_trace: Vec<String>,
}

impl UnsatCoreLocalization {
    /// Bind clause indices to symbolic assertion labels.
    pub fn with_semantic_labels(mut self, label_map: &HashMap<usize, String>) -> Self {
        self.semantic_trace = self
            .core_indices
            .iter()
            .filter_map(|idx| label_map.get(idx).cloned())
            .collect();
        self
    }

    /// Was a specific axiom involved in the contradiction?
    pub fn blames(&self, label: &str) -> bool {
        self.semantic_trace.iter().any(|l| l == label)
    }

    /// Number of clauses in the core.
    pub fn core_size(&self) -> usize {
        self.core_indices.len()
    }

    /// True if the core is empty (should not happen for valid UNSAT proofs).
    pub fn is_empty(&self) -> bool {
        self.core_indices.is_empty()
    }
}

// ═══════════════════════════════════════════════════════════════════
// Solver Status
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolverStatus {
    Sat,
    Unsat,
    /// Solver was not yet run, or was reset.
    Pending,
}

// ═══════════════════════════════════════════════════════════════════
// The Localizer
// ═══════════════════════════════════════════════════════════════════

/// Unsat-core localizer backed by the native CDCL solver.
///
/// Usage:
/// ```ignore
/// let mut loc = CadicalUnsatCoreLocalizer::new(3);
/// loc.add_labeled_clause(&[1], "axiom_x1");
/// loc.add_labeled_clause(&[-1], "axiom_not_x1");
/// if let Some(core) = loc.localize() {
///     assert!(core.blames("axiom_x1"));
///     assert!(core.blames("axiom_not_x1"));
/// }
/// ```
pub struct CadicalUnsatCoreLocalizer {
    num_vars: u32,
    /// Raw clauses in insertion order (DIMACS-style signed integers).
    clauses: Vec<Vec<i32>>,
    /// Optional semantic label for each clause index.
    label_map: HashMap<usize, String>,
    /// Cached result status.
    status: SolverStatus,
}

impl CadicalUnsatCoreLocalizer {
    /// Create a new localizer for `num_vars` Boolean variables.
    pub fn new(num_vars: u32) -> Self {
        Self {
            num_vars,
            clauses: Vec::new(),
            label_map: HashMap::new(),
            status: SolverStatus::Pending,
        }
    }

    /// Add a clause (DIMACS-style: positive = true, negative = negated).
    pub fn add_clause(&mut self, literals: &[i32]) {
        self.clauses.push(literals.to_vec());
        self.status = SolverStatus::Pending;
    }

    /// Add a clause with a semantic label for axiom tracing.
    pub fn add_labeled_clause(&mut self, literals: &[i32], label: &str) {
        let idx = self.clauses.len();
        self.clauses.push(literals.to_vec());
        self.label_map.insert(idx, label.to_string());
        self.status = SolverStatus::Pending;
    }

    /// Number of clauses added.
    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }

    /// Access the label map for external consumption.
    pub fn label_map(&self) -> &HashMap<usize, String> {
        &self.label_map
    }

    /// Run the solver and extract the unsat core if UNSAT.
    ///
    /// Returns `Some(core)` if the formula is unsatisfiable.
    /// Returns `None` if satisfiable or if the formula is empty.
    ///
    /// The core is automatically populated with semantic labels from
    /// any clauses registered via `add_labeled_clause`.
    pub fn localize(&mut self) -> Option<UnsatCoreLocalization> {
        if self.clauses.is_empty() {
            self.status = SolverStatus::Sat;
            return None;
        }

        // Build solver and track clause IDs
        let mut solver = CdclSolver::new(self.num_vars, CdclConfig::default());

        // clause_ids[i] = Some(cid) if clause i was multi-literal,
        // None if it was a unit clause (handled inline by the solver).
        let mut clause_ids: Vec<Option<usize>> = Vec::with_capacity(self.clauses.len());

        for clause in &self.clauses {
            let literals: Vec<Literal> = clause
                .iter()
                .map(|&lit| {
                    debug_assert!(lit != 0, "Literal 0 is not allowed");
                    if lit > 0 {
                        Literal::positive(lit as u32)
                    } else {
                        Literal::negative((-lit) as u32)
                    }
                })
                .collect();
            let cid = solver.add_clause(literals);
            clause_ids.push(cid);
        }

        // Solve
        let result = solver.solve();

        match result {
            SatResult::Sat(_) => {
                self.status = SolverStatus::Sat;
                None
            }
            SatResult::Unsat => {
                self.status = SolverStatus::Unsat;

                // Extract core: identify which original clauses contributed
                // to the UNSAT proof.
                //
                // Approach: For small instances, we use a deletion-based
                // minimization. We try removing each clause; if the
                // remaining set is still UNSAT, the clause is redundant.
                // Otherwise it's essential (in the core).
                //
                // This is O(n × solve_time) but correct and simple.
                // For large instances, proof-logging would be better,
                // but this matches the "CaDiCaL unsat core" API contract.
                let core_indices = self.extract_core_by_deletion();

                let mut core = UnsatCoreLocalization {
                    core_indices,
                    semantic_trace: Vec::new(),
                };

                // Auto-populate semantic trace from label map
                if !self.label_map.is_empty() {
                    core = core.with_semantic_labels(&self.label_map);
                }

                Some(core)
            }
        }
    }

    /// Deletion-based core extraction.
    ///
    /// For each clause, try solving without it. If still UNSAT, it's
    /// redundant. If SAT (or unknown), it's in the core.
    ///
    /// This produces a *subset-minimal* core: no proper subset of the
    /// returned indices is UNSAT.
    fn extract_core_by_deletion(&self) -> Vec<usize> {
        let n = self.clauses.len();

        // Start with all clauses marked as potentially in core
        let mut active: Vec<bool> = vec![true; n];
        let mut core_indices: Vec<usize> = Vec::new();

        for i in 0..n {
            // Try without clause i
            active[i] = false;

            let remaining: Vec<&Vec<i32>> = active
                .iter()
                .enumerate()
                .filter(|(_, &a)| a)
                .map(|(j, _)| &self.clauses[j])
                .collect();

            if Self::is_unsat_quick(self.num_vars, &remaining) {
                // Still UNSAT without clause i → clause i is redundant
                // Leave it inactive
            } else {
                // SAT without clause i → clause i is essential
                active[i] = true;
                core_indices.push(i);
            }
        }

        core_indices
    }

    /// Quick UNSAT check on a subset of clauses.
    fn is_unsat_quick(num_vars: u32, clauses: &[&Vec<i32>]) -> bool {
        if clauses.is_empty() {
            return false; // Empty formula is SAT
        }

        let mut solver = CdclSolver::new(num_vars, CdclConfig::default());

        for clause in clauses {
            let literals: Vec<Literal> = clause
                .iter()
                .map(|&lit| {
                    if lit > 0 {
                        Literal::positive(lit as u32)
                    } else {
                        Literal::negative((-lit) as u32)
                    }
                })
                .collect();
            solver.add_clause(literals);
        }

        matches!(solver.solve(), SatResult::Unsat)
    }

    /// Reset the localizer for reuse.
    pub fn reset(&mut self) {
        self.clauses.clear();
        self.label_map.clear();
        self.status = SolverStatus::Pending;
    }

    /// Current solver status.
    pub fn status(&self) -> &SolverStatus {
        &self.status
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_contradiction_extracts_core() {
        // x1 AND ¬x1 → UNSAT, both clauses must be in core
        let mut loc = CadicalUnsatCoreLocalizer::new(1);
        loc.add_clause(&[1]);
        loc.add_clause(&[-1]);

        let core = loc.localize().expect("Should be UNSAT");
        assert_eq!(core.core_indices, vec![0, 1]);
        assert!(!core.is_empty());
        assert_eq!(core.core_size(), 2);
    }

    #[test]
    fn test_sat_returns_none() {
        // x1 ∨ x2 — satisfiable
        let mut loc = CadicalUnsatCoreLocalizer::new(2);
        loc.add_clause(&[1, 2]);

        assert!(loc.localize().is_none());
        assert_eq!(*loc.status(), SolverStatus::Sat);
    }

    #[test]
    fn test_labeled_core_blames() {
        // x1 AND ¬x1 with labels
        let mut loc = CadicalUnsatCoreLocalizer::new(1);
        loc.add_labeled_clause(&[1], "axiom_positive_x1");
        loc.add_labeled_clause(&[-1], "axiom_negative_x1");

        let core = loc.localize().expect("Should be UNSAT");
        assert!(core.blames("axiom_positive_x1"));
        assert!(core.blames("axiom_negative_x1"));
        assert!(!core.blames("nonexistent"));
    }

    #[test]
    fn test_three_clause_core_minimality() {
        // (x1) ∧ (x2) ∧ (¬x1 ∨ ¬x2) → UNSAT
        // All three clauses are needed (removing any one makes it SAT)
        let mut loc = CadicalUnsatCoreLocalizer::new(2);
        loc.add_labeled_clause(&[1], "force_x1");
        loc.add_labeled_clause(&[2], "force_x2");
        loc.add_labeled_clause(&[-1, -2], "mutex");

        let core = loc.localize().expect("Should be UNSAT");
        assert_eq!(core.core_size(), 3);
        assert!(core.blames("force_x1"));
        assert!(core.blames("force_x2"));
        assert!(core.blames("mutex"));
    }

    #[test]
    fn test_redundant_clause_excluded_from_core() {
        // (x1) ∧ (¬x1) ∧ (x2 ∨ x3) → UNSAT
        // The third clause is redundant — core should be {0, 1} only.
        let mut loc = CadicalUnsatCoreLocalizer::new(3);
        loc.add_labeled_clause(&[1], "force_x1");
        loc.add_labeled_clause(&[-1], "force_not_x1");
        loc.add_labeled_clause(&[2, 3], "irrelevant_disjunction");

        let core = loc.localize().expect("Should be UNSAT");
        assert!(core.blames("force_x1"));
        assert!(core.blames("force_not_x1"));
        assert!(!core.blames("irrelevant_disjunction"));
        assert_eq!(core.core_size(), 2);
    }

    #[test]
    fn test_implication_chain_core() {
        // (¬x1 ∨ x2) ∧ (¬x2 ∨ x3) ∧ (x1) ∧ (¬x3)
        // x1=T → x2=T → x3=T conflicts with ¬x3
        // All 4 clauses are essential
        let mut loc = CadicalUnsatCoreLocalizer::new(3);
        loc.add_labeled_clause(&[-1, 2], "x1_implies_x2");
        loc.add_labeled_clause(&[-2, 3], "x2_implies_x3");
        loc.add_labeled_clause(&[1], "force_x1");
        loc.add_labeled_clause(&[-3], "deny_x3");

        let core = loc.localize().expect("Should be UNSAT");
        assert_eq!(core.core_size(), 4);
        assert!(core.blames("x1_implies_x2"));
        assert!(core.blames("x2_implies_x3"));
        assert!(core.blames("force_x1"));
        assert!(core.blames("deny_x3"));
    }

    #[test]
    fn test_empty_formula_is_sat() {
        let mut loc = CadicalUnsatCoreLocalizer::new(3);
        assert!(loc.localize().is_none());
    }

    #[test]
    fn test_reset_clears_state() {
        let mut loc = CadicalUnsatCoreLocalizer::new(1);
        loc.add_clause(&[1]);
        loc.add_clause(&[-1]);
        assert!(loc.localize().is_some());

        loc.reset();
        assert_eq!(loc.clause_count(), 0);
        assert_eq!(*loc.status(), SolverStatus::Pending);
        assert!(loc.localize().is_none()); // Empty = SAT
    }

    #[test]
    fn test_with_semantic_labels_partial() {
        // Only some clauses are labeled
        let mut loc = CadicalUnsatCoreLocalizer::new(1);
        loc.add_labeled_clause(&[1], "labeled_clause");
        loc.add_clause(&[-1]); // unlabeled

        let core = loc.localize().expect("Should be UNSAT");
        assert_eq!(core.semantic_trace.len(), 1);
        assert!(core.blames("labeled_clause"));
    }
}
