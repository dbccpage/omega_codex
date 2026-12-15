//! solver_witten.rs
//!
//! The Witten Solver: Constraint solving and term unification over the Omega IR.
//!
//! Implements the core reasoning engine for the Omega IR, using intuitionistic
//! (Heyting) logic to evaluate predicates, unify terms with holes, and synthesise
//! missing fragments. This solver is the computational heart of the UROS pipeline
//! after the obstruction calculus has produced a carrier P and an irreducible
//! residual h₁.

use crate::obstruction_engine::types::ir::{Node, IR, OmegaTruthValue};
use std::collections::HashMap;

// ============================================================================
// Unification Context
// ============================================================================

/// Stores solved hole bindings and logical judgments created during unification.
#[derive(Debug, Clone, Default)]
pub struct UnificationContext {
    /// Mapping from hole identifier (e.g., "?x") to the concrete Node that fills it.
    pub hole_bindings: HashMap<String, Node>,
    /// Judgments (propositions) that have been asserted as true in this context.
    pub judgments: HashMap<String, OmegaTruthValue>,
}

impl UnificationContext {
    pub fn new() -> Self {
        Self::default()
    }

    /// Bind a hole to a node.
    pub fn bind(&mut self, hole: &str, node: Node) {
        self.hole_bindings.insert(hole.to_string(), node);
    }

    /// Retrieve the binding for a hole, if any.
    pub fn binding(&self, hole: &str) -> Option<&Node> {
        self.hole_bindings.get(hole)
    }

    /// Assert a judgment (proposition) with a given truth value.
    pub fn assert(&mut self, predicate: &str, truth: OmegaTruthValue) {
        self.judgments.insert(predicate.to_string(), truth);
    }
}

// ============================================================================
// Witten Solver Implementation
// ============================================================================

pub trait WittenSolver {
    fn evaluate_predicate(&self, node: &Node, predicate_name: &str) -> OmegaTruthValue;
    fn unify(&self, left: &Node, right: &Node, ctx: &mut UnificationContext) -> bool;
    fn synthesize_holes(&self, ir: &mut IR) -> Result<(), String>;
}

/// The main solver structure. It holds no persistent state; all state is in
/// the `UnificationContext`. This allows multiple independent solving sessions.
pub struct WittenSolverImpl;

impl WittenSolverImpl {
    pub fn new() -> Self {
        Self
    }

    // ------------------------------------------------------------------------
    // Helper: check compatibility of two nodes under current context
    // ------------------------------------------------------------------------
    fn compatible(&self, a: &Node, b: &Node, ctx: &UnificationContext) -> bool {
        match (a, b) {
            (Node::Hole { name: id_a, .. }, Node::Hole { name: id_b, .. }) => id_a == id_b,
            (Node::Hole { name: id, .. }, _) => ctx.binding(id).map_or(true, |bound| self.compatible(bound, b, ctx)),
            (_, Node::Hole { name: id, .. }) => ctx.binding(id).map_or(true, |bound| self.compatible(a, bound, ctx)),
            (Node::Const(c1), Node::Const(c2)) => c1 == c2,
            (Node::Var(v1), Node::Var(v2)) => v1 == v2,
            (Node::App(f1, args1), Node::App(f2, args2)) => {
                self.compatible(f1, f2, ctx) && args1.len() == args2.len() &&
                args1.iter().zip(args2).all(|(x, y)| self.compatible(x, y, ctx))
            }
            _ => false,
        }
    }
}

impl WittenSolver for WittenSolverImpl {
    // ------------------------------------------------------------------------
    // Evaluate a predicate on a node, returning a Heyting truth value.
    // ------------------------------------------------------------------------
    fn evaluate_predicate(&self, node: &Node, predicate_name: &str) -> OmegaTruthValue {
        use OmegaTruthValue::{True, False, Unknown};

        match predicate_name {
            // Type predicates
            "is_int" => match node {
                Node::Const(_) if node.is_integer() => True,
                Node::Hole { .. } => Unknown,  // unknown until bound
                _ => False,
            },
            "is_float" => match node {
                Node::Const(_) if node.is_float() => True,
                Node::Hole { .. } => Unknown,
                _ => False,
            },
            "is_function" => match node {
                Node::App(_, _) => True,
                Node::Hole { .. } => Unknown,
                _ => False,
            },
            // Structural predicates
            "has_holes" => match node {
                Node::Hole { .. } => True,
                Node::App(_, args) => {
                    let mut has = false;
                    for arg in args {
                        if self.evaluate_predicate(arg, "has_holes") == True {
                            has = true; break;
                        }
                    }
                    if has { True } else { False }
                },
                _ => False,
            },
            // Quantum / obstruction predicates (from Meta‑10)
            "is_obstructed" => Unknown,   // would query the obstruction engine
            "is_stoquastic" => Unknown,
            _ => False,
        }
    }

    // ------------------------------------------------------------------------
    // Unify two nodes under the given context, extending the context with new
    // bindings as necessary. Returns true if unification succeeds.
    // ------------------------------------------------------------------------
    fn unify(&self, left: &Node, right: &Node, ctx: &mut UnificationContext) -> bool {
        match (left, right) {
            // Hole with anything: bind if not already bound, else check compatibility
            (Node::Hole { name: id, .. }, _) => {
                if let Some(bound) = ctx.binding(id).cloned() {
                    self.unify(&bound, right, ctx)
                } else {
                    ctx.bind(id, right.clone());
                    true
                }
            }
            (_, Node::Hole { name: id, .. }) => {
                if let Some(bound) = ctx.binding(id).cloned() {
                    self.unify(left, &bound, ctx)
                } else {
                    ctx.bind(id, left.clone());
                    true
                }
            }
            // Constants and variables: strict equality
            (Node::Const(c1), Node::Const(c2)) => c1 == c2,
            (Node::Var(v1), Node::Var(v2)) => v1 == v2,
            // Application nodes: unify head and arguments pairwise
            (Node::App(f1, args1), Node::App(f2, args2)) => {
                if args1.len() != args2.len() {
                    return false;
                }
                if !self.unify(f1, f2, ctx) { return false; }
                args1.iter().zip(args2).all(|(a, b)| self.unify(a, b, ctx))
            }
            // Different constructors → failure
            _ => left == right, // generic fallback
        }
    }

    // ------------------------------------------------------------------------
    // Synthesise holes in the IR: traverse and fill each hole with a concrete
    // node that satisfies the context's constraints.
    // ------------------------------------------------------------------------
    fn synthesize_holes(&self, ir: &mut IR) -> Result<(), String> {
        let mut ctx = UnificationContext::new();
        self.synthesize_node(&mut ir.root, &mut ctx)?;
        Ok(())
    }
}

impl WittenSolverImpl {
    /// Internal recursive hole synthesis.
    fn synthesize_node(&self, node: &mut Node, ctx: &mut UnificationContext) -> Result<(), String> {
        match node {
            Node::Hole { name: id, .. } => {
                // If already bound, replace the hole with the bound node.
                if let Some(bound) = ctx.binding(id).cloned() {
                    *node = bound;
                } else {
                    // Attempt to infer a term from the context
                    let inferred = self.infer_from_context(id, ctx)
                        .ok_or_else(|| format!("Cannot synthesise hole '{}': no constraints", id))?;
                    *node = inferred;
                }
            }
            Node::App(f, args) => {
                self.synthesize_node(f, ctx)?;
                for arg in args {
                    self.synthesize_node(arg, ctx)?;
                }
            }
            Node::Module { body, .. } | Node::Function { body, .. } | Node::Class { body, .. } => {
                for n in body {
                    self.synthesize_node(n, ctx)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Attempt to infer a concrete node for a hole based on judgments in the context.
    /// This is a placeholder – real inference would use type information and
    /// predicate constraints stored in the context.
    fn infer_from_context(&self, hole_id: &str, ctx: &UnificationContext) -> Option<Node> {
        // Example: if there is a judgment that this hole must be an integer,
        // we could synthesise a fresh integer constant.
        if let Some(truth) = ctx.judgments.get(&format!("{}_type", hole_id)) {
            if *truth == OmegaTruthValue::True {
                // Mock: return a constant 0
                return Some(Node::Const(0.0));
            }
        }
        // Fallback: return a fresh variable (but that would be a hole again)
        None
    }
}
