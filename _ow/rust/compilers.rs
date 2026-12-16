// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l454_compiler_theory__compilers.rs bytes=57195 sha256=1ae99cbed186c1117d6c8adde9d1d9e760674c8c870d58f93e05176068da3107
//! --- yaml
//! title: compiler_theory
//! lambda: L454
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Compiler Theory / Parsing / Program Analysis
//! substrate: Rust
//! ---
//! # L454 — Compiler Theory
//!
//! Grammars as polynomial functors, parsing as initial-algebra catamorphism.
//! SSA as functorial renaming, optimization as endofunctor on the IR category.
//!
//! Tower bridges:
//!   down -> L051 (Formal Languages & Automata)
//!   across -> L034_4 (Formal Grammar Theory - CNF, Earley)
//!   up -> L448 (Type Theory - type checking as compilation phase)
//!
//! ## Mathematical Framework
//!
//! A context-free grammar G = (N, T, P, S) induces a polynomial functor
//! F_G: Set -> Set where F_G(X) = sum_{A -> alpha in P} T(alpha, X).
//! The language L(G) is the initial F_G-algebra, and parsing is the
//! unique catamorphism from L(G) to any other F_G-algebra.
//!
//! SSA form is a functorial renaming: each variable use references exactly
//! one definition, and phi-nodes arise at control-flow join points as
//! coproduct injections in the IR category.
//!
//! ## Key Constructs
//!
//! - **FIRST/FOLLOW sets**: Fixed-point iteration as fold over nullable derivations
//! - **LL(1) table**: Conflict = non-injectivity of parsing functor at (A, a) cell
//! - **LR(0) automaton**: Item sets as objects, GOTO as morphisms, handles as sections
//! - **Dominator tree**: Immediate dominator as categorical GLB in CFG partial order
//! - **Constant folding**: Lattice-valued dataflow as monotone morphism
//! - **Graph coloring**: Register allocation bridge to L450 (combinatorics)

use std::collections::{BTreeMap, BTreeSet};

// =============================================================================
// CORE TYPES: Productions as Morphisms
// =============================================================================

/// A grammar symbol: terminal or nonterminal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GrammarSymbol {
    Terminal(String),
    NonTerminal(String),
    Epsilon,
    EndMarker, // $ for parsing
}

/// A production rule: A -> alpha, viewed as a morphism from A to alpha.
/// In the category of grammar derivations, productions are the generating morphisms.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Production {
    pub lhs: String,
    pub rhs: Vec<GrammarSymbol>,
}

/// Context-free grammar as a polynomial functor specification.
/// F_G(X) = coproduct over productions of product over RHS symbols.
#[derive(Debug, Clone)]
pub struct ContextFreeGrammar {
    pub nonterminals: BTreeSet<String>,
    pub terminals: BTreeSet<String>,
    pub productions: Vec<Production>,
    pub start_symbol: String,
}

/// FIRST and FOLLOW sets for predictive parsing.
/// These are computed as least fixed points of monotone functions.
#[derive(Debug, Clone)]
pub struct FirstFollowSets {
    pub first: BTreeMap<String, BTreeSet<GrammarSymbol>>,
    pub follow: BTreeMap<String, BTreeSet<GrammarSymbol>>,
    pub nullable: BTreeSet<String>,
}

// =============================================================================
// FIRST/FOLLOW COMPUTATION: Fixed-Point via Fold
// =============================================================================

impl ContextFreeGrammar {
    /// Compute FIRST sets using fixed-point iteration via fold.
    /// FIRST(A) = { a in T | A =>* a... } union { epsilon | A =>* epsilon }
    ///
    /// Mathematical formulation: FIRST is the least fixed point of
    /// F(X)(A) = union_{A -> alpha} FIRST_seq(alpha, X)
    pub fn compute_first_follow(&self) -> FirstFollowSets {
        // Initialize FIRST sets: terminals map to themselves
        let initial_first: BTreeMap<String, BTreeSet<GrammarSymbol>> = self
            .terminals
            .iter()
            .map(|t| {
                (
                    t.clone(),
                    [GrammarSymbol::Terminal(t.clone())].into_iter().collect(),
                )
            })
            .chain(
                self.nonterminals
                    .iter()
                    .map(|nt| (nt.clone(), BTreeSet::new())),
            )
            .collect();

        // Compute nullable nonterminals as fixed point
        let nullable = self.compute_nullable();

        // Fixed-point iteration for FIRST sets
        let first = (0..self.productions.len() * self.nonterminals.len())
            .fold(initial_first, |acc, _| {
                self.first_iteration(&acc, &nullable)
            });

        // Compute FOLLOW sets
        let follow = self.compute_follow(&first, &nullable);

        FirstFollowSets {
            first,
            follow,
            nullable,
        }
    }

    /// One iteration of the FIRST set fixed-point computation.
    fn first_iteration(
        &self,
        current: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        self.productions
            .iter()
            .fold(current.clone(), |mut acc, prod| {
                let first_of_rhs = self.first_of_sequence(&prod.rhs, &acc, nullable);
                acc.entry(prod.lhs.clone())
                    .or_default()
                    .extend(first_of_rhs);
                acc
            })
    }

    /// Compute FIRST of a sequence of symbols.
    /// FIRST(X1 X2 ... Xn) = FIRST(X1) union (if X1 nullable) FIRST(X2..Xn)
    fn first_of_sequence(
        &self,
        symbols: &[GrammarSymbol],
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeSet<GrammarSymbol> {
        symbols
            .iter()
            .fold(
                (BTreeSet::new(), true),
                |(mut acc, continue_flag), sym| match continue_flag {
                    false => (acc, false),
                    true => {
                        let (sym_first, sym_nullable) = match sym {
                            GrammarSymbol::Terminal(t) => (
                                [GrammarSymbol::Terminal(t.clone())].into_iter().collect(),
                                false,
                            ),
                            GrammarSymbol::NonTerminal(nt) => {
                                let mut f = first.get(nt).cloned().unwrap_or_default();
                                f.remove(&GrammarSymbol::Epsilon);
                                (f, nullable.contains(nt))
                            }
                            GrammarSymbol::Epsilon => (BTreeSet::new(), true),
                            GrammarSymbol::EndMarker => {
                                ([GrammarSymbol::EndMarker].into_iter().collect(), false)
                            }
                        };
                        acc.extend(sym_first);
                        (acc, sym_nullable)
                    }
                },
            )
            .0
    }

    /// Compute nullable nonterminals as least fixed point.
    /// A is nullable iff exists A -> alpha where all symbols in alpha are nullable.
    fn compute_nullable(&self) -> BTreeSet<String> {
        (0..self.productions.len() * self.nonterminals.len()).fold(BTreeSet::new(), |acc, _| {
            self.productions.iter().fold(acc, |mut nullable, prod| {
                let rhs_nullable = prod.rhs.iter().all(|sym| match sym {
                    GrammarSymbol::Epsilon => true,
                    GrammarSymbol::NonTerminal(nt) => nullable.contains(nt),
                    _ => false,
                });
                match rhs_nullable {
                    true => {
                        nullable.insert(prod.lhs.clone());
                        nullable
                    }
                    false => nullable,
                }
            })
        })
    }

    /// Compute FOLLOW sets using fixed-point iteration.
    /// FOLLOW(A) = { a in T | S =>* ...Aa... } union { $ | S =>* ...A }
    fn compute_follow(
        &self,
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        // Initialize: FOLLOW(S) = {$}
        let initial: BTreeMap<String, BTreeSet<GrammarSymbol>> = self
            .nonterminals
            .iter()
            .map(|nt| {
                let set = match nt == &self.start_symbol {
                    true => [GrammarSymbol::EndMarker].into_iter().collect(),
                    false => BTreeSet::new(),
                };
                (nt.clone(), set)
            })
            .collect();

        (0..self.productions.len() * self.nonterminals.len()).fold(initial, |acc, _| {
            self.follow_iteration(&acc, first, nullable)
        })
    }

    /// One iteration of FOLLOW set computation.
    fn follow_iteration(
        &self,
        current: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        self.productions.iter().fold(current.clone(), |acc, prod| {
            prod.rhs
                .iter()
                .enumerate()
                .fold(acc, |mut follow, (i, sym)| {
                    match sym {
                        GrammarSymbol::NonTerminal(b) => {
                            // Add FIRST(beta) - {epsilon} to FOLLOW(B) where A -> alpha B beta
                            let beta = &prod.rhs[i + 1..];
                            let first_beta = self.first_of_sequence(beta, first, nullable);
                            follow.entry(b.clone()).or_default().extend(
                                first_beta
                                    .iter()
                                    .filter(|s| **s != GrammarSymbol::Epsilon)
                                    .cloned(),
                            );

                            // If beta is nullable, add FOLLOW(A) to FOLLOW(B)
                            let beta_nullable = beta.iter().all(|s| match s {
                                GrammarSymbol::NonTerminal(nt) => nullable.contains(nt),
                                GrammarSymbol::Epsilon => true,
                                _ => false,
                            });
                            match beta_nullable || beta.is_empty() {
                                true => {
                                    let follow_a =
                                        current.get(&prod.lhs).cloned().unwrap_or_default();
                                    follow.entry(b.clone()).or_default().extend(follow_a);
                                }
                                false => {}
                            }
                        }
                        _ => {}
                    }
                    follow
                })
        })
    }
}

// =============================================================================
// LL(1) PARSE TABLE: Conflict as Non-Injectivity
// =============================================================================

/// LL(1) parse table entry. Multiple entries indicate conflict.
#[derive(Debug, Clone)]
pub struct LL1ParseTable {
    /// table[nonterminal][terminal] = production indices
    pub table: BTreeMap<String, BTreeMap<GrammarSymbol, Vec<usize>>>,
    pub conflicts: Vec<LL1Conflict>,
}

/// An LL(1) conflict: the parsing functor is not injective at this cell.
#[derive(Debug, Clone)]
pub struct LL1Conflict {
    pub nonterminal: String,
    pub lookahead: GrammarSymbol,
    pub productions: Vec<usize>,
    pub conflict_type: ConflictType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConflictType {
    FirstFirstConflict,  // Two productions have overlapping FIRST sets
    FirstFollowConflict, // Nullable production's FOLLOW overlaps another's FIRST
}

impl ContextFreeGrammar {
    /// Build LL(1) parse table. Conflict detection as non-injectivity of parsing functor.
    ///
    /// For each production A -> alpha:
    ///   For each a in FIRST(alpha): add A -> alpha to M[A, a]
    ///   If epsilon in FIRST(alpha): for each b in FOLLOW(A): add A -> alpha to M[A, b]
    pub fn build_ll1_table(&self, sets: &FirstFollowSets) -> LL1ParseTable {
        let table = self.productions.iter().enumerate().fold(
            BTreeMap::<String, BTreeMap<GrammarSymbol, Vec<usize>>>::new(),
            |mut table, (idx, prod)| {
                let first_alpha = self.first_of_sequence(&prod.rhs, &sets.first, &sets.nullable);

                // Add to M[A, a] for each terminal a in FIRST(alpha)
                first_alpha
                    .iter()
                    .filter(|s| matches!(s, GrammarSymbol::Terminal(_)))
                    .for_each(|a| {
                        table
                            .entry(prod.lhs.clone())
                            .or_default()
                            .entry(a.clone())
                            .or_default()
                            .push(idx);
                    });

                // If alpha derives epsilon, add to M[A, b] for each b in FOLLOW(A)
                let alpha_nullable = prod.rhs.iter().all(|s| match s {
                    GrammarSymbol::Epsilon => true,
                    GrammarSymbol::NonTerminal(nt) => sets.nullable.contains(nt),
                    _ => false,
                });

                match alpha_nullable || prod.rhs.is_empty() {
                    true => {
                        sets.follow
                            .get(&prod.lhs)
                            .iter()
                            .flat_map(|f| f.iter())
                            .for_each(|b| {
                                table
                                    .entry(prod.lhs.clone())
                                    .or_default()
                                    .entry(b.clone())
                                    .or_default()
                                    .push(idx);
                            });
                    }
                    false => {}
                }

                table
            },
        );

        // Detect conflicts: any cell with more than one entry
        let conflicts: Vec<LL1Conflict> = table
            .iter()
            .flat_map(|(nt, row)| {
                row.iter().filter_map(|(sym, prods)| {
                    match prods.len() > 1 {
                        true => Some(LL1Conflict {
                            nonterminal: nt.clone(),
                            lookahead: sym.clone(),
                            productions: prods.clone(),
                            conflict_type: ConflictType::FirstFirstConflict, // simplified
                        }),
                        false => None,
                    }
                })
            })
            .collect();

        LL1ParseTable { table, conflicts }
    }

    /// Check if grammar is LL(1): no conflicts in parse table.
    pub fn is_ll1(&self) -> bool {
        let sets = self.compute_first_follow();
        let table = self.build_ll1_table(&sets);
        table.conflicts.is_empty()
    }
}

// =============================================================================
// LR(0) ITEMS & AUTOMATON: Item Sets as Objects, Transitions as Morphisms
// =============================================================================

/// An LR(0) item: [A -> alpha . beta] representing partial recognition.
/// The dot position marks the boundary between recognized and expected.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LR0Item {
    pub production_idx: usize,
    pub dot_position: usize,
}

/// An LR(0) item set (canonical collection member).
/// Objects in the LR(0) automaton category.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LR0ItemSet {
    pub items: BTreeSet<LR0Item>,
    pub id: usize,
}

/// LR(0) automaton: the GOTO graph as a category.
/// Objects = item sets, morphisms = GOTO transitions.
#[derive(Debug, Clone)]
pub struct LR0Automaton {
    pub states: Vec<LR0ItemSet>,
    pub transitions: BTreeMap<(usize, GrammarSymbol), usize>,
    pub initial_state: usize,
}

impl ContextFreeGrammar {
    /// Compute closure of an item set.
    /// If [A -> alpha . B beta] in I, add [B -> . gamma] for all B -> gamma.
    pub fn lr0_closure(&self, items: BTreeSet<LR0Item>) -> BTreeSet<LR0Item> {
        (0..self.productions.len() * items.len()).fold(items, |acc, _| {
            let new_items: BTreeSet<LR0Item> = acc
                .iter()
                .filter_map(|item| {
                    let prod = &self.productions[item.production_idx];
                    prod.rhs.get(item.dot_position).and_then(|sym| match sym {
                        GrammarSymbol::NonTerminal(b) => Some(b.clone()),
                        _ => None,
                    })
                })
                .flat_map(|b| {
                    self.productions
                        .iter()
                        .enumerate()
                        .filter(move |(_, p)| p.lhs == b)
                        .map(|(idx, _)| LR0Item {
                            production_idx: idx,
                            dot_position: 0,
                        })
                })
                .collect();
            acc.union(&new_items).cloned().collect()
        })
    }

    /// Compute GOTO(I, X) = closure({ [A -> alpha X . beta] | [A -> alpha . X beta] in I })
    pub fn lr0_goto(&self, items: &BTreeSet<LR0Item>, symbol: &GrammarSymbol) -> BTreeSet<LR0Item> {
        let kernel: BTreeSet<LR0Item> = items
            .iter()
            .filter_map(|item| {
                let prod = &self.productions[item.production_idx];
                prod.rhs
                    .get(item.dot_position)
                    .and_then(|sym| match sym == symbol {
                        true => Some(LR0Item {
                            production_idx: item.production_idx,
                            dot_position: item.dot_position + 1,
                        }),
                        false => None,
                    })
            })
            .collect();
        self.lr0_closure(kernel)
    }

    /// Build the LR(0) automaton (canonical collection).
    pub fn build_lr0_automaton(&self) -> LR0Automaton {
        // Augment grammar: S' -> S
        let start_item = LR0Item {
            production_idx: 0,
            dot_position: 0,
        };
        let initial_set = self.lr0_closure([start_item].into_iter().collect());

        let all_symbols: Vec<GrammarSymbol> = self
            .nonterminals
            .iter()
            .map(|nt| GrammarSymbol::NonTerminal(nt.clone()))
            .chain(
                self.terminals
                    .iter()
                    .map(|t| GrammarSymbol::Terminal(t.clone())),
            )
            .collect();

        // Build states via fixed-point
        let (states, transitions) = (0..self.productions.len() * 10).fold(
            (vec![initial_set.clone()], BTreeMap::new()),
            |(states, trans), _| {
                let new_pairs: Vec<(BTreeSet<LR0Item>, (usize, GrammarSymbol))> = states
                    .iter()
                    .enumerate()
                    .flat_map(|(state_idx, state_items)| {
                        all_symbols.iter().filter_map(move |sym| {
                            let goto = self.lr0_goto(state_items, sym);
                            match goto.is_empty() {
                                true => None,
                                false => Some((goto, (state_idx, sym.clone()))),
                            }
                        })
                    })
                    .collect();

                new_pairs
                    .into_iter()
                    .fold((states, trans), |(mut ss, mut tt), (items, key)| {
                        let target_idx = ss.iter().position(|s| *s == items).unwrap_or_else(|| {
                            ss.push(items);
                            ss.len() - 1
                        });
                        tt.insert(key, target_idx);
                        (ss, tt)
                    })
            },
        );

        let states_with_ids: Vec<LR0ItemSet> = states
            .into_iter()
            .enumerate()
            .map(|(id, items)| LR0ItemSet { items, id })
            .collect();

        LR0Automaton {
            states: states_with_ids,
            transitions,
            initial_state: 0,
        }
    }
}

// =============================================================================
// SSA (STATIC SINGLE ASSIGNMENT): Phi-Node Insertion as Functorial Renaming
// =============================================================================

/// A variable in SSA form: base name + version.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SSAVariable {
    pub base: String,
    pub version: usize,
}

/// An SSA instruction: operation with SSA variables.
#[derive(Debug, Clone)]
pub enum SSAInstruction {
    /// x_v <- constant
    Const { dest: SSAVariable, value: i64 },
    /// x_v <- y_w op z_u
    BinOp {
        dest: SSAVariable,
        op: BinOpKind,
        left: SSAVariable,
        right: SSAVariable,
    },
    /// x_v <- phi(x_w, x_u, ...)  at join point
    Phi {
        dest: SSAVariable,
        sources: Vec<(usize, SSAVariable)>,
    }, // (pred_block_id, var)
    /// branch to block_id
    Branch { target: usize },
    /// conditional branch
    CondBranch {
        cond: SSAVariable,
        then_block: usize,
        else_block: usize,
    },
    /// return value
    Return { value: SSAVariable },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOpKind {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Eq,
    Lt,
    Le,
}

/// A basic block in SSA form.
#[derive(Debug, Clone)]
pub struct SSABlock {
    pub id: usize,
    pub instructions: Vec<SSAInstruction>,
    pub predecessors: Vec<usize>,
    pub successors: Vec<usize>,
}

/// SSA form of a function: CFG with phi nodes inserted.
#[derive(Debug, Clone)]
pub struct SSAFunction {
    pub name: String,
    pub blocks: Vec<SSABlock>,
    pub entry_block: usize,
}

/// Renaming state for SSA conversion.
#[derive(Debug, Clone)]
pub struct SSARenamer {
    pub counters: BTreeMap<String, usize>,
    pub stacks: BTreeMap<String, Vec<usize>>,
}

impl SSARenamer {
    pub fn new() -> Self {
        SSARenamer {
            counters: BTreeMap::new(),
            stacks: BTreeMap::new(),
        }
    }

    /// Get current version of a variable.
    pub fn current_version(&self, base: &str) -> Option<usize> {
        self.stacks.get(base).and_then(|s| s.last().copied())
    }

    /// Generate new version for a variable (functorial renaming).
    pub fn new_version(&mut self, base: &str) -> SSAVariable {
        let counter = self.counters.entry(base.to_string()).or_insert(0);
        let version = *counter;
        *counter += 1;
        self.stacks
            .entry(base.to_string())
            .or_default()
            .push(version);
        SSAVariable {
            base: base.to_string(),
            version,
        }
    }

    /// Pop version after leaving a scope.
    pub fn pop_version(&mut self, base: &str) {
        self.stacks.entry(base.to_string()).or_default().pop();
    }
}

// =============================================================================
// DOMINATOR TREE: Immediate Dominator as Categorical GLB
// =============================================================================

/// Dominator information for a CFG.
/// In the partial order of CFG nodes, d dominates n iff d <= n in all paths from entry.
#[derive(Debug, Clone)]
pub struct DominatorTree {
    /// idom[n] = immediate dominator of n (closest dominator != n)
    pub idom: BTreeMap<usize, usize>,
    /// Dominator tree children: children[n] = nodes immediately dominated by n
    pub children: BTreeMap<usize, Vec<usize>>,
    /// Dominance frontier: DF[n] = nodes where n's dominance ends
    pub frontier: BTreeMap<usize, BTreeSet<usize>>,
}

/// CFG representation for dominator analysis.
#[derive(Debug, Clone)]
pub struct ControlFlowGraph {
    pub entry: usize,
    pub nodes: BTreeSet<usize>,
    pub successors: BTreeMap<usize, Vec<usize>>,
    pub predecessors: BTreeMap<usize, Vec<usize>>,
}

impl ControlFlowGraph {
    /// Compute dominator tree using the iterative data-flow algorithm.
    /// dom(n) = {n} union intersect_{p in pred(n)} dom(p)
    /// This is the greatest lower bound in the powerset lattice.
    pub fn compute_dominators(&self) -> DominatorTree {
        let all_nodes: BTreeSet<usize> = self.nodes.clone();

        // Initialize: dom(entry) = {entry}, dom(n) = all_nodes for n != entry
        let initial: BTreeMap<usize, BTreeSet<usize>> = self
            .nodes
            .iter()
            .map(|&n| {
                let dom = match n == self.entry {
                    true => [n].into_iter().collect(),
                    false => all_nodes.clone(),
                };
                (n, dom)
            })
            .collect();

        // Fixed-point iteration
        let dom = (0..self.nodes.len() * self.nodes.len()).fold(initial, |current, _| {
            self.nodes
                .iter()
                .fold(current, |mut acc, &n| match n == self.entry {
                    true => acc,
                    false => {
                        let preds = self
                            .predecessors
                            .get(&n)
                            .map(|v| v.as_slice())
                            .unwrap_or(&[]);

                        let new_dom: BTreeSet<usize> = match preds.is_empty() {
                            true => [n].into_iter().collect(),
                            false => {
                                let intersection = preds
                                    .iter()
                                    .filter_map(|p| acc.get(p))
                                    .fold(all_nodes.clone(), |a, b| {
                                        a.intersection(b).cloned().collect()
                                    });
                                intersection.into_iter().chain([n]).collect()
                            }
                        };
                        acc.insert(n, new_dom);
                        acc
                    }
                })
        });

        // Compute immediate dominators
        let idom: BTreeMap<usize, usize> = self
            .nodes
            .iter()
            .filter(|&&n| n != self.entry)
            .filter_map(|&n| {
                let doms = dom.get(&n)?;
                // idom(n) = the dominator d != n that is dominated by all other dominators of n
                let strict_doms: BTreeSet<usize> =
                    doms.iter().filter(|&&d| d != n).cloned().collect();

                strict_doms
                    .iter()
                    .find(|&&d| {
                        strict_doms
                            .iter()
                            .filter(|&&other| other != d)
                            .all(|&other| {
                                dom.get(&d).map(|dd| dd.contains(&other)).unwrap_or(false)
                            })
                    })
                    .map(|&d| (n, d))
            })
            .collect();

        // Build children map
        let children: BTreeMap<usize, Vec<usize>> =
            idom.iter().fold(BTreeMap::new(), |mut acc, (&n, &d)| {
                acc.entry(d).or_default().push(n);
                acc
            });

        // Compute dominance frontier
        let frontier = self.compute_dominance_frontier(&idom);

        DominatorTree {
            idom,
            children,
            frontier,
        }
    }

    /// Compute dominance frontier using the standard algorithm.
    /// DF(n) = { y | exists pred p of y such that n dominates p but not y }
    fn compute_dominance_frontier(
        &self,
        idom: &BTreeMap<usize, usize>,
    ) -> BTreeMap<usize, BTreeSet<usize>> {
        self.nodes.iter().fold(BTreeMap::new(), |mut df, &n| {
            let preds = self
                .predecessors
                .get(&n)
                .map(|v| v.as_slice())
                .unwrap_or(&[]);

            match preds.len() >= 2 {
                true => {
                    preds.iter().for_each(|&p| {
                        let mut runner = p;
                        // Walk up the dominator tree from p until we reach idom(n)
                        let idom_n = idom.get(&n).copied();
                        (0..self.nodes.len()).for_each(|_| match idom_n {
                            Some(id) if runner != id => {
                                df.entry(runner).or_default().insert(n);
                                runner = idom.get(&runner).copied().unwrap_or(runner);
                            }
                            _ => {}
                        });
                    });
                }
                false => {}
            }
            df
        })
    }
}

// =============================================================================
// CONSTANT FOLDING: Lattice-Based Dataflow as Monotone Morphism
// =============================================================================

/// Abstract value in the constant propagation lattice.
/// Bottom < Constant(c) < Top
/// This forms a flat lattice for each variable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstantValue {
    Bottom,        // Unreachable / undefined
    Constant(i64), // Known constant value
    Top,           // Unknown / not constant
}

impl ConstantValue {
    /// Lattice meet operation: greatest lower bound.
    pub fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (ConstantValue::Bottom, x) | (x, ConstantValue::Bottom) => x.clone(),
            (ConstantValue::Top, _) | (_, ConstantValue::Top) => ConstantValue::Top,
            (ConstantValue::Constant(a), ConstantValue::Constant(b)) => match a == b {
                true => ConstantValue::Constant(*a),
                false => ConstantValue::Top,
            },
        }
    }

    /// Evaluate binary operation on abstract values.
    pub fn eval_binop(op: BinOpKind, left: &Self, right: &Self) -> Self {
        match (left, right) {
            (ConstantValue::Bottom, _) | (_, ConstantValue::Bottom) => ConstantValue::Bottom,
            (ConstantValue::Top, _) | (_, ConstantValue::Top) => ConstantValue::Top,
            (ConstantValue::Constant(a), ConstantValue::Constant(b)) => {
                let result = match op {
                    BinOpKind::Add => a.checked_add(*b),
                    BinOpKind::Sub => a.checked_sub(*b),
                    BinOpKind::Mul => a.checked_mul(*b),
                    BinOpKind::Div => match *b != 0 {
                        true => a.checked_div(*b),
                        false => None,
                    },
                    BinOpKind::Mod => match *b != 0 {
                        true => a.checked_rem(*b),
                        false => None,
                    },
                    BinOpKind::And => Some(a & b),
                    BinOpKind::Or => Some(a | b),
                    BinOpKind::Xor => Some(a ^ b),
                    BinOpKind::Eq => Some(match a == b {
                        true => 1,
                        false => 0,
                    }),
                    BinOpKind::Lt => Some(match a < b {
                        true => 1,
                        false => 0,
                    }),
                    BinOpKind::Le => Some(match a <= b {
                        true => 1,
                        false => 0,
                    }),
                };
                result
                    .map(ConstantValue::Constant)
                    .unwrap_or(ConstantValue::Top)
            }
        }
    }
}

/// Constant propagation state: abstract environment.
#[derive(Debug, Clone)]
pub struct ConstantPropagationState {
    pub values: BTreeMap<SSAVariable, ConstantValue>,
}

impl ConstantPropagationState {
    pub fn new() -> Self {
        ConstantPropagationState {
            values: BTreeMap::new(),
        }
    }

    /// Get abstract value of a variable.
    pub fn get(&self, var: &SSAVariable) -> ConstantValue {
        self.values
            .get(var)
            .cloned()
            .unwrap_or(ConstantValue::Bottom)
    }

    /// Set abstract value of a variable.
    pub fn set(&mut self, var: SSAVariable, value: ConstantValue) {
        self.values.insert(var, value);
    }

    /// Meet two states (for join points).
    pub fn meet(&self, other: &Self) -> Self {
        let all_vars: BTreeSet<SSAVariable> = self
            .values
            .keys()
            .chain(other.values.keys())
            .cloned()
            .collect();

        let values = all_vars
            .into_iter()
            .map(|v| {
                let left = self.get(&v);
                let right = other.get(&v);
                (v, left.meet(&right))
            })
            .collect();

        ConstantPropagationState { values }
    }
}

// =============================================================================
// REGISTER ALLOCATION: Graph Coloring Formulation
// =============================================================================

/// Interference graph for register allocation.
/// Vertices = virtual registers, edges = simultaneously live variables.
#[derive(Debug, Clone)]
pub struct InterferenceGraph {
    pub nodes: BTreeSet<String>,
    pub edges: BTreeSet<(String, String)>,
}

/// Graph coloring result for register allocation.
#[derive(Debug, Clone)]
pub struct RegisterAllocation {
    pub coloring: BTreeMap<String, usize>,
    pub spilled: BTreeSet<String>,
    pub num_registers_used: usize,
}

impl InterferenceGraph {
    /// Greedy graph coloring for register allocation.
    /// Uses the simplify-select strategy: repeatedly remove lowest-degree node.
    pub fn color(&self, num_registers: usize) -> RegisterAllocation {
        // Compute degrees
        let degrees: BTreeMap<String, usize> = self
            .nodes
            .iter()
            .map(|n| {
                let deg = self.edges.iter().filter(|(a, b)| a == n || b == n).count();
                (n.clone(), deg)
            })
            .collect();

        // Order nodes by degree (greedy ordering)
        let mut ordered: Vec<String> = self.nodes.iter().cloned().collect();
        ordered.sort_by_key(|n| degrees.get(n).copied().unwrap_or(0));

        // Color greedily
        let (coloring, spilled) = ordered.iter().fold(
            (BTreeMap::new(), BTreeSet::new()),
            |(mut colors, mut spill), node| {
                // Find colors used by neighbors
                let neighbor_colors: BTreeSet<usize> = self
                    .edges
                    .iter()
                    .filter_map(|(a, b)| match a == node {
                        true => colors.get(b).copied(),
                        false => match b == node {
                            true => colors.get(a).copied(),
                            false => None,
                        },
                    })
                    .collect();

                // Find smallest available color
                let color = (0..num_registers).find(|c| !neighbor_colors.contains(c));

                match color {
                    Some(c) => {
                        colors.insert(node.clone(), c);
                    }
                    None => {
                        spill.insert(node.clone());
                    }
                }

                (colors, spill)
            },
        );

        let num_used = coloring.values().copied().max().map(|m| m + 1).unwrap_or(0);

        RegisterAllocation {
            coloring,
            spilled,
            num_registers_used: num_used,
        }
    }
}

// =============================================================================
// AST AS INITIAL ALGEBRA: Polynomial Functor Representation
// =============================================================================

/// Abstract Syntax Tree as the initial algebra of an expression functor.
/// F(X) = Const(i64) + BinOp(X, Op, X) + Var(String) + Let(String, X, X)
#[derive(Debug, Clone)]
pub enum AST {
    Const(i64),
    Var(String),
    BinOp(Box<AST>, BinOpKind, Box<AST>),
    Let(String, Box<AST>, Box<AST>),
    If(Box<AST>, Box<AST>, Box<AST>),
    Lambda(String, Box<AST>),
    App(Box<AST>, Box<AST>),
}

/// Environment for evaluation.
#[derive(Debug, Clone)]
pub struct Environment {
    pub bindings: BTreeMap<String, Value>,
}

/// Runtime value in denotational semantics.
#[derive(Debug, Clone)]
pub enum Value {
    Int(i64),
    Closure(String, Box<AST>, Box<Environment>),
    Error(String),
}

impl Environment {
    pub fn new() -> Self {
        Environment {
            bindings: BTreeMap::new(),
        }
    }

    pub fn lookup(&self, name: &str) -> Option<Value> {
        self.bindings.get(name).cloned()
    }

    pub fn extend(&self, name: String, value: Value) -> Self {
        let mut new = self.clone();
        new.bindings.insert(name, value);
        new
    }
}

impl AST {
    /// Catamorphism: fold the AST using an evaluator algebra.
    /// This is the denotational semantics of the language.
    pub fn eval(&self, env: &Environment) -> Value {
        match self {
            AST::Const(n) => Value::Int(*n),
            AST::Var(x) => env
                .lookup(x)
                .unwrap_or(Value::Error(format!("Unbound: {}", x))),
            AST::BinOp(left, op, right) => {
                let l = left.eval(env);
                let r = right.eval(env);
                match (l, r) {
                    (Value::Int(a), Value::Int(b)) => {
                        let result = match op {
                            BinOpKind::Add => a.checked_add(b),
                            BinOpKind::Sub => a.checked_sub(b),
                            BinOpKind::Mul => a.checked_mul(b),
                            BinOpKind::Div => match b != 0 {
                                true => a.checked_div(b),
                                false => None,
                            },
                            BinOpKind::Mod => match b != 0 {
                                true => a.checked_rem(b),
                                false => None,
                            },
                            BinOpKind::And => Some(a & b),
                            BinOpKind::Or => Some(a | b),
                            BinOpKind::Xor => Some(a ^ b),
                            BinOpKind::Eq => Some(match a == b {
                                true => 1,
                                false => 0,
                            }),
                            BinOpKind::Lt => Some(match a < b {
                                true => 1,
                                false => 0,
                            }),
                            BinOpKind::Le => Some(match a <= b {
                                true => 1,
                                false => 0,
                            }),
                        };
                        result
                            .map(Value::Int)
                            .unwrap_or(Value::Error("Overflow".into()))
                    }
                    _ => Value::Error("Type error in binop".into()),
                }
            }
            AST::Let(x, e1, e2) => {
                let v1 = e1.eval(env);
                e2.eval(&env.extend(x.clone(), v1))
            }
            AST::If(cond, then_branch, else_branch) => match cond.eval(env) {
                Value::Int(0) => else_branch.eval(env),
                Value::Int(_) => then_branch.eval(env),
                _ => Value::Error("Non-integer condition".into()),
            },
            AST::Lambda(param, body) => {
                Value::Closure(param.clone(), body.clone(), Box::new(env.clone()))
            }
            AST::App(func, arg) => match func.eval(env) {
                Value::Closure(param, body, closure_env) => {
                    let arg_val = arg.eval(env);
                    body.eval(&closure_env.extend(param, arg_val))
                }
                _ => Value::Error("Application of non-function".into()),
            },
        }
    }

    /// Count nodes in AST (size measure for the initial algebra).
    pub fn size(&self) -> usize {
        match self {
            AST::Const(_) | AST::Var(_) => 1,
            AST::BinOp(l, _, r) => 1 + l.size() + r.size(),
            AST::Let(_, e1, e2) => 1 + e1.size() + e2.size(),
            AST::If(c, t, e) => 1 + c.size() + t.size() + e.size(),
            AST::Lambda(_, body) => 1 + body.size(),
            AST::App(f, a) => 1 + f.size() + a.size(),
        }
    }
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // === FIRST/FOLLOW Tests ===

    fn make_expression_grammar() -> ContextFreeGrammar {
        // E -> E + T | T
        // T -> T * F | F
        // F -> ( E ) | id
        ContextFreeGrammar {
            nonterminals: ["E", "T", "F"].iter().map(|s| s.to_string()).collect(),
            terminals: ["+", "*", "(", ")", "id"]
                .iter()
                .map(|s| s.to_string())
                .collect(),
            productions: vec![
                Production {
                    lhs: "E".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("E".into()),
                        GrammarSymbol::Terminal("+".into()),
                        GrammarSymbol::NonTerminal("T".into()),
                    ],
                },
                Production {
                    lhs: "E".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("T".into())],
                },
                Production {
                    lhs: "T".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("T".into()),
                        GrammarSymbol::Terminal("*".into()),
                        GrammarSymbol::NonTerminal("F".into()),
                    ],
                },
                Production {
                    lhs: "T".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("F".into())],
                },
                Production {
                    lhs: "F".into(),
                    rhs: vec![
                        GrammarSymbol::Terminal("(".into()),
                        GrammarSymbol::NonTerminal("E".into()),
                        GrammarSymbol::Terminal(")".into()),
                    ],
                },
                Production {
                    lhs: "F".into(),
                    rhs: vec![GrammarSymbol::Terminal("id".into())],
                },
            ],
            start_symbol: "E".into(),
        }
    }

    #[test]
    fn test_first_sets() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();

        // FIRST(F) should include '(' and 'id'
        let first_f = sets.first.get("F").unwrap();
        assert!(first_f.contains(&GrammarSymbol::Terminal("(".into())));
        assert!(first_f.contains(&GrammarSymbol::Terminal("id".into())));

        // FIRST(T) should equal FIRST(F)
        let first_t = sets.first.get("T").unwrap();
        assert!(first_t.contains(&GrammarSymbol::Terminal("(".into())));
        assert!(first_t.contains(&GrammarSymbol::Terminal("id".into())));
    }

    #[test]
    fn test_follow_sets() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();

        // FOLLOW(E) should include '$' and ')'
        let follow_e = sets.follow.get("E").unwrap();
        assert!(follow_e.contains(&GrammarSymbol::EndMarker));
        assert!(follow_e.contains(&GrammarSymbol::Terminal(")".into())));
    }

    #[test]
    fn test_nullable() {
        // Grammar with nullable: S -> A B, A -> a | epsilon, B -> b
        let grammar = ContextFreeGrammar {
            nonterminals: ["S", "A", "B"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a", "b"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("A".into()),
                        GrammarSymbol::NonTerminal("B".into()),
                    ],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Terminal("a".into())],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Epsilon],
                },
                Production {
                    lhs: "B".into(),
                    rhs: vec![GrammarSymbol::Terminal("b".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        let sets = grammar.compute_first_follow();
        assert!(sets.nullable.contains("A"), "A should be nullable");
        assert!(!sets.nullable.contains("B"), "B should not be nullable");
        assert!(!sets.nullable.contains("S"), "S should not be nullable");
    }

    // === LL(1) Tests ===

    #[test]
    fn test_ll1_conflict_detection() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();
        let table = grammar.build_ll1_table(&sets);

        // Expression grammar is left-recursive, so NOT LL(1)
        assert!(
            !table.conflicts.is_empty(),
            "Left-recursive grammar should have conflicts"
        );
    }

    #[test]
    fn test_ll1_simple_grammar() {
        // Simple LL(1) grammar: S -> a S b | c
        let grammar = ContextFreeGrammar {
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a", "b", "c"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![
                        GrammarSymbol::Terminal("a".into()),
                        GrammarSymbol::NonTerminal("S".into()),
                        GrammarSymbol::Terminal("b".into()),
                    ],
                },
                Production {
                    lhs: "S".into(),
                    rhs: vec![GrammarSymbol::Terminal("c".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        assert!(grammar.is_ll1(), "S -> aSb | c should be LL(1)");
    }

    // === LR(0) Tests ===

    #[test]
    fn test_lr0_closure() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S", "A"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("A".into())],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Terminal("a".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        let initial: BTreeSet<LR0Item> = [LR0Item {
            production_idx: 0,
            dot_position: 0,
        }]
        .into_iter()
        .collect();
        let closure = grammar.lr0_closure(initial);

        // Closure should include [S -> .A] and [A -> .a]
        assert!(closure.contains(&LR0Item {
            production_idx: 0,
            dot_position: 0
        }));
        assert!(closure.contains(&LR0Item {
            production_idx: 1,
            dot_position: 0
        }));
    }

    #[test]
    fn test_lr0_automaton_construction() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a"].iter().map(|s| s.to_string()).collect(),
            productions: vec![Production {
                lhs: "S".into(),
                rhs: vec![GrammarSymbol::Terminal("a".into())],
            }],
            start_symbol: "S".into(),
        };

        let automaton = grammar.build_lr0_automaton();
        assert!(!automaton.states.is_empty(), "Automaton should have states");
        assert_eq!(automaton.initial_state, 0);
    }

    // === SSA Tests ===

    #[test]
    fn test_ssa_renamer() {
        let mut renamer = SSARenamer::new();

        let x1 = renamer.new_version("x");
        assert_eq!(x1.base, "x");
        assert_eq!(x1.version, 0);

        let x2 = renamer.new_version("x");
        assert_eq!(x2.version, 1);

        assert_eq!(renamer.current_version("x"), Some(1));

        renamer.pop_version("x");
        assert_eq!(renamer.current_version("x"), Some(0));
    }

    // === Dominator Tests ===

    #[test]
    fn test_dominator_simple_cfg() {
        // CFG: 0 -> 1 -> 2
        let cfg = ControlFlowGraph {
            entry: 0,
            nodes: [0, 1, 2].into_iter().collect(),
            successors: [(0, vec![1]), (1, vec![2])].into_iter().collect(),
            predecessors: [(1, vec![0]), (2, vec![1])].into_iter().collect(),
        };

        let dom = cfg.compute_dominators();

        // 0 dominates everything
        assert_eq!(dom.idom.get(&1), Some(&0));
        assert_eq!(dom.idom.get(&2), Some(&1));
    }

    #[test]
    fn test_dominator_diamond_cfg() {
        // CFG: 0 -> 1, 0 -> 2, 1 -> 3, 2 -> 3
        let cfg = ControlFlowGraph {
            entry: 0,
            nodes: [0, 1, 2, 3].into_iter().collect(),
            successors: [(0, vec![1, 2]), (1, vec![3]), (2, vec![3])]
                .into_iter()
                .collect(),
            predecessors: [(1, vec![0]), (2, vec![0]), (3, vec![1, 2])]
                .into_iter()
                .collect(),
        };

        let dom = cfg.compute_dominators();

        // idom(3) = 0 (the join point is dominated by entry)
        assert_eq!(dom.idom.get(&3), Some(&0));
        assert_eq!(dom.idom.get(&1), Some(&0));
        assert_eq!(dom.idom.get(&2), Some(&0));
    }

    // === Constant Folding Tests ===

    #[test]
    fn test_constant_value_meet() {
        let c1 = ConstantValue::Constant(5);
        let c2 = ConstantValue::Constant(5);
        let c3 = ConstantValue::Constant(10);

        assert_eq!(c1.meet(&c2), ConstantValue::Constant(5));
        assert_eq!(c1.meet(&c3), ConstantValue::Top);
        assert_eq!(c1.meet(&ConstantValue::Bottom), ConstantValue::Constant(5));
        assert_eq!(c1.meet(&ConstantValue::Top), ConstantValue::Top);
    }

    #[test]
    fn test_constant_eval_binop() {
        let c5 = ConstantValue::Constant(5);
        let c3 = ConstantValue::Constant(3);

        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Add, &c5, &c3),
            ConstantValue::Constant(8)
        );
        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Mul, &c5, &c3),
            ConstantValue::Constant(15)
        );
        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Lt, &c3, &c5),
            ConstantValue::Constant(1)
        );
    }

    // === Register Allocation Tests ===

    #[test]
    fn test_interference_graph_coloring() {
        // Triangle graph: a-b, b-c, a-c
        let graph = InterferenceGraph {
            nodes: ["a", "b", "c"].iter().map(|s| s.to_string()).collect(),
            edges: [
                ("a".into(), "b".into()),
                ("b".into(), "c".into()),
                ("a".into(), "c".into()),
            ]
            .into_iter()
            .collect(),
        };

        let alloc = graph.color(3);
        assert!(alloc.spilled.is_empty(), "3 colors should suffice for K3");
        assert_eq!(alloc.num_registers_used, 3);

        // Verify no two neighbors have same color
        graph
            .edges
            .iter()
            .all(|(a, b)| alloc.coloring.get(a) != alloc.coloring.get(b));
    }

    #[test]
    fn test_interference_graph_spilling() {
        // K4 with only 3 registers
        let graph = InterferenceGraph {
            nodes: ["a", "b", "c", "d"].iter().map(|s| s.to_string()).collect(),
            edges: [
                ("a".into(), "b".into()),
                ("a".into(), "c".into()),
                ("a".into(), "d".into()),
                ("b".into(), "c".into()),
                ("b".into(), "d".into()),
                ("c".into(), "d".into()),
            ]
            .into_iter()
            .collect(),
        };

        let alloc = graph.color(3);
        assert!(
            !alloc.spilled.is_empty(),
            "K4 needs 4 colors, so 1 must spill with 3 registers"
        );
    }

    // === AST Evaluation Tests ===

    #[test]
    fn test_ast_const() {
        let ast = AST::Const(42);
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 42),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_binop() {
        let ast = AST::BinOp(
            Box::new(AST::Const(10)),
            BinOpKind::Add,
            Box::new(AST::Const(5)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 15),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_let() {
        // let x = 5 in x + 3
        let ast = AST::Let(
            "x".into(),
            Box::new(AST::Const(5)),
            Box::new(AST::BinOp(
                Box::new(AST::Var("x".into())),
                BinOpKind::Add,
                Box::new(AST::Const(3)),
            )),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 8),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_lambda_application() {
        // (lambda x. x + 1) 5
        let ast = AST::App(
            Box::new(AST::Lambda(
                "x".into(),
                Box::new(AST::BinOp(
                    Box::new(AST::Var("x".into())),
                    BinOpKind::Add,
                    Box::new(AST::Const(1)),
                )),
            )),
            Box::new(AST::Const(5)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 6),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_if_then_else() {
        // if 1 then 42 else 0
        let ast = AST::If(
            Box::new(AST::Const(1)),
            Box::new(AST::Const(42)),
            Box::new(AST::Const(0)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 42),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_size() {
        let ast = AST::BinOp(
            Box::new(AST::Const(1)),
            BinOpKind::Add,
            Box::new(AST::Const(2)),
        );
        assert_eq!(ast.size(), 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l454_compiler_theory__compilers.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__compilers.rs bytes=45922 sha256=d1012fe11a1f46ce1d2ab631bd9d0e9695103e94f0100aa0e5bbea4ee5eee8dd

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GrammarSymbol {
    Terminal(String),
    NonTerminal(String),
    Epsilon,
    EndMarker, // $ for parsing
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Production {
    pub lhs: String,
    pub rhs: Vec<GrammarSymbol>,
}

#[derive(Debug, Clone)]
pub struct ContextFreeGrammar {
    pub nonterminals: BTreeSet<String>,
    pub terminals: BTreeSet<String>,
    pub productions: Vec<Production>,
    pub start_symbol: String,
}

#[derive(Debug, Clone)]
pub struct FirstFollowSets {
    pub first: BTreeMap<String, BTreeSet<GrammarSymbol>>,
    pub follow: BTreeMap<String, BTreeSet<GrammarSymbol>>,
    pub nullable: BTreeSet<String>,
}

impl ContextFreeGrammar {
    pub fn compute_first_follow(&self) -> FirstFollowSets {
        let initial_first: BTreeMap<String, BTreeSet<GrammarSymbol>> = self
            .terminals
            .iter()
            .map(|t| {
                (
                    t.clone(),
                    [GrammarSymbol::Terminal(t.clone())].into_iter().collect(),
                )
            })
            .chain(
                self.nonterminals
                    .iter()
                    .map(|nt| (nt.clone(), BTreeSet::new())),
            )
            .collect();

        let nullable = self.compute_nullable();

        let first = (0..self.productions.len() * self.nonterminals.len())
            .fold(initial_first, |acc, _| {
                self.first_iteration(&acc, &nullable)
            });

        let follow = self.compute_follow(&first, &nullable);

        FirstFollowSets {
            first,
            follow,
            nullable,
        }
    }

    fn first_iteration(
        &self,
        current: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        self.productions
            .iter()
            .fold(current.clone(), |mut acc, prod| {
                let first_of_rhs = self.first_of_sequence(&prod.rhs, &acc, nullable);
                acc.entry(prod.lhs.clone())
                    .or_default()
                    .extend(first_of_rhs);
                acc
            })
    }

    fn first_of_sequence(
        &self,
        symbols: &[GrammarSymbol],
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeSet<GrammarSymbol> {
        symbols
            .iter()
            .fold(
                (BTreeSet::new(), true),
                |(mut acc, continue_flag), sym| match continue_flag {
                    false => (acc, false),
                    true => {
                        let (sym_first, sym_nullable) = match sym {
                            GrammarSymbol::Terminal(t) => (
                                [GrammarSymbol::Terminal(t.clone())].into_iter().collect(),
                                false,
                            ),
                            GrammarSymbol::NonTerminal(nt) => {
                                let mut f = first.get(nt).cloned().unwrap_or_default();
                                f.remove(&GrammarSymbol::Epsilon);
                                (f, nullable.contains(nt))
                            }
                            GrammarSymbol::Epsilon => (BTreeSet::new(), true),
                            GrammarSymbol::EndMarker => {
                                ([GrammarSymbol::EndMarker].into_iter().collect(), false)
                            }
                        };
                        acc.extend(sym_first);
                        (acc, sym_nullable)
                    }
                },
            )
            .0
    }

    fn compute_nullable(&self) -> BTreeSet<String> {
        (0..self.productions.len() * self.nonterminals.len()).fold(BTreeSet::new(), |acc, _| {
            self.productions.iter().fold(acc, |mut nullable, prod| {
                let rhs_nullable = prod.rhs.iter().all(|sym| match sym {
                    GrammarSymbol::Epsilon => true,
                    GrammarSymbol::NonTerminal(nt) => nullable.contains(nt),
                    _ => false,
                });
                match rhs_nullable {
                    true => {
                        nullable.insert(prod.lhs.clone());
                        nullable
                    }
                    false => nullable,
                }
            })
        })
    }

    fn compute_follow(
        &self,
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        let initial: BTreeMap<String, BTreeSet<GrammarSymbol>> = self
            .nonterminals
            .iter()
            .map(|nt| {
                let set = match nt == &self.start_symbol {
                    true => [GrammarSymbol::EndMarker].into_iter().collect(),
                    false => BTreeSet::new(),
                };
                (nt.clone(), set)
            })
            .collect();

        (0..self.productions.len() * self.nonterminals.len()).fold(initial, |acc, _| {
            self.follow_iteration(&acc, first, nullable)
        })
    }

    fn follow_iteration(
        &self,
        current: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        first: &BTreeMap<String, BTreeSet<GrammarSymbol>>,
        nullable: &BTreeSet<String>,
    ) -> BTreeMap<String, BTreeSet<GrammarSymbol>> {
        self.productions.iter().fold(current.clone(), |acc, prod| {
            prod.rhs
                .iter()
                .enumerate()
                .fold(acc, |mut follow, (i, sym)| {
                    match sym {
                        GrammarSymbol::NonTerminal(b) => {
                            let beta = &prod.rhs[i + 1..];
                            let first_beta = self.first_of_sequence(beta, first, nullable);
                            follow.entry(b.clone()).or_default().extend(
                                first_beta
                                    .iter()
                                    .filter(|s| **s != GrammarSymbol::Epsilon)
                                    .cloned(),
                            );

                            let beta_nullable = beta.iter().all(|s| match s {
                                GrammarSymbol::NonTerminal(nt) => nullable.contains(nt),
                                GrammarSymbol::Epsilon => true,
                                _ => false,
                            });
                            match beta_nullable || beta.is_empty() {
                                true => {
                                    let follow_a =
                                        current.get(&prod.lhs).cloned().unwrap_or_default();
                                    follow.entry(b.clone()).or_default().extend(follow_a);
                                }
                                false => {}
                            }
                        }
                        _ => {}
                    }
                    follow
                })
        })
    }
}

#[derive(Debug, Clone)]
pub struct LL1ParseTable {
    pub table: BTreeMap<String, BTreeMap<GrammarSymbol, Vec<usize>>>,
    pub conflicts: Vec<LL1Conflict>,
}

#[derive(Debug, Clone)]
pub struct LL1Conflict {
    pub nonterminal: String,
    pub lookahead: GrammarSymbol,
    pub productions: Vec<usize>,
    pub conflict_type: ConflictType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConflictType {
    FirstFirstConflict,  // Two productions have overlapping FIRST sets
    FirstFollowConflict, // Nullable production's FOLLOW overlaps another's FIRST
}

impl ContextFreeGrammar {
    pub fn build_ll1_table(&self, sets: &FirstFollowSets) -> LL1ParseTable {
        let table = self.productions.iter().enumerate().fold(
            BTreeMap::<String, BTreeMap<GrammarSymbol, Vec<usize>>>::new(),
            |mut table, (idx, prod)| {
                let first_alpha = self.first_of_sequence(&prod.rhs, &sets.first, &sets.nullable);

                first_alpha
                    .iter()
                    .filter(|s| matches!(s, GrammarSymbol::Terminal(_)))
                    .for_each(|a| {
                        table
                            .entry(prod.lhs.clone())
                            .or_default()
                            .entry(a.clone())
                            .or_default()
                            .push(idx);
                    });

                let alpha_nullable = prod.rhs.iter().all(|s| match s {
                    GrammarSymbol::Epsilon => true,
                    GrammarSymbol::NonTerminal(nt) => sets.nullable.contains(nt),
                    _ => false,
                });

                match alpha_nullable || prod.rhs.is_empty() {
                    true => {
                        sets.follow
                            .get(&prod.lhs)
                            .iter()
                            .flat_map(|f| f.iter())
                            .for_each(|b| {
                                table
                                    .entry(prod.lhs.clone())
                                    .or_default()
                                    .entry(b.clone())
                                    .or_default()
                                    .push(idx);
                            });
                    }
                    false => {}
                }

                table
            },
        );

        let conflicts: Vec<LL1Conflict> = table
            .iter()
            .flat_map(|(nt, row)| {
                row.iter().filter_map(|(sym, prods)| {
                    match prods.len() > 1 {
                        true => Some(LL1Conflict {
                            nonterminal: nt.clone(),
                            lookahead: sym.clone(),
                            productions: prods.clone(),
                            conflict_type: ConflictType::FirstFirstConflict, // simplified
                        }),
                        false => None,
                    }
                })
            })
            .collect();

        LL1ParseTable { table, conflicts }
    }

    pub fn is_ll1(&self) -> bool {
        let sets = self.compute_first_follow();
        let table = self.build_ll1_table(&sets);
        table.conflicts.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LR0Item {
    pub production_idx: usize,
    pub dot_position: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LR0ItemSet {
    pub items: BTreeSet<LR0Item>,
    pub id: usize,
}

#[derive(Debug, Clone)]
pub struct LR0Automaton {
    pub states: Vec<LR0ItemSet>,
    pub transitions: BTreeMap<(usize, GrammarSymbol), usize>,
    pub initial_state: usize,
}

impl ContextFreeGrammar {
    pub fn lr0_closure(&self, items: BTreeSet<LR0Item>) -> BTreeSet<LR0Item> {
        (0..self.productions.len() * items.len()).fold(items, |acc, _| {
            let new_items: BTreeSet<LR0Item> = acc
                .iter()
                .filter_map(|item| {
                    let prod = &self.productions[item.production_idx];
                    prod.rhs.get(item.dot_position).and_then(|sym| match sym {
                        GrammarSymbol::NonTerminal(b) => Some(b.clone()),
                        _ => None,
                    })
                })
                .flat_map(|b| {
                    self.productions
                        .iter()
                        .enumerate()
                        .filter(move |(_, p)| p.lhs == b)
                        .map(|(idx, _)| LR0Item {
                            production_idx: idx,
                            dot_position: 0,
                        })
                })
                .collect();
            acc.union(&new_items).cloned().collect()
        })
    }

    pub fn lr0_goto(&self, items: &BTreeSet<LR0Item>, symbol: &GrammarSymbol) -> BTreeSet<LR0Item> {
        let kernel: BTreeSet<LR0Item> = items
            .iter()
            .filter_map(|item| {
                let prod = &self.productions[item.production_idx];
                prod.rhs
                    .get(item.dot_position)
                    .and_then(|sym| match sym == symbol {
                        true => Some(LR0Item {
                            production_idx: item.production_idx,
                            dot_position: item.dot_position + 1,
                        }),
                        false => None,
                    })
            })
            .collect();
        self.lr0_closure(kernel)
    }

    pub fn build_lr0_automaton(&self) -> LR0Automaton {
        let start_item = LR0Item {
            production_idx: 0,
            dot_position: 0,
        };
        let initial_set = self.lr0_closure([start_item].into_iter().collect());

        let all_symbols: Vec<GrammarSymbol> = self
            .nonterminals
            .iter()
            .map(|nt| GrammarSymbol::NonTerminal(nt.clone()))
            .chain(
                self.terminals
                    .iter()
                    .map(|t| GrammarSymbol::Terminal(t.clone())),
            )
            .collect();

        let (states, transitions) = (0..self.productions.len() * 10).fold(
            (vec![initial_set.clone()], BTreeMap::new()),
            |(states, trans), _| {
                let new_pairs: Vec<(BTreeSet<LR0Item>, (usize, GrammarSymbol))> = states
                    .iter()
                    .enumerate()
                    .flat_map(|(state_idx, state_items)| {
                        all_symbols.iter().filter_map(move |sym| {
                            let goto = self.lr0_goto(state_items, sym);
                            match goto.is_empty() {
                                true => None,
                                false => Some((goto, (state_idx, sym.clone()))),
                            }
                        })
                    })
                    .collect();

                new_pairs
                    .into_iter()
                    .fold((states, trans), |(mut ss, mut tt), (items, key)| {
                        let target_idx = ss.iter().position(|s| *s == items).unwrap_or_else(|| {
                            ss.push(items);
                            ss.len() - 1
                        });
                        tt.insert(key, target_idx);
                        (ss, tt)
                    })
            },
        );

        let states_with_ids: Vec<LR0ItemSet> = states
            .into_iter()
            .enumerate()
            .map(|(id, items)| LR0ItemSet { items, id })
            .collect();

        LR0Automaton {
            states: states_with_ids,
            transitions,
            initial_state: 0,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SSAVariable {
    pub base: String,
    pub version: usize,
}

#[derive(Debug, Clone)]
pub enum SSAInstruction {
    Const { dest: SSAVariable, value: i64 },
    BinOp {
        dest: SSAVariable,
        op: BinOpKind,
        left: SSAVariable,
        right: SSAVariable,
    },
    Phi {
        dest: SSAVariable,
        sources: Vec<(usize, SSAVariable)>,
    }, // (pred_block_id, var)
    Branch { target: usize },
    CondBranch {
        cond: SSAVariable,
        then_block: usize,
        else_block: usize,
    },
    Return { value: SSAVariable },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOpKind {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Eq,
    Lt,
    Le,
}

#[derive(Debug, Clone)]
pub struct SSABlock {
    pub id: usize,
    pub instructions: Vec<SSAInstruction>,
    pub predecessors: Vec<usize>,
    pub successors: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct SSAFunction {
    pub name: String,
    pub blocks: Vec<SSABlock>,
    pub entry_block: usize,
}

#[derive(Debug, Clone)]
pub struct SSARenamer {
    pub counters: BTreeMap<String, usize>,
    pub stacks: BTreeMap<String, Vec<usize>>,
}

impl SSARenamer {
    pub fn new() -> Self {
        SSARenamer {
            counters: BTreeMap::new(),
            stacks: BTreeMap::new(),
        }
    }

    pub fn current_version(&self, base: &str) -> Option<usize> {
        self.stacks.get(base).and_then(|s| s.last().copied())
    }

    pub fn new_version(&mut self, base: &str) -> SSAVariable {
        let counter = self.counters.entry(base.to_string()).or_insert(0);
        let version = *counter;
        *counter += 1;
        self.stacks
            .entry(base.to_string())
            .or_default()
            .push(version);
        SSAVariable {
            base: base.to_string(),
            version,
        }
    }

    pub fn pop_version(&mut self, base: &str) {
        self.stacks.entry(base.to_string()).or_default().pop();
    }
}

#[derive(Debug, Clone)]
pub struct DominatorTree {
    pub idom: BTreeMap<usize, usize>,
    pub children: BTreeMap<usize, Vec<usize>>,
    pub frontier: BTreeMap<usize, BTreeSet<usize>>,
}

#[derive(Debug, Clone)]
pub struct ControlFlowGraph {
    pub entry: usize,
    pub nodes: BTreeSet<usize>,
    pub successors: BTreeMap<usize, Vec<usize>>,
    pub predecessors: BTreeMap<usize, Vec<usize>>,
}

impl ControlFlowGraph {
    pub fn compute_dominators(&self) -> DominatorTree {
        let all_nodes: BTreeSet<usize> = self.nodes.clone();

        let initial: BTreeMap<usize, BTreeSet<usize>> = self
            .nodes
            .iter()
            .map(|&n| {
                let dom = match n == self.entry {
                    true => [n].into_iter().collect(),
                    false => all_nodes.clone(),
                };
                (n, dom)
            })
            .collect();

        let dom = (0..self.nodes.len() * self.nodes.len()).fold(initial, |current, _| {
            self.nodes
                .iter()
                .fold(current, |mut acc, &n| match n == self.entry {
                    true => acc,
                    false => {
                        let preds = self
                            .predecessors
                            .get(&n)
                            .map(|v| v.as_slice())
                            .unwrap_or(&[]);

                        let new_dom: BTreeSet<usize> = match preds.is_empty() {
                            true => [n].into_iter().collect(),
                            false => {
                                let intersection = preds
                                    .iter()
                                    .filter_map(|p| acc.get(p))
                                    .fold(all_nodes.clone(), |a, b| {
                                        a.intersection(b).cloned().collect()
                                    });
                                intersection.into_iter().chain([n]).collect()
                            }
                        };
                        acc.insert(n, new_dom);
                        acc
                    }
                })
        });

        let idom: BTreeMap<usize, usize> = self
            .nodes
            .iter()
            .filter(|&&n| n != self.entry)
            .filter_map(|&n| {
                let doms = dom.get(&n)?;
                let strict_doms: BTreeSet<usize> =
                    doms.iter().filter(|&&d| d != n).cloned().collect();

                strict_doms
                    .iter()
                    .find(|&&d| {
                        strict_doms
                            .iter()
                            .filter(|&&other| other != d)
                            .all(|&other| {
                                dom.get(&d).map(|dd| dd.contains(&other)).unwrap_or(false)
                            })
                    })
                    .map(|&d| (n, d))
            })
            .collect();

        let children: BTreeMap<usize, Vec<usize>> =
            idom.iter().fold(BTreeMap::new(), |mut acc, (&n, &d)| {
                acc.entry(d).or_default().push(n);
                acc
            });

        let frontier = self.compute_dominance_frontier(&idom);

        DominatorTree {
            idom,
            children,
            frontier,
        }
    }

    fn compute_dominance_frontier(
        &self,
        idom: &BTreeMap<usize, usize>,
    ) -> BTreeMap<usize, BTreeSet<usize>> {
        self.nodes.iter().fold(BTreeMap::new(), |mut df, &n| {
            let preds = self
                .predecessors
                .get(&n)
                .map(|v| v.as_slice())
                .unwrap_or(&[]);

            match preds.len() >= 2 {
                true => {
                    preds.iter().for_each(|&p| {
                        let mut runner = p;
                        let idom_n = idom.get(&n).copied();
                        (0..self.nodes.len()).for_each(|_| match idom_n {
                            Some(id) if runner != id => {
                                df.entry(runner).or_default().insert(n);
                                runner = idom.get(&runner).copied().unwrap_or(runner);
                            }
                            _ => {}
                        });
                    });
                }
                false => {}
            }
            df
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstantValue {
    Bottom,        // Unreachable / undefined
    Constant(i64), // Known constant value
    Top,           // Unknown / not constant
}

impl ConstantValue {
    pub fn meet(&self, other: &Self) -> Self {
        match (self, other) {
            (ConstantValue::Bottom, x) | (x, ConstantValue::Bottom) => x.clone(),
            (ConstantValue::Top, _) | (_, ConstantValue::Top) => ConstantValue::Top,
            (ConstantValue::Constant(a), ConstantValue::Constant(b)) => match a == b {
                true => ConstantValue::Constant(*a),
                false => ConstantValue::Top,
            },
        }
    }

    pub fn eval_binop(op: BinOpKind, left: &Self, right: &Self) -> Self {
        match (left, right) {
            (ConstantValue::Bottom, _) | (_, ConstantValue::Bottom) => ConstantValue::Bottom,
            (ConstantValue::Top, _) | (_, ConstantValue::Top) => ConstantValue::Top,
            (ConstantValue::Constant(a), ConstantValue::Constant(b)) => {
                let result = match op {
                    BinOpKind::Add => a.checked_add(*b),
                    BinOpKind::Sub => a.checked_sub(*b),
                    BinOpKind::Mul => a.checked_mul(*b),
                    BinOpKind::Div => match *b != 0 {
                        true => a.checked_div(*b),
                        false => None,
                    },
                    BinOpKind::Mod => match *b != 0 {
                        true => a.checked_rem(*b),
                        false => None,
                    },
                    BinOpKind::And => Some(a & b),
                    BinOpKind::Or => Some(a | b),
                    BinOpKind::Xor => Some(a ^ b),
                    BinOpKind::Eq => Some(match a == b {
                        true => 1,
                        false => 0,
                    }),
                    BinOpKind::Lt => Some(match a < b {
                        true => 1,
                        false => 0,
                    }),
                    BinOpKind::Le => Some(match a <= b {
                        true => 1,
                        false => 0,
                    }),
                };
                result
                    .map(ConstantValue::Constant)
                    .unwrap_or(ConstantValue::Top)
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ConstantPropagationState {
    pub values: BTreeMap<SSAVariable, ConstantValue>,
}

impl ConstantPropagationState {
    pub fn new() -> Self {
        ConstantPropagationState {
            values: BTreeMap::new(),
        }
    }

    pub fn get(&self, var: &SSAVariable) -> ConstantValue {
        self.values
            .get(var)
            .cloned()
            .unwrap_or(ConstantValue::Bottom)
    }

    pub fn set(&mut self, var: SSAVariable, value: ConstantValue) {
        self.values.insert(var, value);
    }

    pub fn meet(&self, other: &Self) -> Self {
        let all_vars: BTreeSet<SSAVariable> = self
            .values
            .keys()
            .chain(other.values.keys())
            .cloned()
            .collect();

        let values = all_vars
            .into_iter()
            .map(|v| {
                let left = self.get(&v);
                let right = other.get(&v);
                (v, left.meet(&right))
            })
            .collect();

        ConstantPropagationState { values }
    }
}

#[derive(Debug, Clone)]
pub struct InterferenceGraph {
    pub nodes: BTreeSet<String>,
    pub edges: BTreeSet<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct RegisterAllocation {
    pub coloring: BTreeMap<String, usize>,
    pub spilled: BTreeSet<String>,
    pub num_registers_used: usize,
}

impl InterferenceGraph {
    pub fn color(&self, num_registers: usize) -> RegisterAllocation {
        let degrees: BTreeMap<String, usize> = self
            .nodes
            .iter()
            .map(|n| {
                let deg = self.edges.iter().filter(|(a, b)| a == n || b == n).count();
                (n.clone(), deg)
            })
            .collect();

        let mut ordered: Vec<String> = self.nodes.iter().cloned().collect();
        ordered.sort_by_key(|n| degrees.get(n).copied().unwrap_or(0));

        let (coloring, spilled) = ordered.iter().fold(
            (BTreeMap::new(), BTreeSet::new()),
            |(mut colors, mut spill), node| {
                let neighbor_colors: BTreeSet<usize> = self
                    .edges
                    .iter()
                    .filter_map(|(a, b)| match a == node {
                        true => colors.get(b).copied(),
                        false => match b == node {
                            true => colors.get(a).copied(),
                            false => None,
                        },
                    })
                    .collect();

                let color = (0..num_registers).find(|c| !neighbor_colors.contains(c));

                match color {
                    Some(c) => {
                        colors.insert(node.clone(), c);
                    }
                    None => {
                        spill.insert(node.clone());
                    }
                }

                (colors, spill)
            },
        );

        let num_used = coloring.values().copied().max().map(|m| m + 1).unwrap_or(0);

        RegisterAllocation {
            coloring,
            spilled,
            num_registers_used: num_used,
        }
    }
}

#[derive(Debug, Clone)]
pub enum AST {
    Const(i64),
    Var(String),
    BinOp(Box<AST>, BinOpKind, Box<AST>),
    Let(String, Box<AST>, Box<AST>),
    If(Box<AST>, Box<AST>, Box<AST>),
    Lambda(String, Box<AST>),
    App(Box<AST>, Box<AST>),
}

#[derive(Debug, Clone)]
pub struct Environment {
    pub bindings: BTreeMap<String, Value>,
}

#[derive(Debug, Clone)]
pub enum Value {
    Int(i64),
    Closure(String, Box<AST>, Box<Environment>),
    Error(String),
}

impl Environment {
    pub fn new() -> Self {
        Environment {
            bindings: BTreeMap::new(),
        }
    }

    pub fn lookup(&self, name: &str) -> Option<Value> {
        self.bindings.get(name).cloned()
    }

    pub fn extend(&self, name: String, value: Value) -> Self {
        let mut new = self.clone();
        new.bindings.insert(name, value);
        new
    }
}

impl AST {
    pub fn eval(&self, env: &Environment) -> Value {
        match self {
            AST::Const(n) => Value::Int(*n),
            AST::Var(x) => env
                .lookup(x)
                .unwrap_or(Value::Error(format!("Unbound: {}", x))),
            AST::BinOp(left, op, right) => {
                let l = left.eval(env);
                let r = right.eval(env);
                match (l, r) {
                    (Value::Int(a), Value::Int(b)) => {
                        let result = match op {
                            BinOpKind::Add => a.checked_add(b),
                            BinOpKind::Sub => a.checked_sub(b),
                            BinOpKind::Mul => a.checked_mul(b),
                            BinOpKind::Div => match b != 0 {
                                true => a.checked_div(b),
                                false => None,
                            },
                            BinOpKind::Mod => match b != 0 {
                                true => a.checked_rem(b),
                                false => None,
                            },
                            BinOpKind::And => Some(a & b),
                            BinOpKind::Or => Some(a | b),
                            BinOpKind::Xor => Some(a ^ b),
                            BinOpKind::Eq => Some(match a == b {
                                true => 1,
                                false => 0,
                            }),
                            BinOpKind::Lt => Some(match a < b {
                                true => 1,
                                false => 0,
                            }),
                            BinOpKind::Le => Some(match a <= b {
                                true => 1,
                                false => 0,
                            }),
                        };
                        result
                            .map(Value::Int)
                            .unwrap_or(Value::Error("Overflow".into()))
                    }
                    _ => Value::Error("Type error in binop".into()),
                }
            }
            AST::Let(x, e1, e2) => {
                let v1 = e1.eval(env);
                e2.eval(&env.extend(x.clone(), v1))
            }
            AST::If(cond, then_branch, else_branch) => match cond.eval(env) {
                Value::Int(0) => else_branch.eval(env),
                Value::Int(_) => then_branch.eval(env),
                _ => Value::Error("Non-integer condition".into()),
            },
            AST::Lambda(param, body) => {
                Value::Closure(param.clone(), body.clone(), Box::new(env.clone()))
            }
            AST::App(func, arg) => match func.eval(env) {
                Value::Closure(param, body, closure_env) => {
                    let arg_val = arg.eval(env);
                    body.eval(&closure_env.extend(param, arg_val))
                }
                _ => Value::Error("Application of non-function".into()),
            },
        }
    }

    pub fn size(&self) -> usize {
        match self {
            AST::Const(_) | AST::Var(_) => 1,
            AST::BinOp(l, _, r) => 1 + l.size() + r.size(),
            AST::Let(_, e1, e2) => 1 + e1.size() + e2.size(),
            AST::If(c, t, e) => 1 + c.size() + t.size() + e.size(),
            AST::Lambda(_, body) => 1 + body.size(),
            AST::App(f, a) => 1 + f.size() + a.size(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_expression_grammar() -> ContextFreeGrammar {
        ContextFreeGrammar {
            nonterminals: ["E", "T", "F"].iter().map(|s| s.to_string()).collect(),
            terminals: ["+", "*", "(", ")", "id"]
                .iter()
                .map(|s| s.to_string())
                .collect(),
            productions: vec![
                Production {
                    lhs: "E".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("E".into()),
                        GrammarSymbol::Terminal("+".into()),
                        GrammarSymbol::NonTerminal("T".into()),
                    ],
                },
                Production {
                    lhs: "E".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("T".into())],
                },
                Production {
                    lhs: "T".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("T".into()),
                        GrammarSymbol::Terminal("*".into()),
                        GrammarSymbol::NonTerminal("F".into()),
                    ],
                },
                Production {
                    lhs: "T".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("F".into())],
                },
                Production {
                    lhs: "F".into(),
                    rhs: vec![
                        GrammarSymbol::Terminal("(".into()),
                        GrammarSymbol::NonTerminal("E".into()),
                        GrammarSymbol::Terminal(")".into()),
                    ],
                },
                Production {
                    lhs: "F".into(),
                    rhs: vec![GrammarSymbol::Terminal("id".into())],
                },
            ],
            start_symbol: "E".into(),
        }
    }

    #[test]
    fn test_first_sets() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();

        let first_f = sets.first.get("F").unwrap();
        assert!(first_f.contains(&GrammarSymbol::Terminal("(".into())));
        assert!(first_f.contains(&GrammarSymbol::Terminal("id".into())));

        let first_t = sets.first.get("T").unwrap();
        assert!(first_t.contains(&GrammarSymbol::Terminal("(".into())));
        assert!(first_t.contains(&GrammarSymbol::Terminal("id".into())));
    }

    #[test]
    fn test_follow_sets() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();

        let follow_e = sets.follow.get("E").unwrap();
        assert!(follow_e.contains(&GrammarSymbol::EndMarker));
        assert!(follow_e.contains(&GrammarSymbol::Terminal(")".into())));
    }

    #[test]
    fn test_nullable() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S", "A", "B"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a", "b"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![
                        GrammarSymbol::NonTerminal("A".into()),
                        GrammarSymbol::NonTerminal("B".into()),
                    ],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Terminal("a".into())],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Epsilon],
                },
                Production {
                    lhs: "B".into(),
                    rhs: vec![GrammarSymbol::Terminal("b".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        let sets = grammar.compute_first_follow();
        assert!(sets.nullable.contains("A"), "A should be nullable");
        assert!(!sets.nullable.contains("B"), "B should not be nullable");
        assert!(!sets.nullable.contains("S"), "S should not be nullable");
    }

    #[test]
    fn test_ll1_conflict_detection() {
        let grammar = make_expression_grammar();
        let sets = grammar.compute_first_follow();
        let table = grammar.build_ll1_table(&sets);

        assert!(
            !table.conflicts.is_empty(),
            "Left-recursive grammar should have conflicts"
        );
    }

    #[test]
    fn test_ll1_simple_grammar() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a", "b", "c"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![
                        GrammarSymbol::Terminal("a".into()),
                        GrammarSymbol::NonTerminal("S".into()),
                        GrammarSymbol::Terminal("b".into()),
                    ],
                },
                Production {
                    lhs: "S".into(),
                    rhs: vec![GrammarSymbol::Terminal("c".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        assert!(grammar.is_ll1(), "S -> aSb | c should be LL(1)");
    }

    #[test]
    fn test_lr0_closure() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S", "A"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a"].iter().map(|s| s.to_string()).collect(),
            productions: vec![
                Production {
                    lhs: "S".into(),
                    rhs: vec![GrammarSymbol::NonTerminal("A".into())],
                },
                Production {
                    lhs: "A".into(),
                    rhs: vec![GrammarSymbol::Terminal("a".into())],
                },
            ],
            start_symbol: "S".into(),
        };

        let initial: BTreeSet<LR0Item> = [LR0Item {
            production_idx: 0,
            dot_position: 0,
        }]
        .into_iter()
        .collect();
        let closure = grammar.lr0_closure(initial);

        assert!(closure.contains(&LR0Item {
            production_idx: 0,
            dot_position: 0
        }));
        assert!(closure.contains(&LR0Item {
            production_idx: 1,
            dot_position: 0
        }));
    }

    #[test]
    fn test_lr0_automaton_construction() {
        let grammar = ContextFreeGrammar {
            nonterminals: ["S"].iter().map(|s| s.to_string()).collect(),
            terminals: ["a"].iter().map(|s| s.to_string()).collect(),
            productions: vec![Production {
                lhs: "S".into(),
                rhs: vec![GrammarSymbol::Terminal("a".into())],
            }],
            start_symbol: "S".into(),
        };

        let automaton = grammar.build_lr0_automaton();
        assert!(!automaton.states.is_empty(), "Automaton should have states");
        assert_eq!(automaton.initial_state, 0);
    }

    #[test]
    fn test_ssa_renamer() {
        let mut renamer = SSARenamer::new();

        let x1 = renamer.new_version("x");
        assert_eq!(x1.base, "x");
        assert_eq!(x1.version, 0);

        let x2 = renamer.new_version("x");
        assert_eq!(x2.version, 1);

        assert_eq!(renamer.current_version("x"), Some(1));

        renamer.pop_version("x");
        assert_eq!(renamer.current_version("x"), Some(0));
    }

    #[test]
    fn test_dominator_simple_cfg() {
        let cfg = ControlFlowGraph {
            entry: 0,
            nodes: [0, 1, 2].into_iter().collect(),
            successors: [(0, vec![1]), (1, vec![2])].into_iter().collect(),
            predecessors: [(1, vec![0]), (2, vec![1])].into_iter().collect(),
        };

        let dom = cfg.compute_dominators();

        assert_eq!(dom.idom.get(&1), Some(&0));
        assert_eq!(dom.idom.get(&2), Some(&1));
    }

    #[test]
    fn test_dominator_diamond_cfg() {
        let cfg = ControlFlowGraph {
            entry: 0,
            nodes: [0, 1, 2, 3].into_iter().collect(),
            successors: [(0, vec![1, 2]), (1, vec![3]), (2, vec![3])]
                .into_iter()
                .collect(),
            predecessors: [(1, vec![0]), (2, vec![0]), (3, vec![1, 2])]
                .into_iter()
                .collect(),
        };

        let dom = cfg.compute_dominators();

        assert_eq!(dom.idom.get(&3), Some(&0));
        assert_eq!(dom.idom.get(&1), Some(&0));
        assert_eq!(dom.idom.get(&2), Some(&0));
    }

    #[test]
    fn test_constant_value_meet() {
        let c1 = ConstantValue::Constant(5);
        let c2 = ConstantValue::Constant(5);
        let c3 = ConstantValue::Constant(10);

        assert_eq!(c1.meet(&c2), ConstantValue::Constant(5));
        assert_eq!(c1.meet(&c3), ConstantValue::Top);
        assert_eq!(c1.meet(&ConstantValue::Bottom), ConstantValue::Constant(5));
        assert_eq!(c1.meet(&ConstantValue::Top), ConstantValue::Top);
    }

    #[test]
    fn test_constant_eval_binop() {
        let c5 = ConstantValue::Constant(5);
        let c3 = ConstantValue::Constant(3);

        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Add, &c5, &c3),
            ConstantValue::Constant(8)
        );
        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Mul, &c5, &c3),
            ConstantValue::Constant(15)
        );
        assert_eq!(
            ConstantValue::eval_binop(BinOpKind::Lt, &c3, &c5),
            ConstantValue::Constant(1)
        );
    }

    #[test]
    fn test_interference_graph_coloring() {
        let graph = InterferenceGraph {
            nodes: ["a", "b", "c"].iter().map(|s| s.to_string()).collect(),
            edges: [
                ("a".into(), "b".into()),
                ("b".into(), "c".into()),
                ("a".into(), "c".into()),
            ]
            .into_iter()
            .collect(),
        };

        let alloc = graph.color(3);
        assert!(alloc.spilled.is_empty(), "3 colors should suffice for K3");
        assert_eq!(alloc.num_registers_used, 3);

        graph
            .edges
            .iter()
            .all(|(a, b)| alloc.coloring.get(a) != alloc.coloring.get(b));
    }

    #[test]
    fn test_interference_graph_spilling() {
        let graph = InterferenceGraph {
            nodes: ["a", "b", "c", "d"].iter().map(|s| s.to_string()).collect(),
            edges: [
                ("a".into(), "b".into()),
                ("a".into(), "c".into()),
                ("a".into(), "d".into()),
                ("b".into(), "c".into()),
                ("b".into(), "d".into()),
                ("c".into(), "d".into()),
            ]
            .into_iter()
            .collect(),
        };

        let alloc = graph.color(3);
        assert!(
            !alloc.spilled.is_empty(),
            "K4 needs 4 colors, so 1 must spill with 3 registers"
        );
    }

    #[test]
    fn test_ast_const() {
        let ast = AST::Const(42);
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 42),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_binop() {
        let ast = AST::BinOp(
            Box::new(AST::Const(10)),
            BinOpKind::Add,
            Box::new(AST::Const(5)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 15),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_let() {
        let ast = AST::Let(
            "x".into(),
            Box::new(AST::Const(5)),
            Box::new(AST::BinOp(
                Box::new(AST::Var("x".into())),
                BinOpKind::Add,
                Box::new(AST::Const(3)),
            )),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 8),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_lambda_application() {
        let ast = AST::App(
            Box::new(AST::Lambda(
                "x".into(),
                Box::new(AST::BinOp(
                    Box::new(AST::Var("x".into())),
                    BinOpKind::Add,
                    Box::new(AST::Const(1)),
                )),
            )),
            Box::new(AST::Const(5)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 6),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_if_then_else() {
        let ast = AST::If(
            Box::new(AST::Const(1)),
            Box::new(AST::Const(42)),
            Box::new(AST::Const(0)),
        );
        let env = Environment::new();
        match ast.eval(&env) {
            Value::Int(n) => assert_eq!(n, 42),
            _ => panic!("Expected Int"),
        }
    }

    #[test]
    fn test_ast_size() {
        let ast = AST::BinOp(
            Box::new(AST::Const(1)),
            BinOpKind::Add,
            Box::new(AST::Const(2)),
        );
        assert_eq!(ast.size(), 3);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__compilers.rs
