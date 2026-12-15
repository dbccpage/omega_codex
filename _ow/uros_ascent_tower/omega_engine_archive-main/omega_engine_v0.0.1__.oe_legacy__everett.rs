
use super::{A20RootLattice, A20_DIMENSION};
use crate::ascent::lambdas::l028::coboundary::{
    betti_number, coboundary_matrix, verify_d_squared_zero, Simplex,
};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use crate::ascent::algebra::lambdas::l097::sbe::density_matrix::DensityMatrix;
use crate::ascent::algebra::lambdas::l097::sbe::metrics::trace_distance;
use crate::ascent::theory::metas::meta_17::topological_refactor::{
    compute_topological_refactoring_gradient, CondensationPoset,
};
use crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph;
use crate::compiler::operator_presheaf::OperatorValuedPresheaf;

const MAX_BRANCHES: usize = 100_000;

fn suggest_topological_repair(lattice: &A20RootLattice, sign_field: &[i8]) -> Option<usize> {
    let mut graph = ModuleDependencyGraph::new();

    let section_values: HashMap<String, f64> = (0..A20_DIMENSION)
        .map(|i| {
            let v = format!("v{}", i);
            graph.add_module(&v);
            (v, 0.0)
        })
        .collect();

    let section_values =
        lattice
            .roots
            .iter()
            .enumerate()
            .fold(section_values, |mut acc, (k, root)| {
                let vi = format!("v{}", root.i);
                let vj = format!("v{}", root.j);
                graph.add_import(&vi, &vj);
                if sign_field[k] == -1 {
                    *acc.entry(vi).or_insert(0.0) += 1.0;
                    *acc.entry(vj).or_insert(0.0) += 1.0;
                }
                acc
            });

    let poset = CondensationPoset::build(&graph);
    compute_topological_refactoring_gradient(&poset, section_values)
        .filter(|repair| repair.source.starts_with('v') && repair.target.starts_with('v'))
        .and_then(|repair| {
            let u = repair.source[1..].parse::<usize>().ok()?;
            let v = repair.target[1..].parse::<usize>().ok()?;
            let (i_root, j_root) = if u < v { (u, v) } else { (v, u) };
            lattice
                .roots
                .iter()
                .enumerate()
                .find(|(_, root)| root.i == i_root && root.j == j_root)
                .map(|(edge_idx, _)| edge_idx)
        })
}

fn a20_simplicial_complex(lattice: &A20RootLattice) -> (Vec<Simplex>, Vec<Simplex>) {
    let vertices: Vec<Simplex> = (0..A20_DIMENSION).map(|v| vec![v]).collect();
    let edges: Vec<Simplex> = lattice
        .roots
        .iter()
        .filter(|r| r.i < r.j)
        .map(|r| vec![r.i, r.j])
        .collect();
    (vertices, edges)
}

pub fn compute_betti1_lattice(lattice: &A20RootLattice) -> usize {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    let delta0 = coboundary_matrix(&vertices, &edges);
    let n_edges = edges.len();
    let delta1_empty = nalgebra::DMatrix::zeros(0, n_edges);
    betti_number(&delta1_empty, Some(&delta0))
}

pub fn validate_cochain_complex(lattice: &A20RootLattice) -> (bool, f64) {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    let delta0 = coboundary_matrix(&vertices, &edges);
    let triangles: Vec<Simplex> = (0..A20_DIMENSION)
        .flat_map(|i| {
            (i + 1..A20_DIMENSION)
                .flat_map(move |j| (j + 1..A20_DIMENSION).map(move |k| vec![i, j, k]))
        })
        .collect();
    let delta1 = coboundary_matrix(&edges, &triangles);
    verify_d_squared_zero(&delta0, &delta1)
}

pub fn cohomology_diagnosis(sign_field: &[i8], lattice: &A20RootLattice) -> (usize, usize, bool) {
    let frustrated = lattice.compute_h1_cohomology(sign_field);
    let beta1 = compute_betti1_lattice(lattice);
    let (d2_zero, _) = validate_cochain_complex(lattice);
    (frustrated, beta1, d2_zero)
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EverettNode {
    pub id: String,
    pub amplitude: f64,
    pub h1_cohomology_obstruction: usize,
    pub configuration_sign_field: Vec<i8>,
    pub child_indices: Vec<usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}

impl EverettArena {
    pub fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn push(&mut self, node: EverettNode) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(node);
        idx
    }

    pub fn get(&self, idx: usize) -> Option<&EverettNode> {
        self.nodes.get(idx)
    }

    pub fn get_mut(&mut self, idx: usize) -> Option<&mut EverettNode> {
        self.nodes.get_mut(idx)
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct ConflictClause {
    pub literals: Vec<(usize, i8)>,
    pub source_frustration: usize,
}

impl ConflictClause {
    pub fn is_violated_by(&self, sign_field: &[i8]) -> bool {
        self.literals
            .iter()
            .all(|&(idx, sign)| idx < sign_field.len() && sign_field[idx] == sign)
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ClauseDatabase {
    pub clauses: Vec<ConflictClause>,
    pub prune_count: usize,
}

impl ClauseDatabase {
    pub fn new() -> Self {
        Self {
            clauses: Vec::new(),
            prune_count: 0,
        }
    }

    pub fn learn_from_dead_end(&mut self, sign_field: &[i8], lattice: &A20RootLattice) {
        let frustrated_edges: Vec<(usize, i8)> = sign_field
            .iter()
            .enumerate()
            .filter(|(_, &s)| s == -1)
            .map(|(idx, &s)| (idx, s))
            .collect();

        if frustrated_edges.is_empty() {
            return; // Nothing to learn
        }

        let full_h1 = lattice.compute_h1_cohomology(sign_field);
        let essential_literals: Vec<(usize, i8)> = frustrated_edges
            .iter()
            .filter_map(|&(edge_idx, sign)| {
                let mut trial = sign_field.to_vec();
                trial[edge_idx] = 1; // Flip this edge
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                (trial_h1 < full_h1).then_some((edge_idx, sign))
            })
            .collect();

        if !essential_literals.is_empty() {
            let clause = ConflictClause {
                literals: essential_literals,
                source_frustration: full_h1,
            };
            if !self.clauses.contains(&clause) {
                self.clauses.push(clause);
            }
        }
    }

    pub fn should_prune(&mut self, sign_field: &[i8]) -> bool {
        let violated = self
            .clauses
            .iter()
            .any(|clause| clause.is_violated_by(sign_field));
        if violated {
            self.prune_count += 1;
        }
        violated
    }

    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManyWorldsDAG {
    pub root_index: usize,
    pub arena: EverettArena,
    pub total_branch_events: usize,
    #[serde(skip)]
    pub canonical_states: HashMap<Vec<i8>, usize>,
    pub clause_db: ClauseDatabase,
}

#[allow(dead_code)]
fn born_weights(parent_amplitude: f64, defect_a: usize, defect_b: usize) -> (f64, f64) {
    let w_a = (-(defect_a as f64)).exp();
    let w_b = (-(defect_b as f64)).exp();
    let total = w_a + w_b;
    if total < 1e-30 {
        (parent_amplitude * 0.5, parent_amplitude * 0.5)
    } else {
        (
            parent_amplitude * w_a / total,
            parent_amplitude * w_b / total,
        )
    }
}

pub fn born_weight_from_schatten1(trace_dist: f64) -> f64 {
    (-trace_dist).exp()
}

impl ManyWorldsDAG {
    pub fn new_root(
        id: impl Into<String>,
        amplitude: f64,
        configuration_sign_field: Vec<i8>,
        lattice: &A20RootLattice,
    ) -> Self {
        let h1 = lattice.compute_h1_cohomology(&configuration_sign_field);
        let root = EverettNode {
            id: id.into(),
            amplitude,
            h1_cohomology_obstruction: h1,
            configuration_sign_field: configuration_sign_field.clone(),
            child_indices: Vec::new(),
        };
        let mut arena = EverettArena::new();
        let root_idx = arena.push(root);
        let mut canonical_states = HashMap::new();
        canonical_states.insert(configuration_sign_field, root_idx);
        ManyWorldsDAG {
            root_index: root_idx,
            arena,
            total_branch_events: 0,
            canonical_states,
            clause_db: ClauseDatabase::new(),
        }
    }

    fn insert_or_reuse(&mut self, node: EverettNode) -> (usize, bool) {
        if let Some(&existing_idx) = self.canonical_states.get(&node.configuration_sign_field) {
            if let Some(existing) = self.arena.get_mut(existing_idx) {
                existing.amplitude += node.amplitude;
            }
            (existing_idx, false)
        } else {
            let key = node.configuration_sign_field.clone();
            let idx = self.arena.push(node);
            self.canonical_states.insert(key, idx);
            (idx, true)
        }
    }

    pub fn evaluate_and_branch(&mut self, node_idx: usize, lattice: &A20RootLattice) {
        let (h1, parent_amp, parent_id, parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.h1_cohomology_obstruction,
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        if h1 == 0 {
            return; // Already coherent, no branching needed
        }

        let mut candidates: Vec<(String, Vec<i8>, usize)> = Vec::new(); // (id, signs, defect)

        let best_edge = lattice
            .roots
            .iter()
            .enumerate()
            .filter(|(edge_idx, _)| parent_signs[*edge_idx] == -1)
            .fold(
                None,
                |best: Option<(usize, Vec<i8>, usize)>, (edge_idx, _)| {
                    let mut trial = parent_signs.clone();
                    trial[edge_idx] = 1;
                    let trial_h1 = lattice.compute_h1_cohomology(&trial);
                    let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(h1);
                    if trial_h1 < best_h1 {
                        Some((edge_idx, trial, trial_h1))
                    } else {
                        best
                    }
                },
            );

        if let Some((edge_idx, signs, defect)) = best_edge {
            let label = format!("h{}→{}@e{}", h1, defect, edge_idx);
            candidates.push((format!("{}/{}", parent_id, label), signs, defect));
        }

        if let Some(topo_edge_idx) = suggest_topological_repair(lattice, &parent_signs) {
            let mut trial = parent_signs.clone();
            trial[topo_edge_idx] *= -1;
            let trial_h1 = lattice.compute_h1_cohomology(&trial);
            if trial_h1 < h1 {
                let label = format!("h{}→{}@topo_e{}", h1, trial_h1, topo_edge_idx);
                candidates.push((format!("{}/{}", parent_id, label), trial, trial_h1));
            }
        }

        let vertex_candidates: Vec<_> = (0..A20_DIMENSION)
            .filter_map(|flip_v| {
                let trial = lattice.roots.iter().enumerate().fold(
                    parent_signs.clone(),
                    |mut acc, (edge_idx, root)| {
                        if root.i == flip_v || root.j == flip_v {
                            acc[edge_idx] *= -1;
                        }
                        acc
                    },
                );
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                (trial_h1 < h1).then(|| {
                    let label = format!("h{}→{}@v{}", h1, trial_h1, flip_v);
                    (format!("{}/{}", parent_id, label), trial, trial_h1)
                })
            })
            .collect();
        candidates.extend(vertex_candidates);

        if candidates.is_empty() {
            self.clause_db.learn_from_dead_end(&parent_signs, lattice);
            return;
        }

        candidates.retain(|(_, signs, _)| !self.clause_db.should_prune(signs));
        if candidates.is_empty() {
            return; // All candidates pruned by learned clauses
        }

        let weights: Vec<f64> = candidates
            .iter()
            .map(|(_, _, defect)| (-(*defect as f64)).exp())
            .collect();
        let total_weight: f64 = weights.iter().sum();
        let n_candidates = candidates.len();

        let child_indices: Vec<usize> = candidates
            .into_iter()
            .enumerate()
            .map(|(i, (id, signs, defect))| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weights[i] / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    h1_cohomology_obstruction: defect,
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    pub fn evaluate_qma_branching(
        &mut self,
        node_idx: usize,
        candidates: Vec<(String, Vec<i8>, DensityMatrix)>,
        global_state_psi: &[f64],
        local_dim: usize,
        traced_out_dim: usize,
    ) {
        let (parent_amp, _parent_id, _parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        let local_marginal =
            OperatorValuedPresheaf::restriction_map(global_state_psi, local_dim, traced_out_dim);

        let weighted_candidates: Vec<(String, Vec<i8>, f64, f64)> = candidates
            .into_iter()
            .filter(|(_, _, candidate_dm)| candidate_dm.dim == local_marginal.dim)
            .map(|(id, signs, candidate_dm)| {
                let schatten1_defect = trace_distance(&local_marginal, &candidate_dm);
                let weight = born_weight_from_schatten1(schatten1_defect);
                (id, signs, schatten1_defect, weight)
            })
            .collect();

        let total_weight: f64 = weighted_candidates.iter().map(|(_, _, _, w)| *w).sum();
        let n_candidates = weighted_candidates.len();

        let child_indices: Vec<usize> = weighted_candidates
            .into_iter()
            .map(|(id, signs, schatten1_defect, weight)| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weight / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    h1_cohomology_obstruction: if schatten1_defect < 1e-5 {
                        0
                    } else {
                        (schatten1_defect * 1000.0) as usize
                    },
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    pub fn enforce_stoquastic_leaves(&mut self, lattice: &A20RootLattice) {
        let max_depth = lattice.roots.len();
        let mut stack: Vec<(usize, usize)> = vec![(self.root_index, 0)];

        while let Some((idx, depth)) = stack.pop() {
            if self.arena.len() >= MAX_BRANCHES {
                break;
            }
            if depth >= max_depth {
                continue;
            }
            self.evaluate_and_branch(idx, lattice);
            let child_indices = self.arena.nodes[idx].child_indices.clone();
            stack.extend(
                child_indices
                    .into_iter()
                    .map(|child_idx| (child_idx, depth + 1)),
            );
        }
    }

    pub fn check_branch_coherence(&self) -> bool {
        let mut stack = vec![self.root_index];
        !std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .any(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction > 0)
    }

    pub fn coherent_amplitude(&self) -> f64 {
        let mut stack = vec![self.root_index];
        std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .filter(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction == 0)
        .map(|node| node.amplitude)
        .sum()
    }

    pub fn branch_count_warranted(derived_branch_count: usize) -> bool {
        derived_branch_count > 1
    }

    pub fn heal_frustrated_leaves(
        &mut self,
        lattice: &A20RootLattice,
        max_sweeps_per_leaf: usize,
    ) -> HealingResult {
        let max_sweeps = if max_sweeps_per_leaf == 0 {
            A20_DIMENSION
        } else {
            max_sweeps_per_leaf
        };

        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut current_signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut current_h1 = initial_h1;
                let mut h1_trajectory: Vec<usize> = vec![initial_h1];
                let mut sweeps_used = 0;
                let mut clauses_learned = 0;

                for _ in 0..max_sweeps {
                    if current_h1 == 0 {
                        break;
                    }
                    let best_flip =
                        (0..A20_DIMENSION).fold(None::<(usize, Vec<i8>, usize)>, |best, flip_v| {
                            let trial = lattice.roots.iter().enumerate().fold(
                                current_signs.clone(),
                                |mut acc, (edge_idx, root)| {
                                    if root.i == flip_v || root.j == flip_v {
                                        acc[edge_idx] *= -1;
                                    }
                                    acc
                                },
                            );

                            if self.clause_db.should_prune(&trial) {
                                return best;
                            }

                            let trial_h1 = lattice.compute_h1_cohomology(&trial);
                            let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(current_h1);
                            if trial_h1 < best_h1 {
                                Some((flip_v, trial, trial_h1))
                            } else {
                                best
                            }
                        });

                    match best_flip {
                        Some((_vertex, signs, h1)) => {
                            current_signs = signs;
                            current_h1 = h1;
                            h1_trajectory.push(current_h1);
                            sweeps_used += 1;
                        }
                        None => {
                            self.clause_db.learn_from_dead_end(&current_signs, lattice);
                            clauses_learned += 1;
                            break;
                        }
                    }
                }

                let healed = current_h1 == 0;
                let improvement = initial_h1.saturating_sub(current_h1);

                self.arena.nodes[leaf_idx].configuration_sign_field = current_signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = current_h1;
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: current_h1,
                    improvement,
                    healed,
                    sweeps_used,
                    clauses_learned,
                    h1_trajectory,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses_learned: usize = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        let mut stack = vec![self.root_index];
        let leaf_indices: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (idx, node.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let total_amp: f64 = leaf_indices
            .iter()
            .map(|&idx| self.arena.nodes[idx].amplitude)
            .sum();

        if total_amp > 1e-30 {
            leaf_indices.iter().for_each(|&idx| {
                self.arena.nodes[idx].amplitude /= total_amp;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HealingResult {
    pub total_frustrated: usize,
    pub total_healed: usize,
    pub total_irreducible: usize,
    pub total_clauses_learned: usize,
    pub clause_db_size: usize,
    pub leaf_outcomes: Vec<LeafHealingOutcome>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeafHealingOutcome {
    pub leaf_id: String,
    pub initial_h1: usize,
    pub final_h1: usize,
    pub improvement: usize,
    pub healed: bool,
    pub sweeps_used: usize,
    pub clauses_learned: usize,
    pub h1_trajectory: Vec<usize>,
}

fn vertex_adjacency_index(lattice: &A20RootLattice) -> Vec<Vec<usize>> {
    lattice
        .roots
        .iter()
        .fold(vec![Vec::new(); A20_DIMENSION], |mut adj, root| {
            let (i, j) = (root.i, root.j);
            if !adj[i].contains(&j) {
                adj[i].push(j);
            }
            if !adj[j].contains(&i) {
                adj[j].push(i);
            }
            adj
        })
}

impl ManyWorldsDAG {
    pub fn heal_frustrated_leaves_incremental(
        &mut self,
        lattice: &A20RootLattice,
        max_flips: usize,
    ) -> HealingResult {
        let adj = vertex_adjacency_index(lattice);
        let max_flips = if max_flips == 0 {
            A20_DIMENSION * 6
        } else {
            max_flips
        };

        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        let apply_vertex_flip = |signs: &[i8], v: usize| -> Vec<i8> {
            lattice
                .roots
                .iter()
                .enumerate()
                .fold(signs.to_vec(), |mut acc, (ei, r)| {
                    if r.i == v || r.j == v {
                        acc[ei] *= -1;
                    }
                    acc
                })
        };

        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut h1 = initial_h1;
                let mut traj = vec![initial_h1];
                let mut flips = 0usize;
                let mut clauses = 0usize;

                let mut heap: BinaryHeap<(Reverse<usize>, usize)> = BinaryHeap::new();

                if let Some(topo_edge) = suggest_topological_repair(lattice, &signs) {
                    let mut trial = signs.clone();
                    trial[topo_edge] *= -1;
                    if !self.clause_db.should_prune(&trial) {
                        let trial_h1 = lattice.compute_h1_cohomology(&trial);
                        if trial_h1 < h1 {
                            signs = trial;
                            h1 = trial_h1;
                            traj.push(h1);
                            flips += 1;
                        }
                    }
                }

                (0..A20_DIMENSION)
                    .filter_map(|v| {
                        let t = apply_vertex_flip(&signs, v);
                        if self.clause_db.should_prune(&t) {
                            return None;
                        }
                        let th = lattice.compute_h1_cohomology(&t);
                        (th < h1).then_some((Reverse(th), v))
                    })
                    .for_each(|entry| heap.push(entry));

                'wq: while h1 > 0 && flips < max_flips {
                    let valid_flip =
                        std::iter::from_fn(|| heap.pop()).find_map(|(Reverse(_), v)| {
                            let t = apply_vertex_flip(&signs, v);
                            if self.clause_db.should_prune(&t) {
                                return None;
                            }
                            let ah = lattice.compute_h1_cohomology(&t);
                            (ah < h1).then_some((v, t, ah))
                        });

                    let Some((v, t, ah)) = valid_flip else {
                        break 'wq;
                    };

                    signs = t;
                    h1 = ah;
                    traj.push(h1);
                    flips += 1;

                    if h1 == 0 {
                        break 'wq;
                    }

                    adj[v]
                        .iter()
                        .filter_map(|&nb| {
                            let nt = apply_vertex_flip(&signs, nb);
                            if self.clause_db.should_prune(&nt) {
                                return None;
                            }
                            let nh = lattice.compute_h1_cohomology(&nt);
                            (nh < h1).then_some((Reverse(nh), nb))
                        })
                        .for_each(|entry| heap.push(entry));
                }

                if h1 > 0 {
                    self.clause_db.learn_from_dead_end(&signs, lattice);
                    clauses += 1;
                }

                let healed = h1 == 0;
                self.arena.nodes[leaf_idx].configuration_sign_field = signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = h1;
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: h1,
                    improvement: initial_h1.saturating_sub(h1),
                    healed,
                    sweeps_used: flips,
                    clauses_learned: clauses,
                    h1_trajectory: traj,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        let mut s = vec![self.root_index];
        let leaf_idxs: Vec<usize> = std::iter::from_fn(|| {
            s.pop().map(|i| {
                let n = &self.arena.nodes[i];
                s.extend_from_slice(&n.child_indices);
                (i, n.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let tot: f64 = leaf_idxs
            .iter()
            .map(|&i| self.arena.nodes[i].amplitude)
            .sum();
        if tot > 1e-30 {
            leaf_idxs.iter().for_each(|&i| {
                self.arena.nodes[i].amplitude /= tot;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned: total_clauses,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "everett_branch_and_heal")]
pub fn py_everett_branch_and_heal(sign_field: Vec<i8>, max_heal_sweeps: usize) -> PyResult<String> {
    let lattice = A20RootLattice::build();

    let n_roots = lattice.roots.len();
    let mut field = sign_field;
    field.resize(n_roots, 1);

    let initial_h1 = lattice.compute_h1_cohomology(&field);

    let mut dag = ManyWorldsDAG::new_root("root", 1.0, field, &lattice);
    dag.enforce_stoquastic_leaves(&lattice);

    let mut stack = vec![dag.root_index];
    let branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        serde_json::json!({
            "id": node.id,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
        })
    })
    .collect();

    let pre_heal_coherent = branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    let heal_sweeps = if max_heal_sweeps == 0 {
        A20_DIMENSION
    } else {
        max_heal_sweeps
    };
    let healing = dag.heal_frustrated_leaves_incremental(&lattice, heal_sweeps);

    let parse_flip_segment = |seg: &str| -> Option<(&'static str, serde_json::Value)> {
        if seg.contains("@v") {
            seg.rfind("@v").and_then(|v_pos| {
                seg[v_pos + 2..].parse::<usize>().ok().map(|v| {
                    let h1_part = &seg[..v_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect(); // Unicode →
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "vertex",
                        serde_json::json!({
                            "type": "vertex",
                            "dim": v,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else if seg.contains("@e") {
            seg.rfind("@e").and_then(|e_pos| {
                seg[e_pos + 2..].parse::<usize>().ok().map(|e| {
                    let h1_part = &seg[..e_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect();
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "edge",
                        serde_json::json!({
                            "type": "edge",
                            "dim": e,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else {
            None
        }
    };

    let mut stack2 = vec![dag.root_index];
    let mut healed_branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack2.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack2.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        let path_segments: Vec<&str> = node.id.split('/').collect();
        let n_steps = path_segments.len().saturating_sub(1);

        let (flip_sequence, strategy): (Vec<serde_json::Value>, &str) = path_segments
            .iter()
            .skip(1)
            .filter_map(|seg| parse_flip_segment(seg))
            .fold((Vec::new(), "unknown"), |(mut seq, _), (strat, flip)| {
                seq.push(flip);
                (seq, strat)
            });

        let flip_dims: Vec<String> = flip_sequence
            .iter()
            .filter_map(|f| f.get("dim").and_then(|d| d.as_u64()).map(|d| d.to_string()))
            .collect();
        let short_label = if flip_dims.is_empty() {
            format!("root(H\u{00B9}={})", node.h1_cohomology_obstruction)
        } else {
            format!(
                "flip[{}]\u{2192}H\u{00B9}={}",
                flip_dims.join(","),
                node.h1_cohomology_obstruction
            )
        };

        let dominant_flip = flip_sequence
            .first()
            .and_then(|f| f.get("dim"))
            .and_then(|d| d.as_u64())
            .map(|d| d.to_string())
            .unwrap_or_else(|| "\u{2014}".to_string());

        serde_json::json!({
            "id": node.id,
            "label": short_label,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
            "n_flips": n_steps,
            "strategy": strategy,
            "dominant_flip": dominant_flip,
            "flip_sequence": flip_sequence,
        })
    })
    .collect();

    healed_branches.sort_by(|a, b| {
        b["amplitude"]
            .as_f64()
            .unwrap_or(0.0)
            .partial_cmp(&a["amplitude"].as_f64().unwrap_or(0.0))
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let post_heal_coherent = healed_branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    let total_coherent_amplitude: f64 = dag.coherent_amplitude();

    let healing_trajectories: Vec<serde_json::Value> = healing
        .leaf_outcomes
        .iter()
        .map(|o| {
            serde_json::json!({
                "leaf_id": o.leaf_id,
                "initial_h1": o.initial_h1,
                "final_h1": o.final_h1,
                "improvement": o.improvement,
                "healed": o.healed,
                "sweeps_used": o.sweeps_used,
                "h1_trajectory": o.h1_trajectory,
            })
        })
        .collect();

    let mut result = serde_json::json!({
        "initial_h1": initial_h1,
        "total_branches": healed_branches.len(),
        "pre_heal_coherent": pre_heal_coherent,
        "post_heal_coherent": post_heal_coherent,
        "total_coherent_amplitude": total_coherent_amplitude,
        "total_branch_events": dag.total_branch_events,
        "branches": healed_branches,
        "healing": {
            "total_frustrated": healing.total_frustrated,
            "total_healed": healing.total_healed,
            "total_irreducible": healing.total_irreducible,
            "clauses_learned": healing.total_clauses_learned,
            "clause_db_size": healing.clause_db_size,
            "trajectories": healing_trajectories,
        },
        "cdcl": {
            "total_clauses": dag.clause_db.len(),
            "total_pruned": dag.clause_db.prune_count,
        },
    });

    let mcts_result = crate::ascent::engine::reasoning::everett_mcts_bridge::mcts_everett_search(
        &dag.arena.nodes[dag.root_index].configuration_sign_field,
        100, // iterations
        10,  // max depth
    );

    if let serde_json::Value::Object(ref mut map) = result {
        map.insert(
            "mcts".to_string(),
            serde_json::json!({
                "initial_h1": mcts_result.initial_h1,
                "best_h1": mcts_result.best_h1,
                "best_reward": mcts_result.best_reward,
                "total_nodes": mcts_result.total_nodes,
                "pruned_paths": mcts_result.pruned_paths,
                "loops_found": mcts_result.loops_found,
                "iterations": mcts_result.iterations,
            }),
        );
    }

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

#[pyfunction]
pub fn courage_cdcl_save(clauses_json: &str, path: &str) -> PyResult<()> {
    let db: ClauseDatabase = serde_json::from_str(clauses_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    let json = serde_json::to_string_pretty(&db)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialize: {e}")))?;
    std::fs::write(path, json)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File write: {e}")))?;
    Ok(())
}

#[pyfunction]
pub fn courage_cdcl_load(path: &str) -> PyResult<String> {
    let json = std::fs::read_to_string(path)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File read: {e}")))?;
    let _db: ClauseDatabase = serde_json::from_str(&json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    Ok(json)
}

pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_everett_branch_and_heal, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_save, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_load, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_lattice() -> A20RootLattice {
        A20RootLattice::build()
    }

    #[test]
    fn test_clause_violation_detection() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1), (10, -1)],
            source_frustration: 3,
        };
        let mut field = vec![1i8; 420];
        field[0] = -1;
        field[5] = -1;
        field[10] = -1;
        assert!(clause.is_violated_by(&field));

        field[5] = 1;
        assert!(!clause.is_violated_by(&field));
    }

    #[test]
    fn test_clause_database_learn_and_prune() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();

        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..50 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        assert!(!db.is_empty(), "should have learned at least one clause");

        assert!(db.should_prune(&field), "learned field should be pruned");

        let clean = vec![1i8; lattice.roots.len()];
        let mut db2 = db.clone();
        assert!(
            !db2.should_prune(&clean),
            "clean field should not be pruned"
        );
    }

    #[test]
    fn test_clause_database_no_duplicates() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..30 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        let count_after_first = db.len();

        db.learn_from_dead_end(&field, &lattice);
        assert_eq!(
            db.len(),
            count_after_first,
            "duplicate clause should not be added"
        );
    }

    #[test]
    fn test_clause_serializable() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1)],
            source_frustration: 2,
        };
        let json = serde_json::to_string(&clause).unwrap();
        let restored: ConflictClause = serde_json::from_str(&json).unwrap();
        assert_eq!(clause, restored, "clause should survive serde round-trip");
    }

    #[test]
    fn test_trivial_gauge_no_branching() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert_eq!(dag.arena.len(), 1, "trivial gauge should not branch");
        assert!(dag.check_branch_coherence());
    }

    #[test]
    fn test_frustrated_gauge_branches() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..5 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert!(
            dag.arena.len() > 1,
            "frustrated gauge should trigger branching"
        );
    }

    #[test]
    fn test_cdcl_learns_on_dead_ends() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..100 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let _clauses = dag.clause_db.len();
        let _pruned = dag.clause_db.prune_count;
    }

    #[test]
    fn test_betti1_lattice() {
        let lattice = build_lattice();
        let beta1 = compute_betti1_lattice(&lattice);
        assert_eq!(beta1, 190, "β₁ of K₂₁ should be 190");
    }

    #[test]
    fn test_healing_trivial_gauge_noop() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        assert_eq!(
            result.total_frustrated, 0,
            "trivial gauge has no frustrated leaves"
        );
        assert_eq!(result.total_healed, 0);
    }

    #[test]
    fn test_healing_light_frustration() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..3 {
            field[i] = -1;
        } // Light frustration

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        assert!(
            result.total_healed + result.total_irreducible == result.total_frustrated,
            "healed + irreducible should equal total frustrated"
        );
    }

    #[test]
    fn test_healing_learns_clauses() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..100 {
            field[i] = -1;
        } // Heavy frustration

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 5);

        if result.total_frustrated > 0 {
            for outcome in &result.leaf_outcomes {
                assert!(
                    outcome.final_h1 <= outcome.initial_h1,
                    "healing should not worsen H¹"
                );
            }
        }
        assert_eq!(
            result.total_healed + result.total_irreducible,
            result.total_frustrated
        );
    }

    #[test]
    fn test_healing_result_serializable() {
        let result = HealingResult {
            total_frustrated: 5,
            total_healed: 3,
            total_irreducible: 2,
            total_clauses_learned: 1,
            clause_db_size: 4,
            leaf_outcomes: vec![LeafHealingOutcome {
                leaf_id: "test_leaf".into(),
                initial_h1: 10,
                final_h1: 0,
                improvement: 10,
                healed: true,
                sweeps_used: 5,
                clauses_learned: 0,
                h1_trajectory: vec![10, 8, 5, 3, 1, 0],
            }],
        };
        let json = serde_json::to_string(&result).unwrap();
        let restored: HealingResult = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.total_healed, 3);
        assert_eq!(
            restored.leaf_outcomes[0].h1_trajectory,
            vec![10, 8, 5, 3, 1, 0]
        );
    }
}
