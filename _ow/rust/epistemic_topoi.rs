// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__epistemic_topoi.rs bytes=35276 sha256=5574f046f692e3ab500ea2e8a471c2c0eee29a2dbfcf5a2d28b9978c75dc40e9
//! --- yaml
//! title: epistemic_topoi
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Topos Theory / Intuitionistic Logic / Modal Logic
//! substrate: Rust
//! ---
//! # L035 — Epistemic Topoi
//!
//! Truth is spatial, not binary. A proposition is "true" only if it
//! corresponds to a valid open set in a topos.
//!   1. Heyting algebras for intuitionistic logic (no excluded middle)
//!   2. Kripke semantics: possible worlds as directed graph sheaves
//!   3. Epistemic horizon: Godelian incompleteness as logical Laplacian non-convergence
//!
//! Tower bridges:
//!   down -> l035::homolog (partial orders, lattice structure)
//!   across -> l033::propositional (classical propositional logic to compare)
//!   up -> l062 (model theory, first-order semantics)

use itertools::iproduct;

// =============================================================================
// HEYTING ALGEBRA
// =============================================================================

/// A finite Heyting algebra: a bounded distributive lattice with
/// relative pseudo-complement (implication).
///
/// Elements are indices 0..n. The lattice is defined by a partial order.
#[derive(Debug, Clone)]
pub struct HeytingAlgebra {
    /// Number of elements in the algebra.
    pub size: usize,
    /// Partial order: leq[i][j] = true iff i <= j in the lattice.
    pub leq: Vec<Vec<bool>>,
    /// Bottom element (0, falsum).
    pub bot: usize,
    /// Top element (n-1, verum).
    pub top: usize,
}

impl HeytingAlgebra {
    /// Construct a Heyting algebra from a partial order relation.
    ///
    /// Validates that the relation is reflexive, antisymmetric, and transitive.
    /// Finds the unique bottom (less than or equal to all) and top (greater than
    /// or equal to all) elements.
    pub fn new(leq: Vec<Vec<bool>>) -> Result<Self, &'static str> {
        let size = leq.len();
        if size == 0 {
            return Err("Heyting algebra must have at least one element");
        }

        // Check square matrix
        if !leq.iter().all(|row| row.len() == size) {
            return Err("Partial order matrix must be square");
        }

        // Check reflexivity: i <= i for all i
        if !(0..size).all(|i| leq[i][i]) {
            return Err("Partial order must be reflexive");
        }

        // Check antisymmetry: i <= j and j <= i implies i == j
        let antisymmetric =
            iproduct!(0..size, 0..size).all(|(i, j)| i == j || !leq[i][j] || !leq[j][i]);
        if !antisymmetric {
            return Err("Partial order must be antisymmetric");
        }

        // Check transitivity: i <= j and j <= k implies i <= k
        let transitive = iproduct!(0..size, 0..size, 0..size)
            .all(|(i, j, k)| !leq[i][j] || !leq[j][k] || leq[i][k]);
        if !transitive {
            return Err("Partial order must be transitive");
        }

        // Find bottom: element <= all others
        let bot = (0..size)
            .find(|&i| (0..size).all(|j| leq[i][j]))
            .ok_or("No bottom element found")?;

        // Find top: element >= all others
        let top = (0..size)
            .find(|&i| (0..size).all(|j| leq[j][i]))
            .ok_or("No top element found")?;

        Ok(Self {
            size,
            leq,
            bot,
            top,
        })
    }

    /// Greatest lower bound (meet, conjunction).
    ///
    /// Returns the largest element c such that c <= a and c <= b.
    pub fn meet(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| self.leq[c][a] && self.leq[c][b])
            .fold(self.bot, |best, c| if self.leq[best][c] { c } else { best })
    }

    /// Least upper bound (join, disjunction).
    ///
    /// Returns the smallest element c such that a <= c and b <= c.
    pub fn join(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| self.leq[a][c] && self.leq[b][c])
            .fold(self.top, |best, c| if self.leq[c][best] { c } else { best })
    }

    /// Heyting implication: a -> b = max{c : a ^ c <= b}.
    ///
    /// The relative pseudo-complement. This is the largest element c
    /// such that meet(a, c) <= b.
    pub fn implies(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| {
                let ac = self.meet(a, c);
                self.leq[ac][b]
            })
            .fold(self.bot, |best, c| if self.leq[best][c] { c } else { best })
    }

    /// Heyting negation: not(a) = a -> bot.
    ///
    /// The pseudo-complement: the largest element disjoint from a.
    pub fn negate(&self, a: usize) -> usize {
        self.implies(a, self.bot)
    }

    /// Check if the algebra is Boolean (law of excluded middle holds).
    ///
    /// A Heyting algebra is Boolean iff a v ~a = top for all a.
    pub fn is_boolean(&self) -> bool {
        (0..self.size).all(|a| {
            let neg_a = self.negate(a);
            self.join(a, neg_a) == self.top
        })
    }

    /// Check if the algebra is distributive.
    ///
    /// Verifies a ^ (b v c) = (a ^ b) v (a ^ c) for all a, b, c.
    /// (Heyting algebras are always distributive, but this can verify.)
    pub fn is_distributive(&self) -> bool {
        iproduct!(0..self.size, 0..self.size, 0..self.size).all(|(a, b, c)| {
            let lhs = self.meet(a, self.join(b, c));
            let rhs = self.join(self.meet(a, b), self.meet(a, c));
            lhs == rhs
        })
    }

    /// Return atoms: elements that cover bot (minimal non-bot elements).
    ///
    /// An atom a is an element such that bot < a and there is no x with bot < x < a.
    pub fn atoms(&self) -> Vec<usize> {
        (0..self.size)
            .filter(|&a| {
                a != self.bot
                    && self.leq[self.bot][a]
                    && (0..self.size).all(|x| {
                        x == self.bot
                            || x == a
                            || !self.leq[self.bot][x]
                            || !self.leq[x][a]
                            || self.leq[a][x]
                    })
            })
            .collect()
    }
}

// =============================================================================
// INTUITIONISTIC PROPOSITION
// =============================================================================

/// An intuitionistic proposition: evaluated over a Heyting algebra
/// instead of {true, false}.
#[derive(Debug, Clone)]
pub enum IntuitionisticProp {
    /// Atomic proposition mapping to a lattice element index.
    Atom(usize),
    /// Bottom (falsum).
    Bottom,
    /// Top (verum).
    Top,
    /// Meet (conjunction).
    Meet(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    /// Join (disjunction).
    Join(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    /// Implication.
    Implies(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    /// Negation (sugar for Implies(_, Bottom)).
    Not(Box<IntuitionisticProp>),
}

/// Evaluate an intuitionistic proposition in a Heyting algebra.
///
/// `assignment[i]` gives the lattice element assigned to Atom(i).
pub fn eval_intuitionistic(
    prop: &IntuitionisticProp,
    algebra: &HeytingAlgebra,
    assignment: &[usize],
) -> usize {
    match prop {
        IntuitionisticProp::Atom(i) => {
            if *i < assignment.len() {
                assignment[*i]
            } else {
                algebra.bot
            }
        }
        IntuitionisticProp::Bottom => algebra.bot,
        IntuitionisticProp::Top => algebra.top,
        IntuitionisticProp::Meet(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.meet(vp, vq)
        }
        IntuitionisticProp::Join(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.join(vp, vq)
        }
        IntuitionisticProp::Implies(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.implies(vp, vq)
        }
        IntuitionisticProp::Not(p) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            algebra.negate(vp)
        }
    }
}

/// Check if a proposition is an intuitionistic tautology.
///
/// True iff the proposition evaluates to top for ALL possible assignments
/// of atoms to lattice elements.
pub fn is_intuitionistic_tautology(prop: &IntuitionisticProp, algebra: &HeytingAlgebra) -> bool {
    // Count the number of atoms in the proposition
    fn count_atoms(p: &IntuitionisticProp) -> usize {
        match p {
            IntuitionisticProp::Atom(i) => *i + 1,
            IntuitionisticProp::Bottom | IntuitionisticProp::Top => 0,
            IntuitionisticProp::Meet(a, b)
            | IntuitionisticProp::Join(a, b)
            | IntuitionisticProp::Implies(a, b) => count_atoms(a).max(count_atoms(b)),
            IntuitionisticProp::Not(a) => count_atoms(a),
        }
    }

    let num_atoms = count_atoms(prop);
    if num_atoms == 0 {
        // No atoms: just evaluate once
        return eval_intuitionistic(prop, algebra, &[]) == algebra.top;
    }

    // Generate all possible assignments and check all evaluate to top
    let n = algebra.size;
    let total_assignments = n.pow(num_atoms as u32);

    (0..total_assignments).all(|i| {
        // Convert index i to base-n assignment via fold
        let assignment: Vec<usize> = (0..num_atoms)
            .scan(i, |idx, _| {
                let val = *idx % n;
                *idx /= n;
                Some(val)
            })
            .collect();

        eval_intuitionistic(prop, algebra, &assignment) == algebra.top
    })
}

// =============================================================================
// KRIPKE FRAME AND MODEL
// =============================================================================

/// A Kripke frame: a directed graph of possible worlds with
/// an accessibility relation.
#[derive(Debug, Clone)]
pub struct KripkeFrame {
    /// Number of worlds.
    pub num_worlds: usize,
    /// Accessibility relation: accessible[w1][w2] = true iff w2 is
    /// accessible from w1.
    pub accessible: Vec<Vec<bool>>,
}

impl KripkeFrame {
    /// Construct a Kripke frame from an accessibility relation.
    pub fn new(accessible: Vec<Vec<bool>>) -> Self {
        let num_worlds = accessible.len();
        Self {
            num_worlds,
            accessible,
        }
    }

    /// Check if the accessibility relation is reflexive.
    ///
    /// True iff every world can access itself.
    pub fn is_reflexive(&self) -> bool {
        (0..self.num_worlds).all(|w| self.accessible[w][w])
    }

    /// Check if the accessibility relation is transitive.
    ///
    /// True iff w1 -> w2 and w2 -> w3 implies w1 -> w3.
    pub fn is_transitive(&self) -> bool {
        iproduct!(0..self.num_worlds, 0..self.num_worlds, 0..self.num_worlds).all(|(w1, w2, w3)| {
            !self.accessible[w1][w2] || !self.accessible[w2][w3] || self.accessible[w1][w3]
        })
    }

    /// Check if the accessibility relation is symmetric.
    ///
    /// True iff w1 -> w2 implies w2 -> w1.
    pub fn is_symmetric(&self) -> bool {
        iproduct!(0..self.num_worlds, 0..self.num_worlds)
            .all(|(w1, w2)| !self.accessible[w1][w2] || self.accessible[w2][w1])
    }

    /// Check if the accessibility relation is serial.
    ///
    /// True iff every world has at least one accessible world.
    pub fn is_serial(&self) -> bool {
        (0..self.num_worlds).all(|w| (0..self.num_worlds).any(|v| self.accessible[w][v]))
    }
}

/// A Kripke model: a frame plus a valuation function.
#[derive(Debug, Clone)]
pub struct KripkeModel {
    /// The underlying Kripke frame.
    pub frame: KripkeFrame,
    /// Valuation: valuation[prop_index][world] = true iff proposition
    /// prop_index is true at world.
    pub valuation: Vec<Vec<bool>>,
    /// Number of propositions.
    pub num_propositions: usize,
}

impl KripkeModel {
    /// Construct a Kripke model from a frame and valuation.
    pub fn new(frame: KripkeFrame, valuation: Vec<Vec<bool>>) -> Self {
        let num_propositions = valuation.len();
        Self {
            frame,
            valuation,
            num_propositions,
        }
    }
}

// =============================================================================
// MODAL LOGIC
// =============================================================================

/// Modal logic formula.
#[derive(Debug, Clone)]
pub enum ModalFormula {
    /// Propositional atom (index into valuation).
    Atom(usize),
    /// Negation.
    Not(Box<ModalFormula>),
    /// Conjunction.
    And(Box<ModalFormula>, Box<ModalFormula>),
    /// Disjunction.
    Or(Box<ModalFormula>, Box<ModalFormula>),
    /// Implication.
    Implies(Box<ModalFormula>, Box<ModalFormula>),
    /// Necessity: box(phi) is true at w iff phi is true at all accessible worlds.
    Necessarily(Box<ModalFormula>),
    /// Possibility: diamond(phi) is true at w iff phi is true at some accessible world.
    Possibly(Box<ModalFormula>),
    /// Epistemic knowledge: K_i(phi) means agent i knows phi.
    /// (For multi-agent epistemic logic, the usize indexes the agent.)
    Knows(usize, Box<ModalFormula>),
}

/// Evaluate a modal formula at a specific world in a Kripke model.
pub fn eval_modal(formula: &ModalFormula, model: &KripkeModel, world: usize) -> bool {
    match formula {
        ModalFormula::Atom(p) => {
            if *p < model.valuation.len() && world < model.valuation[*p].len() {
                model.valuation[*p][world]
            } else {
                false
            }
        }
        ModalFormula::Not(phi) => !eval_modal(phi, model, world),
        ModalFormula::And(phi, psi) => {
            eval_modal(phi, model, world) && eval_modal(psi, model, world)
        }
        ModalFormula::Or(phi, psi) => {
            eval_modal(phi, model, world) || eval_modal(psi, model, world)
        }
        ModalFormula::Implies(phi, psi) => {
            !eval_modal(phi, model, world) || eval_modal(psi, model, world)
        }
        ModalFormula::Necessarily(phi) => {
            // True at w iff phi is true at ALL accessible worlds
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .all(|v| eval_modal(phi, model, v))
        }
        ModalFormula::Possibly(phi) => {
            // True at w iff phi is true at SOME accessible world
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .any(|v| eval_modal(phi, model, v))
        }
        ModalFormula::Knows(_, phi) => {
            // For simplicity, epistemic knowledge uses the same accessibility relation
            // (In full epistemic logic, each agent would have its own relation)
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .all(|v| eval_modal(phi, model, v))
        }
    }
}

/// Check if a formula is valid in a model (true at ALL worlds).
pub fn valid_in_model(formula: &ModalFormula, model: &KripkeModel) -> bool {
    (0..model.frame.num_worlds).all(|w| eval_modal(formula, model, w))
}

/// Check if a formula is satisfiable in a model (true at SOME world).
pub fn satisfiable_in_model(formula: &ModalFormula, model: &KripkeModel) -> bool {
    (0..model.frame.num_worlds).any(|w| eval_modal(formula, model, w))
}

// =============================================================================
// EPISTEMIC HORIZON
// =============================================================================

/// The epistemic horizon: regions of a logical space where the
/// logical Laplacian cannot converge — truth is undecidable.
#[derive(Debug, Clone)]
pub struct EpistemicHorizon {
    /// Total number of propositions analyzed.
    pub total_propositions: usize,
    /// Proposition indices that are decidable (valid or unsatisfiable).
    pub decidable: Vec<usize>,
    /// Proposition indices where truth is inaccessible (satisfiable but not valid).
    pub undecidable: Vec<usize>,
    /// Ratio of undecidable to total propositions.
    pub horizon_ratio: f64,
    /// Eigenvalues of the logical Laplacian.
    pub laplacian_eigenvalues: Vec<f64>,
    /// Smallest nonzero eigenvalue (spectral gap, convergence rate).
    pub spectral_gap: f64,
}

/// Compute the graph Laplacian L = D - A of the accessibility graph.
///
/// D is the degree matrix (diagonal), A is the adjacency matrix.
pub fn logical_laplacian(frame: &KripkeFrame) -> Vec<Vec<f64>> {
    let n = frame.num_worlds;

    (0..n)
        .map(|i| {
            let degree: f64 = (0..n).filter(|&j| frame.accessible[i][j]).count() as f64;
            (0..n)
                .map(|j| {
                    if i == j {
                        degree
                    } else if frame.accessible[i][j] {
                        -1.0
                    } else {
                        0.0
                    }
                })
                .collect()
        })
        .collect()
}

/// Compute eigenvalues of a symmetric matrix via Jacobi rotation method.
///
/// Returns eigenvalues sorted in ascending order.
pub fn jacobi_eigenvalues_symmetric(matrix: &[Vec<f64>], max_iter: usize, tol: f64) -> Vec<f64> {
    let n = matrix.len();
    if n == 0 {
        return vec![];
    }

    // Copy matrix (we'll modify it)
    let mut a: Vec<Vec<f64>> = matrix.to_vec();

    // IRREDUCIBLE: Jacobi iteration is a fixpoint algorithm that must run until convergence
    for _ in 0..max_iter {
        // Find largest off-diagonal element via iproduct + fold
        let (max_val, p, q) = iproduct!(0..n, 0..n).filter(|&(i, j)| i < j).fold(
            (0.0f64, 0, 1),
            |(max_val, p, q), (i, j)| {
                let val = a[i][j].abs();
                if val > max_val {
                    (val, i, j)
                } else {
                    (max_val, p, q)
                }
            },
        );

        // Convergence check
        if max_val < tol {
            break;
        }

        // Compute rotation angle
        let diff = a[q][q] - a[p][p];
        let theta = if diff.abs() < 1e-15 {
            core::f64::consts::FRAC_PI_4
        } else {
            0.5 * (2.0 * a[p][q] / diff).atan()
        };

        let cos_t = theta.cos();
        let sin_t = theta.sin();

        // Apply Jacobi rotation
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];

        a[p][p] = cos_t * cos_t * app - 2.0 * cos_t * sin_t * apq + sin_t * sin_t * aqq;
        a[q][q] = sin_t * sin_t * app + 2.0 * cos_t * sin_t * apq + cos_t * cos_t * aqq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        // Apply rotation to off-diagonal elements via for_each
        (0..n).filter(|&k| k != p && k != q).for_each(|k| {
            let akp = a[k][p];
            let akq = a[k][q];
            a[k][p] = cos_t * akp - sin_t * akq;
            a[p][k] = a[k][p];
            a[k][q] = sin_t * akp + cos_t * akq;
            a[q][k] = a[k][q];
        });
    }

    // Extract diagonal (eigenvalues)
    let mut eigenvalues: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(core::cmp::Ordering::Equal));
    eigenvalues
}

/// Compute the epistemic horizon for a Kripke model.
///
/// A proposition is "decidable" if it's either valid (true in all worlds)
/// or unsatisfiable (false in all worlds). Otherwise it's "undecidable"
/// (true in some worlds, false in others).
pub fn compute_epistemic_horizon(model: &KripkeModel) -> EpistemicHorizon {
    // Partition propositions into decidable/undecidable via fold
    let (decidable_pairs, undecidable_pairs): (Vec<(usize, bool)>, Vec<(usize, bool)>) = (0..model
        .num_propositions)
        .map(|p| {
            let formula = ModalFormula::Atom(p);
            let is_valid = valid_in_model(&formula, model);
            let is_satisfiable = satisfiable_in_model(&formula, model);
            // decidable = valid OR unsatisfiable
            (p, is_valid || !is_satisfiable)
        })
        .partition(|(_, is_decidable)| *is_decidable);

    let decidable: Vec<usize> = decidable_pairs.into_iter().map(|(p, _)| p).collect();
    let undecidable: Vec<usize> = undecidable_pairs.into_iter().map(|(p, _)| p).collect();

    let total = model.num_propositions;
    let horizon_ratio = if total > 0 {
        undecidable.len() as f64 / total as f64
    } else {
        0.0
    };

    // Compute Laplacian eigenvalues
    let laplacian = logical_laplacian(&model.frame);
    let eigenvalues = jacobi_eigenvalues_symmetric(&laplacian, 1000, 1e-10);

    // Spectral gap: smallest nonzero eigenvalue
    let spectral_gap = eigenvalues
        .iter()
        .filter(|&&e| e > 1e-9)
        .copied()
        .next()
        .unwrap_or(0.0);

    EpistemicHorizon {
        total_propositions: total,
        decidable,
        undecidable,
        horizon_ratio,
        laplacian_eigenvalues: eigenvalues,
        spectral_gap,
    }
}

/// Check if the epistemic horizon indicates a complete theory.
///
/// A complete theory has no undecidable propositions.
pub fn is_complete(horizon: &EpistemicHorizon) -> bool {
    horizon.undecidable.is_empty()
}

/// Godelian ratio: fraction of undecidable propositions.
///
/// Higher values indicate more Godelian incompleteness in the logical space.
pub fn goedel_ratio(horizon: &EpistemicHorizon) -> f64 {
    horizon.horizon_ratio
}

// =============================================================================
// KRIPKE SHEAF
// =============================================================================

/// A presheaf over a Kripke frame: assigns data to each world
/// with restriction maps along accessibility arrows.
#[derive(Debug, Clone)]
pub struct KripkeSheaf {
    /// The underlying Kripke frame.
    pub frame: KripkeFrame,
    /// Sections: data assigned to each world (as f64 vectors).
    pub sections: Vec<Vec<f64>>,
}

impl KripkeSheaf {
    /// Construct a Kripke sheaf from a frame and sections.
    pub fn new(frame: KripkeFrame, sections: Vec<Vec<f64>>) -> Self {
        Self { frame, sections }
    }

    /// Compute the L1 distance (section mismatch) between sections at two worlds.
    ///
    /// Only meaningful if w1 can access w2.
    pub fn section_mismatch(&self, w1: usize, w2: usize) -> f64 {
        if w1 >= self.sections.len() || w2 >= self.sections.len() {
            return 0.0;
        }

        let s1 = &self.sections[w1];
        let s2 = &self.sections[w2];
        let len = s1.len().min(s2.len());

        // Common elements: sum |s1[i] - s2[i]|
        let common_dist: f64 = (0..len).map(|i| (s1[i] - s2[i]).abs()).sum();

        // Excess elements in s1
        let s1_excess: f64 = (len..s1.len()).map(|i| s1[i].abs()).sum();

        // Excess elements in s2
        let s2_excess: f64 = (len..s2.len()).map(|i| s2[i].abs()).sum();

        common_dist + s1_excess + s2_excess
    }

    /// Compute total L1 tension across all accessible pairs.
    ///
    /// Sum of |section[w1] - section[w2]|_1 over all (w1, w2) with w1 -> w2.
    pub fn total_l1_tension(&self) -> f64 {
        iproduct!(0..self.frame.num_worlds, 0..self.frame.num_worlds)
            .filter(|&(w1, w2)| self.frame.accessible[w1][w2])
            .map(|(w1, w2)| self.section_mismatch(w1, w2))
            .sum()
    }

    /// Check if the sheaf is consistent (all accessible pairs agree within tolerance).
    pub fn is_consistent(&self, tol: f64) -> bool {
        iproduct!(0..self.frame.num_worlds, 0..self.frame.num_worlds)
            .filter(|&(w1, w2)| self.frame.accessible[w1][w2])
            .all(|(w1, w2)| self.section_mismatch(w1, w2) <= tol)
    }
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // Helper: create a 4-element diamond lattice
    //       3 (top)
    //      / \
    //     1   2
    //      \ /
    //       0 (bot)
    fn diamond_lattice() -> HeytingAlgebra {
        // leq[i][j] = true iff i <= j
        let leq = vec![
            vec![true, true, true, true],    // 0 <= all
            vec![false, true, false, true],  // 1 <= 1, 3
            vec![false, false, true, true],  // 2 <= 2, 3
            vec![false, false, false, true], // 3 <= 3
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    // Helper: create a 3-element chain (total order)
    // 0 < 1 < 2
    fn chain_3() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true, true],   // 0 <= all
            vec![false, true, true],  // 1 <= 1, 2
            vec![false, false, true], // 2 <= 2
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    // Helper: create power set lattice P({a}) = {empty, {a}}
    // This is Boolean (2 elements)
    fn powerset_1() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true],  // 0 <= all
            vec![false, true], // 1 <= 1
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    // Helper: create power set lattice P({a,b})
    //        {a,b} = 3
    //        /    \
    //     {a}=1  {b}=2
    //        \    /
    //        {} = 0
    fn powerset_2() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true, true, true],    // empty <= all
            vec![false, true, false, true],  // {a} <= {a}, {a,b}
            vec![false, false, true, true],  // {b} <= {b}, {a,b}
            vec![false, false, false, true], // {a,b} <= {a,b}
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    #[test]
    fn test_heyting_meet_join_diamond() {
        let h = diamond_lattice();

        // meet(1, 2) = 0 (greatest lower bound of incomparable elements)
        assert_eq!(h.meet(1, 2), 0);

        // join(1, 2) = 3 (least upper bound of incomparable elements)
        assert_eq!(h.join(1, 2), 3);

        // meet(1, 3) = 1 (meet with top)
        assert_eq!(h.meet(1, 3), 1);

        // join(0, 1) = 1 (join with bot)
        assert_eq!(h.join(0, 1), 1);
    }

    #[test]
    fn test_heyting_implies_reflexive() {
        // a -> a = top in any Heyting algebra
        let h = diamond_lattice();
        (0..h.size).for_each(|a| {
            assert_eq!(
                h.implies(a, a),
                h.top,
                "a -> a should equal top for a={}",
                a
            );
        });
    }

    #[test]
    fn test_heyting_double_negation_failure() {
        // In non-Boolean Heyting algebra, ~~a != a for some a
        let h = chain_3();

        // In the 3-chain: 0 < 1 < 2
        // ~0 = 0 -> 0 = max{c : 0 ^ c <= 0} = 2 (everything)
        // ~1 = 1 -> 0 = max{c : 1 ^ c <= 0} = 0
        // ~~1 = ~0 = 2
        // So ~~1 = 2 != 1

        let neg_1 = h.negate(1);
        let double_neg_1 = h.negate(neg_1);

        // Double negation should NOT return 1 in a non-Boolean algebra
        assert_ne!(
            double_neg_1, 1,
            "Double negation should fail in non-Boolean algebra"
        );
    }

    #[test]
    fn test_boolean_algebra_detection() {
        // Power set lattice is Boolean
        let ps = powerset_2();
        assert!(ps.is_boolean(), "Power set lattice should be Boolean");

        // 3-chain is NOT Boolean
        let ch = chain_3();
        assert!(!ch.is_boolean(), "3-chain should not be Boolean");
    }

    #[test]
    fn test_non_boolean_chain() {
        let h = chain_3();
        // In 3-chain: 1 v ~1 should not equal top
        let neg_1 = h.negate(1);
        let disj = h.join(1, neg_1);
        assert_ne!(disj, h.top, "Excluded middle should fail in 3-chain");
    }

    #[test]
    fn test_intuitionistic_tautology_implies_self() {
        // a -> a is a tautology in any Heyting algebra
        let h = diamond_lattice();
        let prop = IntuitionisticProp::Implies(
            Box::new(IntuitionisticProp::Atom(0)),
            Box::new(IntuitionisticProp::Atom(0)),
        );
        assert!(is_intuitionistic_tautology(&prop, &h));
    }

    #[test]
    fn test_excluded_middle_not_tautology() {
        // a v ~a is NOT a tautology in non-Boolean Heyting algebra
        let h = chain_3();
        let prop = IntuitionisticProp::Join(
            Box::new(IntuitionisticProp::Atom(0)),
            Box::new(IntuitionisticProp::Not(Box::new(IntuitionisticProp::Atom(
                0,
            )))),
        );
        assert!(
            !is_intuitionistic_tautology(&prop, &h),
            "Excluded middle should not be a tautology in non-Boolean algebra"
        );
    }

    #[test]
    fn test_kripke_frame_reflexivity() {
        // Reflexive frame
        let accessible = vec![vec![true, true], vec![false, true]];
        let frame = KripkeFrame::new(accessible);
        assert!(frame.is_reflexive());

        // Non-reflexive frame
        let accessible2 = vec![vec![false, true], vec![false, true]];
        let frame2 = KripkeFrame::new(accessible2);
        assert!(!frame2.is_reflexive());
    }

    #[test]
    fn test_modal_necessarily() {
        // Two worlds: 0 -> 1, 0 -> 0, 1 -> 1
        // p is true at both worlds
        let accessible = vec![vec![true, true], vec![false, true]];
        let frame = KripkeFrame::new(accessible);

        // p is true at world 0 and world 1
        let valuation = vec![vec![true, true]];
        let model = KripkeModel::new(frame, valuation);

        // box(p) at world 0: p must be true at all accessible worlds (0 and 1)
        let formula = ModalFormula::Necessarily(Box::new(ModalFormula::Atom(0)));
        assert!(eval_modal(&formula, &model, 0));
    }

    #[test]
    fn test_modal_possibly() {
        // Two worlds: 0 -> 1
        // p is false at 0, true at 1
        let accessible = vec![vec![false, true], vec![false, false]];
        let frame = KripkeFrame::new(accessible);

        let valuation = vec![vec![false, true]];
        let model = KripkeModel::new(frame, valuation);

        // diamond(p) at world 0: p must be true at SOME accessible world
        let formula = ModalFormula::Possibly(Box::new(ModalFormula::Atom(0)));
        assert!(eval_modal(&formula, &model, 0));
    }

    #[test]
    fn test_epistemic_horizon_fully_decidable() {
        // Single world, proposition true everywhere
        let accessible = vec![vec![true]];
        let frame = KripkeFrame::new(accessible);
        let valuation = vec![vec![true]]; // p0 is true at world 0
        let model = KripkeModel::new(frame, valuation);

        let horizon = compute_epistemic_horizon(&model);
        assert_eq!(
            goedel_ratio(&horizon),
            0.0,
            "Fully decidable model should have Goedel ratio 0"
        );
        assert!(is_complete(&horizon));
    }

    #[test]
    fn test_epistemic_horizon_undecidable() {
        // Two worlds, p is true at 0, false at 1
        let accessible = vec![vec![true, false], vec![false, true]];
        let frame = KripkeFrame::new(accessible);
        let valuation = vec![vec![true, false]]; // p0: true at 0, false at 1
        let model = KripkeModel::new(frame, valuation);

        let horizon = compute_epistemic_horizon(&model);
        assert!(
            goedel_ratio(&horizon) > 0.0,
            "Model with undecidable prop should have Goedel ratio > 0"
        );
        assert!(!is_complete(&horizon));
    }

    #[test]
    fn test_kripke_sheaf_consistent() {
        // Two worlds with identical sections
        let accessible = vec![vec![true, true], vec![true, true]];
        let frame = KripkeFrame::new(accessible);
        let sections = vec![vec![1.0, 2.0, 3.0], vec![1.0, 2.0, 3.0]];
        let sheaf = KripkeSheaf::new(frame, sections);

        let tension = sheaf.total_l1_tension();
        assert!(
            tension.abs() < 1e-10,
            "Consistent sheaf should have near-zero tension"
        );
        assert!(sheaf.is_consistent(1e-10));
    }

    #[test]
    fn test_kripke_sheaf_inconsistent() {
        // Two worlds with different sections
        let accessible = vec![vec![true, true], vec![true, true]];
        let frame = KripkeFrame::new(accessible);
        let sections = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0], // Different
        ];
        let sheaf = KripkeSheaf::new(frame, sections);

        let tension = sheaf.total_l1_tension();
        assert!(
            tension > 0.0,
            "Inconsistent sheaf should have positive tension"
        );
        assert!(!sheaf.is_consistent(1e-10));
    }

    #[test]
    fn test_laplacian_eigenvalues_connected() {
        // A connected graph with 3 nodes in a line: 0 - 1 - 2
        // (bidirectional, so symmetric)
        let accessible = vec![
            vec![false, true, false],
            vec![true, false, true],
            vec![false, true, false],
        ];
        let frame = KripkeFrame::new(accessible);
        let laplacian = logical_laplacian(&frame);
        let eigenvalues = jacobi_eigenvalues_symmetric(&laplacian, 1000, 1e-10);

        // A connected graph should have exactly one zero eigenvalue
        let num_zeros = eigenvalues.iter().filter(|&&e| e.abs() < 1e-8).count();
        assert_eq!(
            num_zeros, 1,
            "Connected graph should have exactly one zero eigenvalue"
        );
    }

    #[test]
    fn test_distributive_law() {
        let h = diamond_lattice();
        assert!(
            h.is_distributive(),
            "Diamond lattice should be distributive"
        );
    }

    #[test]
    fn test_atoms() {
        let h = diamond_lattice();
        let atoms = h.atoms();
        // In diamond: atoms are 1 and 2 (elements covering bot=0)
        assert_eq!(atoms.len(), 2);
        assert!(atoms.contains(&1));
        assert!(atoms.contains(&2));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__epistemic_topoi.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__epistemic_topoi.rs bytes=23246 sha256=354b25f8f7f1bbe97768927241598002242a39e7767e909c74104bd40b52199c

use itertools::iproduct;

#[derive(Debug, Clone)]
pub struct HeytingAlgebra {
    pub size: usize,
    pub leq: Vec<Vec<bool>>,
    pub bot: usize,
    pub top: usize,
}

impl HeytingAlgebra {
    pub fn new(leq: Vec<Vec<bool>>) -> Result<Self, &'static str> {
        let size = leq.len();
        if size == 0 {
            return Err("Heyting algebra must have at least one element");
        }

        if !leq.iter().all(|row| row.len() == size) {
            return Err("Partial order matrix must be square");
        }

        if !(0..size).all(|i| leq[i][i]) {
            return Err("Partial order must be reflexive");
        }

        let antisymmetric =
            iproduct!(0..size, 0..size).all(|(i, j)| i == j || !leq[i][j] || !leq[j][i]);
        if !antisymmetric {
            return Err("Partial order must be antisymmetric");
        }

        let transitive = iproduct!(0..size, 0..size, 0..size)
            .all(|(i, j, k)| !leq[i][j] || !leq[j][k] || leq[i][k]);
        if !transitive {
            return Err("Partial order must be transitive");
        }

        let bot = (0..size)
            .find(|&i| (0..size).all(|j| leq[i][j]))
            .ok_or("No bottom element found")?;

        let top = (0..size)
            .find(|&i| (0..size).all(|j| leq[j][i]))
            .ok_or("No top element found")?;

        Ok(Self {
            size,
            leq,
            bot,
            top,
        })
    }

    pub fn meet(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| self.leq[c][a] && self.leq[c][b])
            .fold(self.bot, |best, c| if self.leq[best][c] { c } else { best })
    }

    pub fn join(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| self.leq[a][c] && self.leq[b][c])
            .fold(self.top, |best, c| if self.leq[c][best] { c } else { best })
    }

    pub fn implies(&self, a: usize, b: usize) -> usize {
        (0..self.size)
            .filter(|&c| {
                let ac = self.meet(a, c);
                self.leq[ac][b]
            })
            .fold(self.bot, |best, c| if self.leq[best][c] { c } else { best })
    }

    pub fn negate(&self, a: usize) -> usize {
        self.implies(a, self.bot)
    }

    pub fn is_boolean(&self) -> bool {
        (0..self.size).all(|a| {
            let neg_a = self.negate(a);
            self.join(a, neg_a) == self.top
        })
    }

    pub fn is_distributive(&self) -> bool {
        iproduct!(0..self.size, 0..self.size, 0..self.size).all(|(a, b, c)| {
            let lhs = self.meet(a, self.join(b, c));
            let rhs = self.join(self.meet(a, b), self.meet(a, c));
            lhs == rhs
        })
    }

    pub fn atoms(&self) -> Vec<usize> {
        (0..self.size)
            .filter(|&a| {
                a != self.bot
                    && self.leq[self.bot][a]
                    && (0..self.size).all(|x| {
                        x == self.bot
                            || x == a
                            || !self.leq[self.bot][x]
                            || !self.leq[x][a]
                            || self.leq[a][x]
                    })
            })
            .collect()
    }
}

#[derive(Debug, Clone)]
pub enum IntuitionisticProp {
    Atom(usize),
    Bottom,
    Top,
    Meet(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    Join(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    Implies(Box<IntuitionisticProp>, Box<IntuitionisticProp>),
    Not(Box<IntuitionisticProp>),
}

pub fn eval_intuitionistic(
    prop: &IntuitionisticProp,
    algebra: &HeytingAlgebra,
    assignment: &[usize],
) -> usize {
    match prop {
        IntuitionisticProp::Atom(i) => {
            if *i < assignment.len() {
                assignment[*i]
            } else {
                algebra.bot
            }
        }
        IntuitionisticProp::Bottom => algebra.bot,
        IntuitionisticProp::Top => algebra.top,
        IntuitionisticProp::Meet(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.meet(vp, vq)
        }
        IntuitionisticProp::Join(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.join(vp, vq)
        }
        IntuitionisticProp::Implies(p, q) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            let vq = eval_intuitionistic(q, algebra, assignment);
            algebra.implies(vp, vq)
        }
        IntuitionisticProp::Not(p) => {
            let vp = eval_intuitionistic(p, algebra, assignment);
            algebra.negate(vp)
        }
    }
}

pub fn is_intuitionistic_tautology(prop: &IntuitionisticProp, algebra: &HeytingAlgebra) -> bool {
    fn count_atoms(p: &IntuitionisticProp) -> usize {
        match p {
            IntuitionisticProp::Atom(i) => *i + 1,
            IntuitionisticProp::Bottom | IntuitionisticProp::Top => 0,
            IntuitionisticProp::Meet(a, b)
            | IntuitionisticProp::Join(a, b)
            | IntuitionisticProp::Implies(a, b) => count_atoms(a).max(count_atoms(b)),
            IntuitionisticProp::Not(a) => count_atoms(a),
        }
    }

    let num_atoms = count_atoms(prop);
    if num_atoms == 0 {
        return eval_intuitionistic(prop, algebra, &[]) == algebra.top;
    }

    let n = algebra.size;
    let total_assignments = n.pow(num_atoms as u32);

    (0..total_assignments).all(|i| {
        let assignment: Vec<usize> = (0..num_atoms)
            .scan(i, |idx, _| {
                let val = *idx % n;
                *idx /= n;
                Some(val)
            })
            .collect();

        eval_intuitionistic(prop, algebra, &assignment) == algebra.top
    })
}

#[derive(Debug, Clone)]
pub struct KripkeFrame {
    pub num_worlds: usize,
    pub accessible: Vec<Vec<bool>>,
}

impl KripkeFrame {
    pub fn new(accessible: Vec<Vec<bool>>) -> Self {
        let num_worlds = accessible.len();
        Self {
            num_worlds,
            accessible,
        }
    }

    pub fn is_reflexive(&self) -> bool {
        (0..self.num_worlds).all(|w| self.accessible[w][w])
    }

    pub fn is_transitive(&self) -> bool {
        iproduct!(0..self.num_worlds, 0..self.num_worlds, 0..self.num_worlds).all(|(w1, w2, w3)| {
            !self.accessible[w1][w2] || !self.accessible[w2][w3] || self.accessible[w1][w3]
        })
    }

    pub fn is_symmetric(&self) -> bool {
        iproduct!(0..self.num_worlds, 0..self.num_worlds)
            .all(|(w1, w2)| !self.accessible[w1][w2] || self.accessible[w2][w1])
    }

    pub fn is_serial(&self) -> bool {
        (0..self.num_worlds).all(|w| (0..self.num_worlds).any(|v| self.accessible[w][v]))
    }
}

#[derive(Debug, Clone)]
pub struct KripkeModel {
    pub frame: KripkeFrame,
    pub valuation: Vec<Vec<bool>>,
    pub num_propositions: usize,
}

impl KripkeModel {
    pub fn new(frame: KripkeFrame, valuation: Vec<Vec<bool>>) -> Self {
        let num_propositions = valuation.len();
        Self {
            frame,
            valuation,
            num_propositions,
        }
    }
}

#[derive(Debug, Clone)]
pub enum ModalFormula {
    Atom(usize),
    Not(Box<ModalFormula>),
    And(Box<ModalFormula>, Box<ModalFormula>),
    Or(Box<ModalFormula>, Box<ModalFormula>),
    Implies(Box<ModalFormula>, Box<ModalFormula>),
    Necessarily(Box<ModalFormula>),
    Possibly(Box<ModalFormula>),
    Knows(usize, Box<ModalFormula>),
}

pub fn eval_modal(formula: &ModalFormula, model: &KripkeModel, world: usize) -> bool {
    match formula {
        ModalFormula::Atom(p) => {
            if *p < model.valuation.len() && world < model.valuation[*p].len() {
                model.valuation[*p][world]
            } else {
                false
            }
        }
        ModalFormula::Not(phi) => !eval_modal(phi, model, world),
        ModalFormula::And(phi, psi) => {
            eval_modal(phi, model, world) && eval_modal(psi, model, world)
        }
        ModalFormula::Or(phi, psi) => {
            eval_modal(phi, model, world) || eval_modal(psi, model, world)
        }
        ModalFormula::Implies(phi, psi) => {
            !eval_modal(phi, model, world) || eval_modal(psi, model, world)
        }
        ModalFormula::Necessarily(phi) => {
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .all(|v| eval_modal(phi, model, v))
        }
        ModalFormula::Possibly(phi) => {
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .any(|v| eval_modal(phi, model, v))
        }
        ModalFormula::Knows(_, phi) => {
            (0..model.frame.num_worlds)
                .filter(|&v| model.frame.accessible[world][v])
                .all(|v| eval_modal(phi, model, v))
        }
    }
}

pub fn valid_in_model(formula: &ModalFormula, model: &KripkeModel) -> bool {
    (0..model.frame.num_worlds).all(|w| eval_modal(formula, model, w))
}

pub fn satisfiable_in_model(formula: &ModalFormula, model: &KripkeModel) -> bool {
    (0..model.frame.num_worlds).any(|w| eval_modal(formula, model, w))
}

#[derive(Debug, Clone)]
pub struct EpistemicHorizon {
    pub total_propositions: usize,
    pub decidable: Vec<usize>,
    pub undecidable: Vec<usize>,
    pub horizon_ratio: f64,
    pub laplacian_eigenvalues: Vec<f64>,
    pub spectral_gap: f64,
}

pub fn logical_laplacian(frame: &KripkeFrame) -> Vec<Vec<f64>> {
    let n = frame.num_worlds;

    (0..n)
        .map(|i| {
            let degree: f64 = (0..n).filter(|&j| frame.accessible[i][j]).count() as f64;
            (0..n)
                .map(|j| {
                    if i == j {
                        degree
                    } else if frame.accessible[i][j] {
                        -1.0
                    } else {
                        0.0
                    }
                })
                .collect()
        })
        .collect()
}

pub fn jacobi_eigenvalues_symmetric(matrix: &[Vec<f64>], max_iter: usize, tol: f64) -> Vec<f64> {
    let n = matrix.len();
    if n == 0 {
        return vec![];
    }

    let mut a: Vec<Vec<f64>> = matrix.to_vec();

    for _ in 0..max_iter {
        let (max_val, p, q) = iproduct!(0..n, 0..n).filter(|&(i, j)| i < j).fold(
            (0.0f64, 0, 1),
            |(max_val, p, q), (i, j)| {
                let val = a[i][j].abs();
                if val > max_val {
                    (val, i, j)
                } else {
                    (max_val, p, q)
                }
            },
        );

        if max_val < tol {
            break;
        }

        let diff = a[q][q] - a[p][p];
        let theta = if diff.abs() < 1e-15 {
            core::f64::consts::FRAC_PI_4
        } else {
            0.5 * (2.0 * a[p][q] / diff).atan()
        };

        let cos_t = theta.cos();
        let sin_t = theta.sin();

        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];

        a[p][p] = cos_t * cos_t * app - 2.0 * cos_t * sin_t * apq + sin_t * sin_t * aqq;
        a[q][q] = sin_t * sin_t * app + 2.0 * cos_t * sin_t * apq + cos_t * cos_t * aqq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;

        (0..n).filter(|&k| k != p && k != q).for_each(|k| {
            let akp = a[k][p];
            let akq = a[k][q];
            a[k][p] = cos_t * akp - sin_t * akq;
            a[p][k] = a[k][p];
            a[k][q] = sin_t * akp + cos_t * akq;
            a[q][k] = a[k][q];
        });
    }

    let mut eigenvalues: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(core::cmp::Ordering::Equal));
    eigenvalues
}

pub fn compute_epistemic_horizon(model: &KripkeModel) -> EpistemicHorizon {
    let (decidable_pairs, undecidable_pairs): (Vec<(usize, bool)>, Vec<(usize, bool)>) = (0..model
        .num_propositions)
        .map(|p| {
            let formula = ModalFormula::Atom(p);
            let is_valid = valid_in_model(&formula, model);
            let is_satisfiable = satisfiable_in_model(&formula, model);
            (p, is_valid || !is_satisfiable)
        })
        .partition(|(_, is_decidable)| *is_decidable);

    let decidable: Vec<usize> = decidable_pairs.into_iter().map(|(p, _)| p).collect();
    let undecidable: Vec<usize> = undecidable_pairs.into_iter().map(|(p, _)| p).collect();

    let total = model.num_propositions;
    let horizon_ratio = if total > 0 {
        undecidable.len() as f64 / total as f64
    } else {
        0.0
    };

    let laplacian = logical_laplacian(&model.frame);
    let eigenvalues = jacobi_eigenvalues_symmetric(&laplacian, 1000, 1e-10);

    let spectral_gap = eigenvalues
        .iter()
        .filter(|&&e| e > 1e-9)
        .copied()
        .next()
        .unwrap_or(0.0);

    EpistemicHorizon {
        total_propositions: total,
        decidable,
        undecidable,
        horizon_ratio,
        laplacian_eigenvalues: eigenvalues,
        spectral_gap,
    }
}

pub fn is_complete(horizon: &EpistemicHorizon) -> bool {
    horizon.undecidable.is_empty()
}

pub fn goedel_ratio(horizon: &EpistemicHorizon) -> f64 {
    horizon.horizon_ratio
}

#[derive(Debug, Clone)]
pub struct KripkeSheaf {
    pub frame: KripkeFrame,
    pub sections: Vec<Vec<f64>>,
}

impl KripkeSheaf {
    pub fn new(frame: KripkeFrame, sections: Vec<Vec<f64>>) -> Self {
        Self { frame, sections }
    }

    pub fn section_mismatch(&self, w1: usize, w2: usize) -> f64 {
        if w1 >= self.sections.len() || w2 >= self.sections.len() {
            return 0.0;
        }

        let s1 = &self.sections[w1];
        let s2 = &self.sections[w2];
        let len = s1.len().min(s2.len());

        let common_dist: f64 = (0..len).map(|i| (s1[i] - s2[i]).abs()).sum();

        let s1_excess: f64 = (len..s1.len()).map(|i| s1[i].abs()).sum();

        let s2_excess: f64 = (len..s2.len()).map(|i| s2[i].abs()).sum();

        common_dist + s1_excess + s2_excess
    }

    pub fn total_l1_tension(&self) -> f64 {
        iproduct!(0..self.frame.num_worlds, 0..self.frame.num_worlds)
            .filter(|&(w1, w2)| self.frame.accessible[w1][w2])
            .map(|(w1, w2)| self.section_mismatch(w1, w2))
            .sum()
    }

    pub fn is_consistent(&self, tol: f64) -> bool {
        iproduct!(0..self.frame.num_worlds, 0..self.frame.num_worlds)
            .filter(|&(w1, w2)| self.frame.accessible[w1][w2])
            .all(|(w1, w2)| self.section_mismatch(w1, w2) <= tol)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diamond_lattice() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true, true, true],    // 0 <= all
            vec![false, true, false, true],  // 1 <= 1, 3
            vec![false, false, true, true],  // 2 <= 2, 3
            vec![false, false, false, true], // 3 <= 3
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    fn chain_3() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true, true],   // 0 <= all
            vec![false, true, true],  // 1 <= 1, 2
            vec![false, false, true], // 2 <= 2
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    fn powerset_1() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true],  // 0 <= all
            vec![false, true], // 1 <= 1
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    fn powerset_2() -> HeytingAlgebra {
        let leq = vec![
            vec![true, true, true, true],    // empty <= all
            vec![false, true, false, true],  // {a} <= {a}, {a,b}
            vec![false, false, true, true],  // {b} <= {b}, {a,b}
            vec![false, false, false, true], // {a,b} <= {a,b}
        ];
        HeytingAlgebra::new(leq).unwrap()
    }

    #[test]
    fn test_heyting_meet_join_diamond() {
        let h = diamond_lattice();

        assert_eq!(h.meet(1, 2), 0);

        assert_eq!(h.join(1, 2), 3);

        assert_eq!(h.meet(1, 3), 1);

        assert_eq!(h.join(0, 1), 1);
    }

    #[test]
    fn test_heyting_implies_reflexive() {
        let h = diamond_lattice();
        (0..h.size).for_each(|a| {
            assert_eq!(
                h.implies(a, a),
                h.top,
                "a -> a should equal top for a={}",
                a
            );
        });
    }

    #[test]
    fn test_heyting_double_negation_failure() {
        let h = chain_3();

        let neg_1 = h.negate(1);
        let double_neg_1 = h.negate(neg_1);

        assert_ne!(
            double_neg_1, 1,
            "Double negation should fail in non-Boolean algebra"
        );
    }

    #[test]
    fn test_boolean_algebra_detection() {
        let ps = powerset_2();
        assert!(ps.is_boolean(), "Power set lattice should be Boolean");

        let ch = chain_3();
        assert!(!ch.is_boolean(), "3-chain should not be Boolean");
    }

    #[test]
    fn test_non_boolean_chain() {
        let h = chain_3();
        let neg_1 = h.negate(1);
        let disj = h.join(1, neg_1);
        assert_ne!(disj, h.top, "Excluded middle should fail in 3-chain");
    }

    #[test]
    fn test_intuitionistic_tautology_implies_self() {
        let h = diamond_lattice();
        let prop = IntuitionisticProp::Implies(
            Box::new(IntuitionisticProp::Atom(0)),
            Box::new(IntuitionisticProp::Atom(0)),
        );
        assert!(is_intuitionistic_tautology(&prop, &h));
    }

    #[test]
    fn test_excluded_middle_not_tautology() {
        let h = chain_3();
        let prop = IntuitionisticProp::Join(
            Box::new(IntuitionisticProp::Atom(0)),
            Box::new(IntuitionisticProp::Not(Box::new(IntuitionisticProp::Atom(
                0,
            )))),
        );
        assert!(
            !is_intuitionistic_tautology(&prop, &h),
            "Excluded middle should not be a tautology in non-Boolean algebra"
        );
    }

    #[test]
    fn test_kripke_frame_reflexivity() {
        let accessible = vec![vec![true, true], vec![false, true]];
        let frame = KripkeFrame::new(accessible);
        assert!(frame.is_reflexive());

        let accessible2 = vec![vec![false, true], vec![false, true]];
        let frame2 = KripkeFrame::new(accessible2);
        assert!(!frame2.is_reflexive());
    }

    #[test]
    fn test_modal_necessarily() {
        let accessible = vec![vec![true, true], vec![false, true]];
        let frame = KripkeFrame::new(accessible);

        let valuation = vec![vec![true, true]];
        let model = KripkeModel::new(frame, valuation);

        let formula = ModalFormula::Necessarily(Box::new(ModalFormula::Atom(0)));
        assert!(eval_modal(&formula, &model, 0));
    }

    #[test]
    fn test_modal_possibly() {
        let accessible = vec![vec![false, true], vec![false, false]];
        let frame = KripkeFrame::new(accessible);

        let valuation = vec![vec![false, true]];
        let model = KripkeModel::new(frame, valuation);

        let formula = ModalFormula::Possibly(Box::new(ModalFormula::Atom(0)));
        assert!(eval_modal(&formula, &model, 0));
    }

    #[test]
    fn test_epistemic_horizon_fully_decidable() {
        let accessible = vec![vec![true]];
        let frame = KripkeFrame::new(accessible);
        let valuation = vec![vec![true]]; // p0 is true at world 0
        let model = KripkeModel::new(frame, valuation);

        let horizon = compute_epistemic_horizon(&model);
        assert_eq!(
            goedel_ratio(&horizon),
            0.0,
            "Fully decidable model should have Goedel ratio 0"
        );
        assert!(is_complete(&horizon));
    }

    #[test]
    fn test_epistemic_horizon_undecidable() {
        let accessible = vec![vec![true, false], vec![false, true]];
        let frame = KripkeFrame::new(accessible);
        let valuation = vec![vec![true, false]]; // p0: true at 0, false at 1
        let model = KripkeModel::new(frame, valuation);

        let horizon = compute_epistemic_horizon(&model);
        assert!(
            goedel_ratio(&horizon) > 0.0,
            "Model with undecidable prop should have Goedel ratio > 0"
        );
        assert!(!is_complete(&horizon));
    }

    #[test]
    fn test_kripke_sheaf_consistent() {
        let accessible = vec![vec![true, true], vec![true, true]];
        let frame = KripkeFrame::new(accessible);
        let sections = vec![vec![1.0, 2.0, 3.0], vec![1.0, 2.0, 3.0]];
        let sheaf = KripkeSheaf::new(frame, sections);

        let tension = sheaf.total_l1_tension();
        assert!(
            tension.abs() < 1e-10,
            "Consistent sheaf should have near-zero tension"
        );
        assert!(sheaf.is_consistent(1e-10));
    }

    #[test]
    fn test_kripke_sheaf_inconsistent() {
        let accessible = vec![vec![true, true], vec![true, true]];
        let frame = KripkeFrame::new(accessible);
        let sections = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0], // Different
        ];
        let sheaf = KripkeSheaf::new(frame, sections);

        let tension = sheaf.total_l1_tension();
        assert!(
            tension > 0.0,
            "Inconsistent sheaf should have positive tension"
        );
        assert!(!sheaf.is_consistent(1e-10));
    }

    #[test]
    fn test_laplacian_eigenvalues_connected() {
        let accessible = vec![
            vec![false, true, false],
            vec![true, false, true],
            vec![false, true, false],
        ];
        let frame = KripkeFrame::new(accessible);
        let laplacian = logical_laplacian(&frame);
        let eigenvalues = jacobi_eigenvalues_symmetric(&laplacian, 1000, 1e-10);

        let num_zeros = eigenvalues.iter().filter(|&&e| e.abs() < 1e-8).count();
        assert_eq!(
            num_zeros, 1,
            "Connected graph should have exactly one zero eigenvalue"
        );
    }

    #[test]
    fn test_distributive_law() {
        let h = diamond_lattice();
        assert!(
            h.is_distributive(),
            "Diamond lattice should be distributive"
        );
    }

    #[test]
    fn test_atoms() {
        let h = diamond_lattice();
        let atoms = h.atoms();
        assert_eq!(atoms.len(), 2);
        assert!(atoms.contains(&1));
        assert!(atoms.contains(&2));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__epistemic_topoi.rs
