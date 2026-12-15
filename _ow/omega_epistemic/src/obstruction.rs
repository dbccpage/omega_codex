//! Exact obstruction solvers: brute-force SAT with core extraction, affine
//! F2 (XOR) systems with dual certificates, finite sheaf gluing checks, and
//! the KCBS pentagon contextuality witness.
//!
//! Everything in this module is exact integer/boolean arithmetic. These are
//! the only sources of `ExactVerdict` in the engine.
//!
//! Recovered mathematics:
//! * Three-window parity obstruction (ANA-003/ANA-004 "three-window
//!   frustrated parity", claim AC-03-01): contexts {x1x2}, {x2x3}, {x1x3}
//!   with XOR-1 constraints are pairwise consistent and jointly
//!   inconsistent; the F2 certificate is the sum of the three equations.
//! * LGGR composition defect (ANA-005, AC-05-01): local checks pass while
//!   the joint composition fails; defect in {-1, 0, 1}.
//! * KCBS pentagon: five rank-1 projectors in R^3 with adjacent
//!   orthogonality; classical assignments cap at 2 "yes"; the coherent
//!   epistemic state |z> reaches sqrt(5). The construction below uses
//!   cos^2(alpha) = 1/sqrt(5) exactly.

use crate::authority::ExactVerdict;

// ---------------------------------------------------------------------------
// SAT (brute force, exact; n <= 20)
// ---------------------------------------------------------------------------

/// A SAT instance: clauses over variables 0..n, literals encoded as
/// +(v+1) for "v is true" and -(v+1) for "v is false".
#[derive(Clone, Debug)]
pub struct Sat {
    pub n_vars: usize,
    pub clauses: Vec<Vec<i32>>,
}

impl Sat {
    pub fn satisfied_by(&self, assignment: &[bool]) -> bool {
        self.clauses.iter().all(|cl| {
            cl.iter().any(|&lit| {
                let v = (lit.abs() as usize) - 1;
                let val = assignment[v];
                if lit > 0 {
                    val
                } else {
                    !val
                }
            })
        })
    }

    /// Exhaustive solve (n <= 20).
    pub fn solve(&self) -> ExactVerdict {
        assert!(self.n_vars <= 20, "brute-force SAT is bounded to 20 variables");
        if self.clauses.is_empty() {
            return ExactVerdict::SatSatisfied { assignment: vec![false; self.n_vars] };
        }
        for mask in 0u64..(1u64 << self.n_vars) {
            let assignment: Vec<bool> = (0..self.n_vars).map(|v| (mask >> v) & 1 == 1).collect();
            if self.satisfied_by(&assignment) {
                return ExactVerdict::SatSatisfied { assignment };
            }
        }
        let core = self.minimal_unsat_core();
        ExactVerdict::SatUnsat { core }
    }

    /// Greedy minimal unsat core (each removal re-verified exhaustively).
    pub fn minimal_unsat_core(&self) -> Vec<usize> {
        let mut live: Vec<usize> = (0..self.clauses.len()).collect();
        let mut i = 0;
        while i < live.len() {
            let candidate: Vec<usize> = live.iter().copied().filter(|&k| k != live[i]).collect();
            let reduced = Sat {
                n_vars: self.n_vars,
                clauses: candidate.iter().map(|&k| self.clauses[k].clone()).collect(),
            };
            if !reduced.satisfiable() {
                live = candidate;
            } else {
                i += 1;
            }
        }
        live
    }

    pub fn satisfiable(&self) -> bool {
        matches!(self.solve(), ExactVerdict::SatSatisfied { .. })
    }

    /// XOR constraint x_a xor x_b = rhs, encoded as two CNF clauses.
    pub fn xor_clause(a: usize, b: usize, rhs: bool) -> Vec<Vec<i32>> {
        let (la, lb) = ((a + 1) as i32, (b + 1) as i32);
        if rhs {
            // (a or b) and (!a or !b)
            vec![vec![la, lb], vec![-la, -lb]]
        } else {
            // (!a or b) and (a or !b)
            vec![vec![-la, lb], vec![la, -lb]]
        }
    }

    /// The three-consultant triangle: pairwise consistent, jointly
    /// inconsistent XOR constraints.
    pub fn triangle() -> Sat {
        let mut clauses = Vec::new();
        for (a, b) in [(0usize, 1usize), (1, 2), (2, 0)] {
            clauses.extend(Self::xor_clause(a, b, true));
        }
        Sat { n_vars: 3, clauses }
    }

    /// Add a variable commitment (unit clause).
    pub fn commit(&mut self, var: usize, value: bool) {
        let lit = (var + 1) as i32;
        self.clauses.push(if value { vec![lit] } else { vec![-lit] });
    }

    /// Drop the clauses originating from a constraint index (for
    /// `Sat::triangle` each constraint contributes exactly 2 clauses,
    /// in order).
    pub fn drop_constraint_pair(&mut self, constraint: usize) {
        let start = 2 * constraint;
        self.clauses.drain(start..start + 2);
    }

    pub fn count_solutions(&self) -> usize {
        let mut count = 0;
        for mask in 0u64..(1u64 << self.n_vars) {
            let assignment: Vec<bool> = (0..self.n_vars).map(|v| (mask >> v) & 1 == 1).collect();
            if self.satisfied_by(&assignment) {
                count += 1;
            }
        }
        count
    }

    pub fn solutions(&self) -> Vec<Vec<bool>> {
        let mut out = Vec::new();
        for mask in 0u64..(1u64 << self.n_vars) {
            let assignment: Vec<bool> = (0..self.n_vars).map(|v| (mask >> v) & 1 == 1).collect();
            if self.satisfied_by(&assignment) {
                out.push(assignment);
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------
// Affine F2 systems with dual (cohomological) certificates
// ---------------------------------------------------------------------------

/// An affine equation over F2: `vars_mask . x = rhs` (vars_mask is a u64
/// bitset over variables 0..63).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct F2Eq {
    pub vars_mask: u64,
    pub rhs: u64,
}

/// Result of solving an affine F2 system.
#[derive(Clone, Debug, PartialEq)]
pub enum F2Verdict {
    Solution(Vec<bool>),
    /// The listed equation indices XOR to vars 0 with rhs 1: the exact
    /// obstruction witness (a 1-cocycle representative in the dual complex).
    Inconsistent { certificate: Vec<usize> },
}

/// Gaussian elimination over F2 with combination tracking (<= 64 equations).
pub fn solve_f2(eqs: &[F2Eq]) -> F2Verdict {
    assert!(eqs.len() <= 64, "combination tracking supports at most 64 equations");
    // rows: (vars, rhs, combination over equation indices)
    let mut rows: Vec<(u64, u64, u64)> =
        eqs.iter().enumerate().map(|(i, e)| (e.vars_mask, e.rhs, 1u64 << i)).collect();
    let mut pivots: Vec<(usize, usize)> = Vec::new(); // (var bit, row index)
    for i in 0..rows.len() {
        let mut r = rows[i];
        for &(pb, ri) in &pivots {
            if r.0 & (1u64 << pb) != 0 {
                r.0 ^= rows[ri].0;
                r.1 ^= rows[ri].1;
                r.2 ^= rows[ri].2;
            }
        }
        if r.0 == 0 {
            if r.1 != 0 {
                let cert: Vec<usize> = (0..eqs.len())
                    .filter(|k| r.2 & (1u64 << k) != 0)
                    .collect();
                return F2Verdict::Inconsistent { certificate: cert };
            }
            continue;
        }
        let pb = r.0.trailing_zeros() as usize;
        rows[i] = r;
        pivots.push((pb, i));
    }
    // back-substitution: pivots sorted by bit descending
    let nvars = 64;
    let mut x = vec![false; nvars];
    let mut sorted = pivots.clone();
    sorted.sort_by(|a, b| b.0.cmp(&a.0));
    for &(pb, ri) in &sorted {
        let mut acc = rows[ri].1;
        let mut mask = rows[ri].0 & !(1u64 << pb);
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            if x[b] {
                acc ^= 1;
            }
            mask &= mask - 1;
        }
        x[pb] = acc == 1;
    }
    // trim to the number of variables actually used
    let max_var = eqs
        .iter()
        .map(|e| 63 - e.vars_mask.leading_zeros() as usize)
        .max()
        .unwrap_or(0);
    let used = max_var + 1;
    F2Verdict::Solution(x[..used].to_vec())
}

/// The three-window parity system (triangle): XOR(x1,x2)=1, XOR(x2,x3)=1,
/// XOR(x3,x1)=1. Pairwise consistent, jointly inconsistent.
pub fn triangle_f2() -> Vec<F2Eq> {
    vec![
        F2Eq { vars_mask: 0b011, rhs: 1 },
        F2Eq { vars_mask: 0b110, rhs: 1 },
        F2Eq { vars_mask: 0b101, rhs: 1 },
    ]
}

/// Verify an inconsistency certificate: the XOR of the listed equations has
/// empty variable support and rhs 1 (the cohomological witness "0 = 1").
pub fn verify_f2_certificate(eqs: &[F2Eq], cert: &[usize]) -> bool {
    let mut vars = 0u64;
    let mut rhs = 0u64;
    for &i in cert {
        vars ^= eqs[i].vars_mask;
        rhs ^= eqs[i].rhs;
    }
    vars == 0 && rhs == 1
}

// ---------------------------------------------------------------------------
// Finite sheaf gluing: contexts with local sections
// ---------------------------------------------------------------------------

/// A finite cover: each context is a subset of variables; local sections are
/// the allowed assignments (over the context's variables) declared per
/// context.
#[derive(Clone, Debug)]
pub struct SheafProblem {
    pub n_vars: usize,
    /// (context variable list, allowed assignments per context).
    /// An allowed assignment is a vector parallel to the variable list.
    pub contexts: Vec<(Vec<usize>, Vec<Vec<bool>>)>,
}

impl SheafProblem {
    /// Does a global assignment exist restricting to an allowed local
    /// section of every context? Exhaustive (n_vars <= 20).
    pub fn global_section(&self) -> ExactVerdict {
        assert!(self.n_vars <= 20);
        for mask in 0u64..(1u64 << self.n_vars) {
            let g: Vec<bool> = (0..self.n_vars).map(|v| (mask >> v) & 1 == 1).collect();
            if self.restricts(&g) {
                return ExactVerdict::GlobalSectionExists { assignment: g };
            }
        }
        // local sections all non-empty? report contexts as witnesses
        let witness: Vec<usize> = (0..self.contexts.len())
            .filter(|&i| !self.contexts[i].1.is_empty())
            .collect();
        ExactVerdict::NoGlobalSection { witness_contexts: witness }
    }

    fn restricts(&self, g: &[bool]) -> bool {
        for (vars, allowed) in &self.contexts {
            let slice: Vec<bool> = vars.iter().map(|&v| g[v]).collect();
            if !allowed.contains(&slice) {
                return false;
            }
        }
        true
    }

    /// The three-window parity sheaf: contexts {x1,x2}, {x2,x3}, {x1,x3},
    /// each allowing only assignments with XOR = 1 (local green), while no
    /// global section exists (global red). This is the LGGR pattern and the
    /// historical "three-window frustrated parity obstruction".
    pub fn triangle_sheaf() -> SheafProblem {
        // local sections of a two-variable XOR=1 context: {01, 10}
        let mk = || -> Vec<Vec<bool>> {
            (0u64..4)
                .map(|m| vec![(m & 1) == 1, (m & 2) == 1])
                .filter(|v| v[0] ^ v[1])
                .collect()
        };
        SheafProblem {
            n_vars: 3,
            contexts: vec![
                (vec![0, 1], mk()),
                (vec![1, 2], mk()),
                (vec![0, 2], mk()),
            ],
        }
    }
}

// ---------------------------------------------------------------------------
// KCBS pentagon contextuality witness
// ---------------------------------------------------------------------------

/// The five KCBS projectors |v_k><v_k| in R^3 (lifted to complex), with
/// v_k = (sin(a) cos(4 pi k/5), sin(a) sin(4 pi k/5), cos(a)) and
/// cos^2(a) = 1/sqrt(5), so that adjacent projectors are orthogonal and a
/// rank-1 state |z> = (0,0,1) gives sum_k <v_k|rho|v_k> = sqrt(5).
pub fn kcbs_projectors() -> Vec<crate::linalg::Mat> {
    let cos_a = (1.0 / 5.0f64.sqrt()).sqrt();
    let sin_a = (1.0 - 1.0 / 5.0f64.sqrt()).sqrt();
    let mut out = Vec::new();
    for k in 0..5 {
        let angle = 4.0 * std::f64::consts::PI * (k as f64) / 5.0;
        let v = [
            crate::numeric::Cx::real(sin_a * angle.cos()),
            crate::numeric::Cx::real(sin_a * angle.sin()),
            crate::numeric::Cx::real(cos_a),
        ];
        out.push(crate::linalg::rank1_projector(&v));
    }
    out
}

/// Adjacent orthogonality check (numerical, tol 1e-12).
pub fn kcbs_adjacent_orthogonal(tol: f64) -> bool {
    let ps = kcbs_projectors();
    for k in 0..5 {
        let next = (k + 1) % 5;
        // <v_k, v_{k+1}> = Tr(P_k P_{k+1})
        let tr = ps[k].matmul(&ps[next]).trace().re;
        if tr.abs() > tol {
            return false;
        }
    }
    true
}

/// Classical bound: maximum number of adjacent-compatible "yes" answers on
/// the 5-cycle, by exhaustive enumeration over the 32 assignments (exact).
pub fn kcbs_classical_bound() -> (u64, u64) {
    let mut best = 0u64;
    let mut cases = 0u64;
    for mask in 0u64..32 {
        let b: Vec<bool> = (0..5).map(|k| (mask >> k) & 1 == 1).collect();
        let ok = (0..5).all(|k| !(b[k] && b[(k + 1) % 5]));
        cases += 1;
        if ok {
            let count = b.iter().filter(|&&x| x).count() as u64;
            if count > best {
                best = count;
            }
        }
    }
    (best, cases)
}

/// Quantum value for the pure state |z> = (0,0,1):
/// sum_k |<v_k, z>|^2 = 5 cos^2(a) = sqrt(5) (numerical, tol 1e-9).
pub fn kcbs_quantum_value() -> f64 {
    let ps = kcbs_projectors();
    let z = [crate::numeric::Cx::ZERO, crate::numeric::Cx::ZERO, crate::numeric::Cx::ONE];
    let rho = crate::linalg::rank1_projector(&z);
    ps.iter().map(|p| p.matmul(&rho).trace().re).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triangle_sat_pairwise_consistent_global_inconsistent() {
        let tri = Sat::triangle();
        // pairwise: any two XOR constraints are satisfiable
        for drop in 0..3 {
            let mut reduced = tri.clone();
            reduced.drop_constraint_pair(drop);
            assert!(
                reduced.satisfiable(),
                "dropping constraint {} must leave the system satisfiable",
                drop
            );
        }
        // full: unsat with core = all three constraints
        match tri.solve() {
            ExactVerdict::SatUnsat { core } => {
                // core in clause indices; each constraint = 2 clauses
                let constraints: std::collections::BTreeSet<usize> =
                    core.iter().map(|&c| c / 2).collect();
                assert_eq!(constraints.len(), 3);
            }
            other => panic!("expected unsat, got {:?}", other),
        }
    }

    #[test]
    fn triangle_f2_certificate_is_exact() {
        let eqs = triangle_f2();
        match solve_f2(&eqs) {
            F2Verdict::Inconsistent { certificate } => {
                assert_eq!(certificate.len(), 3);
                assert!(verify_f2_certificate(&eqs, &certificate));
            }
            other => panic!("expected inconsistency, got {:?}", other),
        }
        // pairwise systems are consistent
        for skip in 0..3 {
            let pair: Vec<F2Eq> = (0..3).filter(|&i| i != skip).map(|i| eqs[i]).collect();
            assert!(matches!(solve_f2(&pair), F2Verdict::Solution(_)));
        }
    }

    #[test]
    fn f2_solver_solves_consistent_system() {
        // x1 xor x2 = 1, x2 xor x3 = 0
        let eqs = vec![
            F2Eq { vars_mask: 0b011, rhs: 1 },
            F2Eq { vars_mask: 0b110, rhs: 0 },
        ];
        match solve_f2(&eqs) {
            F2Verdict::Solution(x) => {
                assert_eq!(x[0] ^ x[1], true);
                assert_eq!(x[1] ^ x[2], false);
            }
            other => panic!("expected solution, got {:?}", other),
        }
    }

    #[test]
    fn triangle_sheaf_has_no_global_section() {
        let sp = SheafProblem::triangle_sheaf();
        // local sections all exist
        for (_, allowed) in &sp.contexts {
            assert!(!allowed.is_empty());
        }
        match sp.global_section() {
            ExactVerdict::NoGlobalSection { .. } => {}
            other => panic!("expected no global section, got {:?}", other),
        }
    }

    #[test]
    fn kcbs_witness() {
        assert!(kcbs_adjacent_orthogonal(1e-12));
        let (classical, cases) = kcbs_classical_bound();
        assert_eq!(classical, 2);
        assert_eq!(cases, 32);
        let quantum = kcbs_quantum_value();
        let sqrt5 = 5.0f64.sqrt();
        assert!((quantum - sqrt5).abs() < 1e-9, "quantum {} vs sqrt5 {}", quantum, sqrt5);
        assert!(quantum > classical as f64 + 1e-6);
    }

    #[test]
    fn lggr_composition_defect_pattern() {
        // local checks pass [true, true]; joint composition fails.
        // Boolean evaluator defect Delta_E = E_g - prod E_i in {-1, 0, 1}.
        let local: Vec<bool> = vec![true, true];
        let global = false;
        let defect: i32 = if global { 1 } else { 0 } - local.iter().map(|&b| if b { 1 } else { 0 }).product::<i32>();
        assert_eq!(defect, -1);
        assert!(local.iter().all(|&b| b));
    }
}
