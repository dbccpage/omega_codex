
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
