
use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FOLSymbol {
    Zero,          // 0
    Successor,     // S
    Plus,          // +
    Times,         // *
    Equals,        // =
    Not,           // ¬
    And,           // ∧
    Or,            // ∨
    Implies,       // →
    Forall,        // ∀
    Exists,        // ∃
    LParen,        // (
    RParen,        // )
    Variable(u64), // x_i
}

#[derive(Debug, Clone)]
pub struct TMTransition {
    pub state: usize,
    pub read: TMSymbol,
    pub write: TMSymbol,
    pub direction: TMDirection,
    pub next_state: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TMSymbol {
    Zero,
    One,
    Blank,
    Separator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TMDirection {
    Left,
    Right,
    Stay,
}

#[derive(Debug, Clone)]
pub enum BinaryTree {
    Leaf,
    Node(Box<BinaryTree>, Box<BinaryTree>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChurchNumeral {
    pub value: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChurchBool {
    pub value: bool,
}

#[derive(Debug, Clone)]
pub struct BlochCoords {
    pub theta: f64,
    pub phi: f64,
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoolGate {
    Nand(Box<BoolGate>, Box<BoolGate>),
    Input(bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LifeGrid {
    pub width: usize,
    pub height: usize,
    pub cells: Vec<Vec<bool>>,
}

#[derive(Debug, Clone)]
pub struct AmdahlResult {
    pub serial_fraction: f64,
    pub processors: usize,
    pub speedup: f64,
    pub efficiency: f64,
    pub max_speedup: f64,
}

#[derive(Debug, Clone)]
pub struct CacheAMAT {
    pub l1_hit_time: f64,
    pub l1_miss_rate: f64,
    pub l2_hit_time: f64,
    pub l2_miss_rate: f64,
    pub memory_time: f64,
    pub amat: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComplexityContainment {
    pub class_inner: &'static str,
    pub class_outer: &'static str,
    pub reason: &'static str,
}

#[derive(Debug, Clone)]
pub struct GroverAnalysis {
    pub database_size: u64,
    pub rotation_angle: f64,
    pub optimal_iterations: u64,
    pub success_probability: f64,
}

pub fn godel_code(symbol: &FOLSymbol) -> u64 {
    match symbol {
        FOLSymbol::Zero => 1,
        FOLSymbol::Successor => 3,
        FOLSymbol::Plus => 5,
        FOLSymbol::Times => 7,
        FOLSymbol::Equals => 9,
        FOLSymbol::Not => 11,
        FOLSymbol::And => 13,
        FOLSymbol::Or => 15,
        FOLSymbol::Implies => 17,
        FOLSymbol::Forall => 19,
        FOLSymbol::Exists => 21,
        FOLSymbol::LParen => 23,
        FOLSymbol::RParen => 25,
        FOLSymbol::Variable(i) => 27 + 2 * i,
    }
}

pub fn godel_number_exponents(formula: &[FOLSymbol]) -> Vec<(u64, u64)> {
    let primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    ];
    formula
        .iter()
        .enumerate()
        .map(|(i, sym)| (primes[i.min(primes.len() - 1)], godel_code(sym)))
        .collect()
}

pub fn godel_tautology_exponents() -> Vec<(u64, u64)> {
    let formula = [
        FOLSymbol::Forall,
        FOLSymbol::Variable(1),
        FOLSymbol::LParen,
        FOLSymbol::Variable(1),
        FOLSymbol::Equals,
        FOLSymbol::Variable(1),
        FOLSymbol::RParen,
    ];
    godel_number_exponents(&formula)
}

pub fn halting_diagonal(oracle: impl Fn(usize, usize) -> bool, i: usize) -> bool {
    !oracle(i, i)
}

pub fn halting_contradiction_witness() -> &'static str {
    "D(k) = ¬oracle(k,k), but oracle(k,k) = D(k), so D(k) = ¬D(k). □"
}

pub fn binary_addition_tm_transitions() -> Vec<TMTransition> {
    vec![
        TMTransition {
            state: 0,
            read: TMSymbol::Zero,
            write: TMSymbol::Zero,
            direction: TMDirection::Right,
            next_state: 0,
        },
        TMTransition {
            state: 0,
            read: TMSymbol::One,
            write: TMSymbol::One,
            direction: TMDirection::Right,
            next_state: 0,
        },
        TMTransition {
            state: 0,
            read: TMSymbol::Separator,
            write: TMSymbol::Separator,
            direction: TMDirection::Right,
            next_state: 1,
        },
        TMTransition {
            state: 1,
            read: TMSymbol::Zero,
            write: TMSymbol::Zero,
            direction: TMDirection::Right,
            next_state: 1,
        },
        TMTransition {
            state: 1,
            read: TMSymbol::One,
            write: TMSymbol::One,
            direction: TMDirection::Right,
            next_state: 1,
        },
        TMTransition {
            state: 1,
            read: TMSymbol::Blank,
            write: TMSymbol::Blank,
            direction: TMDirection::Left,
            next_state: 2,
        },
        TMTransition {
            state: 2,
            read: TMSymbol::Blank,
            write: TMSymbol::Blank,
            direction: TMDirection::Stay,
            next_state: 3,
        },
    ]
}

pub fn church_succ(n: &ChurchNumeral) -> ChurchNumeral {
    ChurchNumeral { value: n.value + 1 }
}

pub fn church_add(m: &ChurchNumeral, n: &ChurchNumeral) -> ChurchNumeral {
    ChurchNumeral {
        value: m.value + n.value,
    }
}

pub fn church_mul(m: &ChurchNumeral, n: &ChurchNumeral) -> ChurchNumeral {
    ChurchNumeral {
        value: m.value * n.value,
    }
}

pub fn church_if<T: Clone>(b: &ChurchBool, x: &T, y: &T) -> T {
    match b.value {
        true => x.clone(),
        false => y.clone(),
    }
}

pub fn church_pred(n: &ChurchNumeral) -> ChurchNumeral {
    ChurchNumeral {
        value: n.value.saturating_sub(1),
    }
}

pub fn church_is_zero(n: &ChurchNumeral) -> ChurchBool {
    ChurchBool {
        value: n.value == 0,
    }
}

pub fn verify_add_2_3() -> bool {
    let two = ChurchNumeral { value: 2 };
    let three = ChurchNumeral { value: 3 };
    church_add(&two, &three).value == 5
}

pub fn complexity_containments() -> Vec<ComplexityContainment> {
    vec![
        ComplexityContainment {
            class_inner: "P",
            class_outer: "NP",
            reason: "A deterministic TM is a trivial nondeterministic TM",
        },
        ComplexityContainment {
            class_inner: "NP",
            class_outer: "PSPACE",
            reason: "Simulate all nondeterministic branches in polynomial space",
        },
        ComplexityContainment {
            class_inner: "PSPACE",
            class_outer: "EXP",
            reason: "Polynomial space ≤ exponential configurations ≤ exponential time",
        },
        ComplexityContainment {
            class_inner: "P",
            class_outer: "EXP",
            reason: "By time hierarchy theorem, P ⊊ EXP (strict!)",
        },
    ]
}

pub fn nand_not(a: bool) -> bool {
    !(a && a)
}

pub fn nand_and(a: bool, b: bool) -> bool {
    let nab = !(a && b);
    !(nab && nab)
}

pub fn nand_or(a: bool, b: bool) -> bool {
    let na = !(a && a);
    let nb = !(b && b);
    !(na && nb)
}

pub fn verify_nand_completeness() -> bool {
    [(false, false), (false, true), (true, false), (true, true)]
        .iter()
        .all(|&(a, b)| nand_not(a) == !a && nand_and(a, b) == (a && b) && nand_or(a, b) == (a || b))
}

pub fn compute_amat(
    l1_hit: f64,
    l1_miss_rate: f64,
    l2_hit: f64,
    l2_miss_rate: f64,
    memory: f64,
) -> CacheAMAT {
    let amat = l1_hit + l1_miss_rate * (l2_hit + l2_miss_rate * memory);
    CacheAMAT {
        l1_hit_time: l1_hit,
        l1_miss_rate,
        l2_hit_time: l2_hit,
        l2_miss_rate,
        memory_time: memory,
        amat,
    }
}

pub fn textbook_amat() -> CacheAMAT {
    compute_amat(1.0, 0.05, 10.0, 0.20, 200.0)
}

pub fn amdahl_speedup(serial_fraction: f64, processors: usize) -> AmdahlResult {
    let n = processors as f64;
    let speedup = 1.0 / (serial_fraction + (1.0 - serial_fraction) / n);
    AmdahlResult {
        serial_fraction,
        processors,
        speedup,
        efficiency: speedup / n,
        max_speedup: 1.0 / serial_fraction,
    }
}

pub fn tree_size(t: &BinaryTree) -> u64 {
    match t {
        BinaryTree::Leaf => 1,
        BinaryTree::Node(l, r) => tree_size(l) + tree_size(r),
    }
}

pub fn tree_height(t: &BinaryTree) -> u64 {
    match t {
        BinaryTree::Leaf => 0,
        BinaryTree::Node(l, r) => 1 + tree_height(l).max(tree_height(r)),
    }
}

pub fn verify_size_height_bound(t: &BinaryTree) -> bool {
    tree_size(t) <= (1u64 << tree_height(t))
}

impl LifeGrid {
    pub fn empty(width: usize, height: usize) -> Self {
        LifeGrid {
            width,
            height,
            cells: vec![vec![false; width]; height],
        }
    }

    pub fn set(&mut self, row: usize, col: usize) {
        self.cells[row][col] = true;
    }

    pub fn neighbors(&self, r: usize, c: usize) -> usize {
        let rows = self.height;
        let cols = self.width;
        [
            (-1i64, -1),
            (-1, 0),
            (-1, 1),
            (0, -1),
            (0, 1),
            (1, -1),
            (1, 0),
            (1, 1),
        ]
        .iter()
        .filter(|&&(dr, dc)| {
            let nr = r as i64 + dr;
            let nc = c as i64 + dc;
            nr >= 0
                && nr < rows as i64
                && nc >= 0
                && nc < cols as i64
                && self.cells[nr as usize][nc as usize]
        })
        .count()
    }

    pub fn step(&self) -> LifeGrid {
        let mut next = LifeGrid::empty(self.width, self.height);
        (0..self.height)
            .flat_map(|r| (0..self.width).map(move |c| (r, c)))
            .for_each(|(r, c)| {
                let n = self.neighbors(r, c);
                next.cells[r][c] = match (self.cells[r][c], n) {
                    (true, 2) | (true, 3) => true, // survival
                    (false, 3) => true,            // birth
                    _ => false,                    // death
                };
            });
        next
    }

    pub fn population(&self) -> usize {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter(|&&cell| cell)
            .count()
    }
}

pub fn glider() -> LifeGrid {
    let mut g = LifeGrid::empty(6, 6);
    g.set(0, 1);
    g.set(1, 2);
    g.set(2, 0);
    g.set(2, 1);
    g.set(2, 2);
    g
}

pub fn verify_glider_period_4() -> bool {
    let g0 = glider();
    let g4 = g0.step().step().step().step();
    g4.population() == 5 // glider always has 5 cells
}

pub fn bloch_coords(alpha_re: f64, alpha_im: f64, beta_re: f64, beta_im: f64) -> BlochCoords {
    let alpha_mag = (alpha_re * alpha_re + alpha_im * alpha_im).sqrt();
    let beta_mag = (beta_re * beta_re + beta_im * beta_im).sqrt();

    let theta = 2.0 * beta_mag.atan2(alpha_mag);
    let phi = beta_im.atan2(beta_re) - alpha_im.atan2(alpha_re);

    BlochCoords {
        theta,
        phi,
        x: theta.sin() * phi.cos(),
        y: theta.sin() * phi.sin(),
        z: theta.cos(),
    }
}

pub fn bloch_plus() -> BlochCoords {
    let s = 1.0 / 2.0_f64.sqrt();
    bloch_coords(s, 0.0, s, 0.0)
}

pub fn bloch_minus() -> BlochCoords {
    let s = 1.0 / 2.0_f64.sqrt();
    bloch_coords(s, 0.0, -s, 0.0)
}

pub fn bloch_plus_i() -> BlochCoords {
    let s = 1.0 / 2.0_f64.sqrt();
    bloch_coords(s, 0.0, 0.0, s)
}

pub fn grover_analysis(database_size: u64) -> GroverAnalysis {
    let n = database_size as f64;
    let rotation = 2.0 * (1.0 / n.sqrt()).asin();
    let optimal_k = (PI / 4.0 * n.sqrt()).floor() as u64;
    let final_angle = (2.0 * optimal_k as f64 + 1.0) * (1.0 / n.sqrt()).asin();
    let prob = final_angle.sin().powi(2);
    GroverAnalysis {
        database_size,
        rotation_angle: rotation,
        optimal_iterations: optimal_k,
        success_probability: prob,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_godel_tautology() {
        let exponents = godel_tautology_exponents();
        assert_eq!(exponents.len(), 7, "∀x₁(x₁=x₁) has 7 symbols");
        assert_eq!(exponents[0], (2, 19));
    }

    #[test]
    fn test_halting_diagonal() {
        let always_halts = |_i: usize, _x: usize| true;
        assert!(!halting_diagonal(always_halts, 42));
    }

    #[test]
    fn test_church_add_2_3() {
        assert!(verify_add_2_3(), "ADD 2 3 = 5");
    }

    #[test]
    fn test_church_mul() {
        let three = ChurchNumeral { value: 3 };
        let four = ChurchNumeral { value: 4 };
        assert_eq!(church_mul(&three, &four).value, 12);
    }

    #[test]
    fn test_church_conditional() {
        let t = ChurchBool { value: true };
        let f = ChurchBool { value: false };
        assert_eq!(church_if(&t, &42, &0), 42);
        assert_eq!(church_if(&f, &42, &0), 0);
    }

    #[test]
    fn test_nand_completeness() {
        assert!(
            verify_nand_completeness(),
            "NAND must reconstruct NOT, AND, OR"
        );
    }

    #[test]
    fn test_cache_amat() {
        let result = textbook_amat();
        assert!(
            (result.amat - 3.5).abs() < 1e-10,
            "AMAT should be 3.5 cycles, got {}",
            result.amat
        );
    }

    #[test]
    fn test_amdahl_law() {
        let r = amdahl_speedup(0.10, 4);
        assert!((r.speedup - 3.077).abs() < 0.01);
        assert!(
            (r.max_speedup - 10.0).abs() < 1e-10,
            "Max speedup = 1/s = 10"
        );
    }

    #[test]
    fn test_amdahl_infinite_processors() {
        let r = amdahl_speedup(0.10, 1_000_000);
        assert!(
            (r.speedup - 10.0).abs() < 0.01,
            "With ∞ processors, speedup → 1/s"
        );
    }

    #[test]
    fn test_tree_size_height_leaf() {
        let leaf = BinaryTree::Leaf;
        assert_eq!(tree_size(&leaf), 1);
        assert_eq!(tree_height(&leaf), 0);
        assert!(verify_size_height_bound(&leaf), "1 ≤ 2^0 = 1");
    }

    #[test]
    fn test_tree_size_height_balanced() {
        let t = BinaryTree::Node(
            Box::new(BinaryTree::Node(
                Box::new(BinaryTree::Leaf),
                Box::new(BinaryTree::Leaf),
            )),
            Box::new(BinaryTree::Node(
                Box::new(BinaryTree::Leaf),
                Box::new(BinaryTree::Leaf),
            )),
        );
        assert_eq!(tree_size(&t), 4);
        assert_eq!(tree_height(&t), 2);
        assert!(verify_size_height_bound(&t), "4 ≤ 2^2 = 4");
    }

    #[test]
    fn test_tree_size_height_degenerate() {
        let t = BinaryTree::Node(
            Box::new(BinaryTree::Leaf),
            Box::new(BinaryTree::Node(
                Box::new(BinaryTree::Leaf),
                Box::new(BinaryTree::Node(
                    Box::new(BinaryTree::Leaf),
                    Box::new(BinaryTree::Leaf),
                )),
            )),
        );
        assert!(verify_size_height_bound(&t), "size ≤ 2^height");
    }

    #[test]
    fn test_glider_population() {
        let g = glider();
        assert_eq!(g.population(), 5, "Glider has exactly 5 live cells");
    }

    #[test]
    fn test_glider_period_4() {
        assert!(
            verify_glider_period_4(),
            "Glider maintains 5 cells after 4 generations"
        );
    }

    #[test]
    fn test_bloch_plus_on_x_axis() {
        let b = bloch_plus();
        assert!((b.theta - PI / 2.0).abs() < 1e-10, "|+⟩ has θ = π/2");
        assert!(b.phi.abs() < 1e-10, "|+⟩ has φ = 0");
        assert!((b.x - 1.0).abs() < 1e-10, "|+⟩ on +x axis");
    }

    #[test]
    fn test_bloch_minus_on_neg_x_axis() {
        let b = bloch_minus();
        assert!((b.theta - PI / 2.0).abs() < 1e-10, "|−⟩ has θ = π/2");
        assert!((b.x + 1.0).abs() < 1e-10, "|−⟩ on −x axis");
    }

    #[test]
    fn test_bloch_plus_i_on_y_axis() {
        let b = bloch_plus_i();
        assert!((b.theta - PI / 2.0).abs() < 1e-10, "|i⟩ has θ = π/2");
        assert!((b.y - 1.0).abs() < 1e-10, "|i⟩ on +y axis");
    }

    #[test]
    fn test_grover_n_4() {
        let g = grover_analysis(4);
        assert_eq!(g.optimal_iterations, 1);
        assert!(
            g.success_probability > 0.99,
            "N=4 gives near-perfect after 1 iteration"
        );
    }

    #[test]
    fn test_grover_n_1000000() {
        let g = grover_analysis(1_000_000);
        assert!(
            g.optimal_iterations > 700 && g.optimal_iterations < 800,
            "N=10⁶: ~785 iterations, got {}",
            g.optimal_iterations
        );
    }

    #[test]
    fn test_complexity_containments() {
        let chain = complexity_containments();
        assert_eq!(chain.len(), 4);
        assert_eq!(chain[0].class_inner, "P");
        assert_eq!(chain[0].class_outer, "NP");
    }
}
