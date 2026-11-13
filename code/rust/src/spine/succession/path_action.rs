//! DER-343. Pairing, additive action and phase on finite paths.
//!
//! Lean module mirrored on finite instances: `WitnessedDifference.PathAction`
//! (`lean4/WitnessedDifference/PathAction.lean`): `push`, `pull`, `push_append`,
//! `pairing_invariant`, `pull_difference`, `one_step`, `difference_on_step`, `total_kept`,
//! `unmoved_value_changes`, `action_append`, `additive_is_action`,
//! `action_tells_paths_apart`, `lop_not_a_difference`, `PhaseCarrier.pow_add`,
//! `PhaseCarrier.pow_mod`, `pathPhase_eq_pow_action`, `pathPhase_append`,
//! `phase_of_action_mod`, `phase_kept`, `sign_of_path`, `int_turn_is_sign`,
//! `phase_forgets_action`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements). The path type
//! and `duration` are those of `succession_paths.rs` (TFQ-0550, TFQ-0551).
//!
//! Supplied here as in the Lean module: the step relation, the per-step cost, the carrier
//! of phases and the unit phase. No minimum is stated. Exact integer arithmetic (`i128`,
//! `u64`); every loop is over a stated finite range. A mirror on finite instances, not a
//! proof, and no statement about a sum over paths, a limit or a physical system.

use super::succession_paths::{Path, WeightedGraph};

/// Lean `Relabel`: `map` sends every step of `from` to a step of `to`.
pub fn is_relabel(from: &WeightedGraph, to: &WeightedGraph, map: &[usize]) -> bool {
    map.len() == from.n
        && map.iter().all(|&v| v < to.n)
        && (0..from.n).all(|a| {
            (0..from.n).all(|b| from.weight[a][b].is_none() || to.weight[map[a]][map[b]].is_some())
        })
}

/// Lean `push`: a path goes forward along a relabelling.
pub fn push(map: &[usize], p: &[usize]) -> Path {
    p.iter().map(|&v| map[v]).collect()
}

/// Lean `pull`: the steps of `from` with the per-step value of `to` brought back.
pub fn pull(from: &WeightedGraph, to: &WeightedGraph, map: &[usize]) -> WeightedGraph {
    let mut g = from.clone();
    for a in 0..from.n {
        for b in 0..from.n {
            if g.weight[a][b].is_some() {
                g.weight[a][b] = to.weight[map[a]][map[b]];
            }
        }
    }
    g
}

/// Lean `action`: `duration` read as cost.
pub fn action(g: &WeightedGraph, p: &[usize]) -> Option<i128> {
    g.duration(p)
}

/// Lean `PhaseCarrier`: an associative product with a unit, on a finite or exact carrier.
pub trait PhaseCarrier: Clone + PartialEq + std::fmt::Debug {
    fn one() -> Self;
    fn mul(&self, other: &Self) -> Self;
}

/// The integers under multiplication (Lean `intPhases`).
impl PhaseCarrier for i128 {
    fn one() -> Self {
        1
    }
    fn mul(&self, other: &Self) -> Self {
        self * other
    }
}

/// Gaussian integers `re + im i` under multiplication: a carrier with a fourth root of one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gauss {
    pub re: i128,
    pub im: i128,
}

impl PhaseCarrier for Gauss {
    fn one() -> Self {
        Gauss { re: 1, im: 0 }
    }
    fn mul(&self, o: &Self) -> Self {
        Gauss { re: self.re * o.re - self.im * o.im, im: self.re * o.im + self.im * o.re }
    }
}

/// Turns of `1/N` written as residues: the product is addition modulo `N`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Turn<const N: u64>(pub u64);

impl<const N: u64> PhaseCarrier for Turn<N> {
    fn one() -> Self {
        Turn(0)
    }
    fn mul(&self, o: &Self) -> Self {
        Turn((self.0 + o.0) % N)
    }
}

/// Lean `PhaseCarrier.pow`.
pub fn pow<G: PhaseCarrier>(z: &G, n: u64) -> G {
    (0..n).fold(G::one(), |acc, _| z.mul(&acc))
}

/// Lean `pathPhase`: the product of the step phases, first step outermost. `None` if the
/// sequence is not a path or a cost is negative.
pub fn path_phase<G: PhaseCarrier>(g: &WeightedGraph, z: &G, p: &[usize]) -> Option<G> {
    if p.is_empty() {
        return None;
    }
    let mut steps = Vec::new();
    for w in p.windows(2) {
        steps.push(u64::try_from(g.weight[w[0]][w[1]]?).ok()?);
    }
    Some(steps.iter().rev().fold(G::one(), |acc, &c| pow(z, c).mul(&acc)))
}

#[cfg(test)]
mod tests {
    use super::super::succession_paths::append;
    use super::*;

    /// Every step relation on `0..n` as an edge mask, with the cost of edge `(a, b)` given
    /// by `cost(a, b)`.
    fn graph(n: usize, mask: u32, cost: impl Fn(usize, usize) -> i128) -> WeightedGraph {
        let mut edges = Vec::new();
        for a in 0..n {
            for b in 0..n {
                if mask >> (a * n + b) & 1 == 1 {
                    edges.push((a, b, cost(a, b)));
                }
            }
        }
        WeightedGraph::new(n, &edges)
    }

    fn maps(n: usize, m: usize) -> Vec<Vec<usize>> {
        let mut out = vec![vec![]];
        for _ in 0..n {
            out = out.iter().flat_map(|f| (0..m).map(move |v| [f.clone(), vec![v]].concat())).collect();
        }
        out
    }

    /// Complete graphs on `0..n` with every cost table over `0..=top` (base `top + 1`).
    fn complete_tables(n: usize, top: i128) -> Vec<WeightedGraph> {
        let base = (top + 1) as u64;
        let cells = (n * n) as u32;
        (0..base.pow(cells))
            .map(|code| graph(n, (1u32 << cells) - 1, |a, b| ((code / base.pow((a * n + b) as u32)) % base) as i128))
            .collect()
    }

    const TABLES3: [[i128; 9]; 4] = [
        [0, 1, 2, 3, 4, 5, 6, 7, 8],
        [5, -3, 2, 0, 7, -1, 4, 4, -6],
        [1, 1, 1, 1, 1, 1, 1, 1, 1],
        [0, 1, 0, 0, 0, 1, 1, 0, 0],
    ];

    #[test]
    fn pairing_invariant_all_relations_and_maps() {
        // push_append, pairing_invariant, pull_difference on every step relation on 3 points
        // (512), every map into the complete graph on 3 points (27), four value tables,
        // every path of at most 4 steps.
        let mut checked = 0u64;
        for table in TABLES3 {
            let to = graph(3, 0x1ff, |a, b| table[a * 3 + b]);
            for mask in 0..512u32 {
                let from = graph(3, mask, |_, _| 0);
                for map in maps(3, 3) {
                    assert!(is_relabel(&from, &to, &map));
                    let back = pull(&from, &to, &map);
                    for p in from.paths(4) {
                        assert_eq!(to.duration(&push(&map, &p)), back.duration(&p));
                        checked += 1;
                    }
                }
            }
        }
        assert_eq!(checked, 4 * 27 * path_total());
        // pull of a difference is the difference of the pullback, on the complete graph.
        let complete = graph(3, 0x1ff, |_, _| 0);
        for f in [[0i128, 5, -2], [3, 3, 3], [-7, 1, 4]] {
            for map in maps(3, 3) {
                let pulled = pull(&complete, &complete.with_potential(&f), &map);
                let g: Vec<i128> = map.iter().map(|&v| f[v]).collect();
                assert_eq!(pulled.weight, complete.with_potential(&g).weight);
            }
        }
    }

    /// The number of paths of at most 4 steps summed over all 512 step relations on 3 points,
    /// counted by a rule that does not build the paths: sum of entries of `A^k`, `k = 0..=4`.
    fn path_total() -> u64 {
        let mut total = 0u64;
        for mask in 0..512u32 {
            let a: Vec<Vec<u64>> = (0..3).map(|i| (0..3).map(|j| (mask >> (i * 3 + j) & 1) as u64).collect()).collect();
            let mut power = vec![vec![1u64, 0, 0], vec![0, 1, 0], vec![0, 0, 1]];
            for _ in 0..=4 {
                total += power.iter().flatten().sum::<u64>();
                power = (0..3)
                    .map(|i| (0..3).map(|j| (0..3).map(|k| power[i][k] * a[k][j]).sum()).collect())
                    .collect();
            }
        }
        total
    }

    #[test]
    fn unmoved_value_changes_and_total_kept() {
        // On the complete graph on 2 points, every cost table over 0..=2 (81) and every map
        // (4): when the map keeps every per-step value every path total is kept
        // (total_kept); the Lean fixture (flip, cost 1 on (0, 1) only) changes the total.
        let (mut kept, mut changed) = (0u64, 0u64);
        for g in complete_tables(2, 2) {
            for map in maps(2, 2) {
                let keeps = (0..2).all(|a| (0..2).all(|b| g.weight[map[a]][map[b]] == g.weight[a][b]));
                let same = g.paths(4).iter().all(|p| g.duration(&push(&map, p)) == g.duration(p));
                if keeps {
                    assert!(same);
                    kept += 1;
                } else {
                    // a single step already shows the change
                    assert!(!same);
                    changed += 1;
                }
            }
        }
        // the identity keeps all 81 tables; the flip keeps those with w00 = w11 and
        // w01 = w10 (9); a constant map keeps only constant tables (3 each).
        assert_eq!((kept, changed), (81 + 9 + 3 + 3, 4 * 81 - 96));
        let lop = WeightedGraph::new(2, &[(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]);
        assert_eq!(lop.duration(&[0, 1]), Some(1));
        assert_eq!(lop.duration(&push(&[1, 0], &[0, 1])), Some(0));
    }

    #[test]
    fn action_adds_and_is_fixed_by_its_steps() {
        // action_append on every composable pair of paths of at most 3 steps, every cost
        // table over 0..=2 on the complete graph on 2 points; one_step; and a control:
        // the square of the step count is zero on empty paths and does not add.
        let mut pairs = 0u64;
        for g in complete_tables(2, 2) {
            let paths = g.paths(3);
            for p in &paths {
                for q in &paths {
                    if let Some(pq) = append(p, q) {
                        assert_eq!(action(&g, &pq), Some(action(&g, p).unwrap() + action(&g, q).unwrap()));
                        pairs += 1;
                    }
                }
            }
            for a in 0..2 {
                for b in 0..2 {
                    assert_eq!(action(&g, &[a, b]), g.weight[a][b]);
                }
                assert_eq!(action(&g, &[a]), Some(0));
            }
        }
        // 30 paths of at most 3 steps, 15 ending at each point and 15 starting at each.
        assert_eq!(pairs, 81 * 2 * 15 * 15);
        let squared = |p: &[usize]| ((p.len() - 1) * (p.len() - 1)) as i128;
        assert_eq!(squared(&[0]), 0);
        assert_ne!(squared(&[0, 1, 0]), squared(&[0, 1]) + squared(&[1, 0]));
    }

    #[test]
    fn action_tells_paths_apart() {
        // action_tells_paths_apart, lop_not_a_difference: actions 1 and 2 between the same
        // ends; no potential on 2 points in -8..=8 has these step values.
        let lop = WeightedGraph::new(2, &[(0, 0, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]);
        assert_eq!(action(&lop, &[0, 1]), Some(1));
        assert_eq!(action(&lop, &[0, 1, 0, 1]), Some(2));
        for f0 in -8..=8i128 {
            for f1 in -8..=8i128 {
                assert_ne!(lop.with_potential(&[f0, f1]).weight, lop.weight);
            }
        }
        // an exact cost gives both paths one total
        let exact = lop.with_potential(&[3, -5]);
        assert_eq!(action(&exact, &[0, 1]), action(&exact, &[0, 1, 0, 1]));
    }

    fn phase_laws<G: PhaseCarrier>(z: G, turn: Option<u64>) -> u64 {
        let mut checked = 0u64;
        for g in complete_tables(2, 2) {
            let paths = g.paths(3);
            for p in &paths {
                let s = u64::try_from(action(&g, p).unwrap()).unwrap();
                let ph = path_phase(&g, &z, p).unwrap();
                // pathPhase_eq_pow_action
                assert_eq!(ph, pow(&z, s));
                // phase_of_action_mod, through pow_mod
                if let Some(n) = turn {
                    assert_eq!(ph, pow(&z, s % n));
                }
                for q in &paths {
                    if let Some(pq) = append(p, q) {
                        // pathPhase_append
                        assert_eq!(path_phase(&g, &z, &pq).unwrap(), ph.mul(&path_phase(&g, &z, q).unwrap()));
                        checked += 1;
                    }
                }
            }
        }
        checked
    }

    #[test]
    fn phase_is_the_unit_phase_to_the_action() {
        let expected = 81 * 2 * 15 * 15;
        assert_eq!(phase_laws(-1i128, Some(2)), expected);
        assert_eq!(phase_laws(1i128, Some(1)), expected);
        assert_eq!(phase_laws(3i128, None), expected);
        assert_eq!(phase_laws(Gauss { re: 0, im: 1 }, Some(4)), expected);
        assert_eq!(phase_laws(Gauss { re: 1, im: 2 }, None), expected);
        assert_eq!(phase_laws(Turn::<3>(1), Some(3)), expected);
        assert_eq!(phase_laws(Turn::<12>(1), Some(12)), expected);
        assert_eq!(phase_laws(Turn::<12>(5), Some(12)), expected);
        // pow_add on a grid
        for m in 0..12u64 {
            for n in 0..12u64 {
                assert_eq!(pow(&Turn::<12>(7), m + n), pow(&Turn::<12>(7), m).mul(&pow(&Turn::<12>(7), n)));
                assert_eq!(pow(&3i128, m + n), pow(&3i128, m) * pow(&3i128, n));
            }
        }
    }

    #[test]
    fn sign_and_the_integers() {
        // sign_of_path: parity of the action; phase_kept under the flip on a flip-invariant
        // table; int_turn_is_sign on z in -40..=40, n in 1..=12; phase_forgets_action.
        for g in complete_tables(2, 2) {
            let invariant = g.weight[0][0] == g.weight[1][1] && g.weight[0][1] == g.weight[1][0];
            for p in g.paths(4) {
                let s = action(&g, &p).unwrap();
                assert_eq!(path_phase(&g, &-1i128, &p), Some(if s % 2 == 0 { 1 } else { -1 }));
                if invariant {
                    assert_eq!(path_phase(&g, &-1i128, &push(&[1, 0], &p)), path_phase(&g, &-1i128, &p));
                }
            }
        }
        let mut with_turn = Vec::new();
        for z in -40..=40i128 {
            for n in 1..=12u64 {
                if pow(&z, n) == 1 && !with_turn.contains(&z) {
                    with_turn.push(z);
                }
            }
        }
        assert_eq!(with_turn, vec![-1, 1]);
        assert_eq!(pow(&-1i128, 0), pow(&-1i128, 2));
        // outside the integers a fourth root exists: the carrier is an input
        assert_eq!(pow(&Gauss { re: 0, im: 1 }, 4), Gauss::one());
        assert_ne!(pow(&Gauss { re: 0, im: 1 }, 2), Gauss::one());
    }
}
