//! TFQ-0550 (PGW-WDP-SUCCESSION-STRICT-ORDER) and TFQ-0551
//! (PGW-WDP-DURATION-EXACTNESS-PERIOD-WITNESS).
//!
//! Lean module mirrored on finite instances: `fm/lean/WitnessedDifference/Succession.lean`
//! (`append_assoc`, `duration_append`, `duration_potential`,
//! `exact_duration_path_independent`, `constitutiveOrder_trans`,
//! `constitutiveOrder_irrefl_of_m3`, `immediateSuccession_irrefl_of_m3`,
//! `immediateSuccession_asymm_of_m3`, `chain_beta_succeeds_alpha`,
//! `chain_gamma_succeeds_beta`, `chain_gamma_does_not_immediately_succeed_alpha`,
//! `immediateSuccession_not_transitive_witness`, `chain_k11_rank_strictly_increases`,
//! `chainPacket_m3`, `chain_alpha_constitutively_precedes_gamma`,
//! `chain_constitutive_order_separates_immediate_succession`).
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! The edge relation and the edge weights are declared data; durations are integers
//! (`i128`, the Lean statement is over any additive commutative group). No clock or
//! continuum reading is made. A mirror on finite instances, not a proof.

/// A finite path as its vertex sequence; `[v]` is the empty path at `v`.
pub type Path = Vec<usize>;

/// A declared edge relation on `0..n` with an integer weight on each edge.
#[derive(Clone, Debug)]
pub struct WeightedGraph {
    pub n: usize,
    /// `weight[a][b] = Some(w)` exactly when `Next a b`.
    pub weight: Vec<Vec<Option<i128>>>,
}

impl WeightedGraph {
    /// A graph from `(a, b, weight)` triples.
    pub fn new(n: usize, edges: &[(usize, usize, i128)]) -> Self {
        let mut weight = vec![vec![None; n]; n];
        for &(a, b, w) in edges {
            weight[a][b] = Some(w);
        }
        WeightedGraph { n, weight }
    }

    /// The same edges with `potentialWeight potential`: `potential b - potential a`.
    pub fn with_potential(&self, potential: &[i128]) -> Self {
        let mut g = self.clone();
        for a in 0..self.n {
            for b in 0..self.n {
                if g.weight[a][b].is_some() {
                    g.weight[a][b] = Some(potential[b] - potential[a]);
                }
            }
        }
        g
    }

    /// Whether a vertex sequence is a `FinitePath` of this graph.
    pub fn is_path(&self, p: &[usize]) -> bool {
        !p.is_empty() && p.windows(2).all(|w| self.weight[w[0]][w[1]].is_some())
    }

    /// `duration weight path`; `None` if the sequence is not a path.
    pub fn duration(&self, p: &[usize]) -> Option<i128> {
        if p.is_empty() {
            return None;
        }
        p.windows(2).try_fold(0i128, |acc, w| Some(acc + self.weight[w[0]][w[1]]?))
    }

    /// All paths with at most `max_edges` edges.
    pub fn paths(&self, max_edges: usize) -> Vec<Path> {
        let mut out: Vec<Path> = (0..self.n).map(|v| vec![v]).collect();
        let mut frontier = out.clone();
        for _ in 0..max_edges {
            let mut next = Vec::new();
            for p in &frontier {
                let last = *p.last().unwrap();
                for b in 0..self.n {
                    if self.weight[last][b].is_some() {
                        let mut q = p.clone();
                        q.push(b);
                        next.push(q);
                    }
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }
}

/// `FinitePath.append`; `None` unless the first path ends where the second starts.
pub fn append(first: &[usize], second: &[usize]) -> Option<Path> {
    if first.last()? != second.first()? {
        return None;
    }
    Some(first.iter().chain(&second[1..]).copied().collect())
}

/// An `IncidencePacket` on `0..n`: the declared immediate relation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncidencePacket {
    pub immediate: Vec<Vec<bool>>,
}

impl IncidencePacket {
    /// A packet from an edge list.
    pub fn new(n: usize, edges: &[(usize, usize)]) -> Self {
        let mut immediate = vec![vec![false; n]; n];
        for &(a, b) in edges {
            immediate[a][b] = true;
        }
        IncidencePacket { immediate }
    }

    /// `ConstitutiveOrder`: some `K11Witness` exists, the transitive closure of `immediate`.
    pub fn constitutive_order(&self) -> Vec<Vec<bool>> {
        let n = self.immediate.len();
        let mut r = self.immediate.clone();
        for k in 0..n {
            for i in 0..n {
                for j in 0..n {
                    if r[i][k] && r[k][j] {
                        r[i][j] = true;
                    }
                }
            }
        }
        r
    }

    /// `M3`: no immediate self-edge and no closed `K11Witness`.
    pub fn m3(&self) -> bool {
        let c = self.constitutive_order();
        (0..self.immediate.len()).all(|a| !self.immediate[a][a] && !c[a][a])
    }

    /// Whether `reg_rec` is a `RecurrenceSignature`: grounded in `immediate`.
    pub fn grounded(&self, reg_rec: &[Vec<bool>]) -> bool {
        let n = self.immediate.len();
        (0..n).all(|a| (0..n).all(|b| !reg_rec[a][b] || self.immediate[a][b]))
    }
}

/// `ImmediateSuccession P Sigma b a := Sigma.regRec a b` (note the argument order).
pub fn immediate_succession(reg_rec: &[Vec<bool>], b: usize, a: usize) -> bool {
    reg_rec[a][b]
}

/// The `Chain3` fixture: `alpha = 0`, `beta = 1`, `gamma = 2`, rank is the index.
pub fn chain_packet() -> IncidencePacket {
    IncidencePacket::new(3, &[(0, 1), (1, 2)])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> WeightedGraph {
        // Two routes 0 -> 3 with different declared weights, and a cycle 3 -> 4 -> 3.
        WeightedGraph::new(5, &[(0, 1, 2), (1, 3, 5), (0, 2, 4), (2, 3, 1), (3, 4, 7), (4, 3, -3)])
    }

    #[test]
    fn append_is_associative_and_duration_is_additive() {
        let g = fixture();
        let ps = g.paths(3);
        assert!(ps.iter().all(|p| g.is_path(p)));
        let mut triples = 0;
        for a in &ps {
            for b in &ps {
                let Some(ab) = append(a, b) else { continue };
                // duration_append
                assert_eq!(g.duration(&ab), Some(g.duration(a).unwrap() + g.duration(b).unwrap()));
                for c in ps.iter().filter(|c| c.len() <= 3) {
                    let Some(bc) = append(b, c) else { continue };
                    // append_assoc
                    assert_eq!(append(&ab, c), append(a, &bc));
                    triples += 1;
                }
            }
        }
        assert!(triples > 100);
        assert_eq!(g.duration(&[0, 1, 3]), Some(7));
        assert_eq!(g.duration(&[0, 2, 3]), Some(5));
        assert_eq!(g.duration(&[0, 3]), None);
    }

    #[test]
    fn exact_duration_is_path_independent() {
        let g = fixture();
        // Declared weights depend on the route: 7 against 5.
        assert_ne!(g.duration(&[0, 1, 3]), g.duration(&[0, 2, 3]));
        for potential in [[0i128, 3, -1, 10, 4], [5, 5, 5, 5, 5], [-7, 2, 9, 0, 1]] {
            let e = g.with_potential(&potential);
            for p in e.paths(5) {
                // duration_potential
                assert_eq!(e.duration(&p), Some(potential[*p.last().unwrap()] - potential[p[0]]));
            }
            // exact_duration_path_independent, including round the cycle 3 -> 4 -> 3.
            assert_eq!(e.duration(&[0, 1, 3]), e.duration(&[0, 2, 3]));
            assert_eq!(e.duration(&[3, 4, 3]), Some(0));
            assert_eq!(e.duration(&[0, 1, 3, 4, 3]), e.duration(&[0, 2, 3]));
        }
        // The declared cycle weight 7 - 3 = 4 is not zero: those weights are not exact.
        assert_eq!(g.duration(&[3, 4, 3]), Some(4));
    }

    #[test]
    fn chain3_fixture() {
        let p = chain_packet();
        let sigma = p.immediate.clone();
        assert!(p.grounded(&sigma));
        // chain_beta_succeeds_alpha, chain_gamma_succeeds_beta
        assert!(immediate_succession(&sigma, 1, 0));
        assert!(immediate_succession(&sigma, 2, 1));
        // chain_gamma_does_not_immediately_succeed_alpha: succession is not transitive
        assert!(!immediate_succession(&sigma, 2, 0));
        // chainPacket_m3 and chain_k11_rank_strictly_increases
        assert!(p.m3());
        let c = p.constitutive_order();
        for a in 0..3 {
            for b in 0..3 {
                assert_eq!(c[a][b], a < b);
            }
        }
        // chain_alpha_constitutively_precedes_gamma
        assert!(c[0][2]);
    }

    #[test]
    fn m3_gives_strict_order_and_asymmetric_succession_on_all_three_point_packets() {
        let mut m3_count = 0;
        for mask in 0u32..512 {
            let edges: Vec<(usize, usize)> =
                (0..9).filter(|i| mask >> i & 1 == 1).map(|i| (i / 3, i % 3)).collect();
            let p = IncidencePacket::new(3, &edges);
            let c = p.constitutive_order();
            // constitutiveOrder_trans, with no hypothesis
            for a in 0..3 {
                for b in 0..3 {
                    for d in 0..3 {
                        assert!(!(c[a][b] && c[b][d]) || c[a][d]);
                    }
                }
            }
            if !p.m3() {
                continue;
            }
            m3_count += 1;
            // constitutiveOrder_irrefl_of_m3
            assert!((0..3).all(|a| !c[a][a]));
            // every grounded signature: irreflexive and asymmetric immediate succession
            for sub in 0u32..512 {
                if sub & !mask != 0 {
                    continue;
                }
                let sigma = IncidencePacket::new(
                    3,
                    &(0..9).filter(|i| sub >> i & 1 == 1).map(|i| (i / 3, i % 3)).collect::<Vec<_>>(),
                )
                .immediate;
                assert!(p.grounded(&sigma));
                for a in 0..3 {
                    assert!(!immediate_succession(&sigma, a, a));
                    for b in 0..3 {
                        assert!(!(immediate_succession(&sigma, b, a) && immediate_succession(&sigma, a, b)));
                    }
                }
            }
        }
        // The M3 packets on three points are the acyclic digraphs: 25.
        assert_eq!(m3_count, 25);
    }
}
