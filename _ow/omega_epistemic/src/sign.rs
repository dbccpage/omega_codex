//! Signed graphs over GF(2).
//!
//! A vertex gauge sends each edge sign `s_uv` to `s_uv XOR g_u XOR g_v`.
//! The parity of every closed walk is unchanged. `gauge_invariance` checks
//! that fact by enumerating every gauge on graphs of at most 10 vertices.
//!
//! `block_spin` forgets edges whose endpoints share a block. A pair of
//! blocks contributes one coarse sign when every crossing edge carries that
//! sign. Mixed crossing signs erase each protected cycle. A cycle whose
//! block image has fewer than three hops is erased when its parity is odd,
//! and preserved when its parity is already even.
//!
//! `gauge_orbits` counts orbits of the `2^m` edge signings under the `2^n`
//! vertex gauges. The returned count is the number of canonical signings,
//! and only when Burnside's count agrees. Graphs with more than 6 vertices
//! or more than 12 edges return [`OrbitCount::Refused`]. A missing edge is
//! [`SignError::MissingEdge`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

const GAUGE_VERTEX_FENCE: usize = 10;
const ORBIT_VERTEX_FENCE: usize = 6;
const ORBIT_EDGE_FENCE: usize = 12;
const BIT_VERTEX_FENCE: usize = 63;

/// Undirected graph with an edge sign in `{0, 1}`.
///
/// Edges are stored with `u < v` in lexicographic order. Construction
/// rejects self-loops, duplicate pairs, signs outside `{0, 1}`, and graphs
/// too large for a `u64` vertex mask.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedGraph {
    n: usize,
    edges: Vec<(usize, usize, u8)>,
    index: BTreeMap<(usize, usize), u8>,
}

/// Construction and walk errors. None of these is reported as parity 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignError {
    VertexOutOfRange { vertex: usize, n: usize },
    SelfLoop { vertex: usize },
    BadSign { sign: u8 },
    DuplicateEdge { u: usize, v: usize },
    MissingEdge { u: usize, v: usize },
    WalkTooShort { steps: usize },
    BlockLabelLength { got: usize, n: usize },
    GaugeLength { got: usize, n: usize },
    TooLargeForBits { n: usize },
}

impl fmt::Display for SignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SignError::VertexOutOfRange { vertex, n } => {
                write!(f, "vertex {vertex} is outside 0..{n}")
            }
            SignError::SelfLoop { vertex } => write!(f, "self-loop at vertex {vertex}"),
            SignError::BadSign { sign } => write!(f, "sign {sign} is outside {{0, 1}}"),
            SignError::DuplicateEdge { u, v } => write!(f, "duplicate edge {u}-{v}"),
            SignError::MissingEdge { u, v } => write!(f, "missing edge {u}-{v}"),
            SignError::WalkTooShort { steps } => {
                write!(f, "closed walk has {steps} steps; a cycle check needs at least 3")
            }
            SignError::BlockLabelLength { got, n } => {
                write!(f, "block labels have length {got}; the graph has {n} vertices")
            }
            SignError::GaugeLength { got, n } => {
                write!(f, "gauge has length {got}; the graph has {n} vertices")
            }
            SignError::TooLargeForBits { n } => {
                write!(f, "graph has {n} vertices; vertex masks stop at {BIT_VERTEX_FENCE}")
            }
        }
    }
}

/// Exhaustive gauge check of one closed walk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GaugeCheck {
    /// `parity` was unchanged for every gauge in a complete enumeration of `gauges` masks.
    Invariant { parity: u8, gauges: u64 },
    /// One mask changed the parity. This is a failed check, not a count.
    Varies { parity: u8, gauge: u64, image_parity: u8 },
    /// The graph is past the enumeration fence. No partial count is returned.
    Refused { reason: &'static str },
}

/// Image of one protected cycle under a block-spin map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockSpin {
    /// Fine and coarse parities agree, including the even cycle that has no coarse image.
    Preserved { fine_parity: u8, coarse_parity: u8 },
    /// The coarse step dropped the protected parity. No replacement sign is chosen.
    Erased { fine_parity: u8, reason: &'static str },
}

/// Orbits of all edge signings under vertex gauge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OrbitCount {
    /// Enumeration and Burnside agreed. `group_order` is `2^n`.
    Counted { orbits: u64, group_order: u64 },
    /// The request is outside the fence, or the two counts disagreed.
    Refused { reason: &'static str },
}

impl SignedGraph {
    /// Build a signed graph on `n` vertices.
    ///
    /// Each triple is `(u, v, sign)` with `sign` in `{0, 1}`. Endpoint order
    /// does not matter. A repeated pair is [`SignError::DuplicateEdge`].
    pub fn try_new(n: usize, edges: &[(usize, usize, u8)]) -> Result<Self, SignError> {
        if n > BIT_VERTEX_FENCE {
            return Err(SignError::TooLargeForBits { n });
        }
        let mut index = BTreeMap::new();
        for &(u, v, sign) in edges {
            if u >= n {
                return Err(SignError::VertexOutOfRange { vertex: u, n });
            }
            if v >= n {
                return Err(SignError::VertexOutOfRange { vertex: v, n });
            }
            if u == v {
                return Err(SignError::SelfLoop { vertex: u });
            }
            if sign > 1 {
                return Err(SignError::BadSign { sign });
            }
            let key = if u < v { (u, v) } else { (v, u) };
            if index.insert(key, sign).is_some() {
                return Err(SignError::DuplicateEdge { u: key.0, v: key.1 });
            }
        }
        let edges = index.iter().map(|(&(u, v), &sign)| (u, v, sign)).collect();
        Ok(SignedGraph { n, edges, index })
    }

    pub fn vertex_count(&self) -> usize {
        self.n
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Signs in lexicographic edge order.
    pub fn edge_signs(&self) -> Vec<u8> {
        self.edges.iter().map(|&(_, _, sign)| sign).collect()
    }

    /// Replace each stored sign `s_uv` by `s_uv XOR g_u XOR g_v`.
    pub fn signs_under_gauge(&self, gauge: &[u8]) -> Result<Vec<u8>, SignError> {
        if gauge.len() != self.n {
            return Err(SignError::GaugeLength { got: gauge.len(), n: self.n });
        }
        for &bit in gauge {
            if bit > 1 {
                return Err(SignError::BadSign { sign: bit });
            }
        }
        let mut out = Vec::with_capacity(self.edges.len());
        for &(u, v, sign) in &self.edges {
            out.push(sign ^ gauge[u] ^ gauge[v]);
        }
        Ok(out)
    }

    /// Parity of the closed walk. A list that does not repeat its start is closed by the return edge.
    pub fn cycle_parity(&self, cycle: &[usize]) -> Result<u8, SignError> {
        let steps = self.closed_steps(cycle)?;
        let mut parity = 0u8;
        for (u, v) in steps {
            parity ^= self.sign(u, v)?;
        }
        Ok(parity)
    }

    /// Enumerate every vertex gauge and compare cycle parities.
    pub fn gauge_invariance(&self, cycle: &[usize]) -> Result<GaugeCheck, SignError> {
        let parity = self.cycle_parity(cycle)?;
        if self.n > GAUGE_VERTEX_FENCE {
            return Ok(GaugeCheck::Refused {
                reason: "gauge enumeration refuses graphs with more than 10 vertices",
            });
        }
        let gauges = 1u64 << self.n;
        for gauge in 0..gauges {
            let image = self.parity_under_gauge(cycle, gauge)?;
            if image != parity {
                return Ok(GaugeCheck::Varies {
                    parity,
                    gauge,
                    image_parity: image,
                });
            }
        }
        Ok(GaugeCheck::Invariant { parity, gauges })
    }

    /// Project `cycles` along `block_of`.
    ///
    /// `block_of[v]` is the block of vertex `v`. Internal edges are forgotten.
    /// A block pair that carries both signs erases every cycle and chooses no
    /// replacement sign.
    pub fn block_spin(&self, block_of: &[usize], cycles: &[&[usize]]) -> Result<Vec<BlockSpin>, SignError> {
        if block_of.len() != self.n {
            return Err(SignError::BlockLabelLength { got: block_of.len(), n: self.n });
        }
        let mut crossing: BTreeMap<(usize, usize), u8> = BTreeMap::new();
        let mut disagree = false;
        for &(u, v, sign) in &self.edges {
            let left = block_of[u];
            let right = block_of[v];
            if left == right {
                continue;
            }
            let key = ordered_pair(left, right);
            match crossing.get(&key) {
                None => {
                    crossing.insert(key, sign);
                }
                Some(&previous) if previous != sign => {
                    disagree = true;
                }
                Some(_) => {}
            }
        }
        let mut out = Vec::with_capacity(cycles.len());
        for cycle in cycles {
            let fine_parity = self.cycle_parity(cycle)?;
            if disagree {
                out.push(BlockSpin::Erased {
                    fine_parity,
                    reason: "crossing signs disagree",
                });
                continue;
            }
            let mut hops: Vec<(usize, usize)> = Vec::new();
            for (u, v) in self.closed_steps(cycle)? {
                let left = block_of[u];
                let right = block_of[v];
                if left != right {
                    hops.push((left, right));
                }
            }
            if hops.len() < 3 {
                if fine_parity == 0 {
                    out.push(BlockSpin::Preserved { fine_parity: 0, coarse_parity: 0 });
                } else {
                    out.push(BlockSpin::Erased {
                        fine_parity,
                        reason: "cycle has no coarse image",
                    });
                }
                continue;
            }
            let mut coarse_parity = 0u8;
            let mut absent = false;
            for (left, right) in hops {
                match crossing.get(&ordered_pair(left, right)) {
                    Some(&sign) => coarse_parity ^= sign,
                    None => {
                        absent = true;
                        break;
                    }
                }
            }
            if absent {
                out.push(BlockSpin::Erased {
                    fine_parity,
                    reason: "crossing sign absent",
                });
            } else if coarse_parity == fine_parity {
                out.push(BlockSpin::Preserved { fine_parity, coarse_parity });
            } else {
                out.push(BlockSpin::Erased {
                    fine_parity,
                    reason: "coarse parity differs from fine parity",
                });
            }
        }
        Ok(out)
    }

    /// Count gauge orbits of every edge signing.
    ///
    /// The function returns [`OrbitCount::Counted`] only inside the fence
    /// `n <= 6`, `m <= 12`, and only when the canonical-representative count
    /// equals the Burnside count. A refusal carries no numeric stand-in.
    pub fn gauge_orbits(&self) -> OrbitCount {
        let n = self.n;
        let m = self.edges.len();
        if n > ORBIT_VERTEX_FENCE {
            return OrbitCount::Refused {
                reason: "orbit enumeration refuses graphs with more than 6 vertices",
            };
        }
        if m > ORBIT_EDGE_FENCE {
            return OrbitCount::Refused {
                reason: "orbit enumeration refuses graphs with more than 12 edges",
            };
        }
        let group_order = 1u64 << n;
        let signing_count = 1u64 << m;
        let mut canonical = BTreeSet::new();
        for signing in 0..signing_count {
            let mut best = u64::MAX;
            for gauge in 0..group_order {
                let image = self.apply_gauge(signing, gauge);
                if image < best {
                    best = image;
                }
            }
            canonical.insert(best);
        }
        let enumerated = canonical.len() as u64;
        let mut fixed_sum: u64 = 0;
        for gauge in 0..group_order {
            if self.fixes_every_signing(gauge) {
                fixed_sum += signing_count;
            }
        }
        if group_order == 0 || fixed_sum % group_order != 0 {
            return OrbitCount::Refused {
                reason: "Burnside sum is not divisible by the group order",
            };
        }
        let burnside = fixed_sum / group_order;
        if burnside != enumerated {
            return OrbitCount::Refused {
                reason: "Burnside count and explicit enumeration disagree",
            };
        }
        OrbitCount::Counted { orbits: enumerated, group_order }
    }

    fn sign(&self, u: usize, v: usize) -> Result<u8, SignError> {
        if u >= self.n {
            return Err(SignError::VertexOutOfRange { vertex: u, n: self.n });
        }
        if v >= self.n {
            return Err(SignError::VertexOutOfRange { vertex: v, n: self.n });
        }
        if u == v {
            return Err(SignError::SelfLoop { vertex: u });
        }
        let key = ordered_pair(u, v);
        self.index.get(&key).copied().ok_or(SignError::MissingEdge { u: key.0, v: key.1 })
    }

    fn closed_steps(&self, cycle: &[usize]) -> Result<Vec<(usize, usize)>, SignError> {
        if cycle.is_empty() {
            return Err(SignError::WalkTooShort { steps: 0 });
        }
        for &vertex in cycle {
            if vertex >= self.n {
                return Err(SignError::VertexOutOfRange { vertex, n: self.n });
            }
        }
        let mut vertices = cycle.to_vec();
        if vertices.len() == 1 || vertices.first() != vertices.last() {
            vertices.push(vertices[0]);
        }
        let steps = vertices.len() - 1;
        if steps < 3 {
            return Err(SignError::WalkTooShort { steps });
        }
        Ok(vertices.windows(2).map(|pair| (pair[0], pair[1])).collect())
    }

    fn parity_under_gauge(&self, cycle: &[usize], gauge: u64) -> Result<u8, SignError> {
        let mut parity = 0u8;
        for (u, v) in self.closed_steps(cycle)? {
            let sign = self.sign(u, v)?;
            let flip = (((gauge >> u) ^ (gauge >> v)) & 1) as u8;
            parity ^= sign ^ flip;
        }
        Ok(parity)
    }

    fn apply_gauge(&self, signing: u64, gauge: u64) -> u64 {
        let mut image = signing;
        for (index, &(u, v, _)) in self.edges.iter().enumerate() {
            let flip = ((gauge >> u) ^ (gauge >> v)) & 1;
            if flip == 1 {
                image ^= 1u64 << index;
            }
        }
        image
    }

    fn fixes_every_signing(&self, gauge: u64) -> bool {
        self.edges.iter().all(|&(u, v, _)| ((gauge >> u) ^ (gauge >> v)) & 1 == 0)
    }
}

fn ordered_pair(u: usize, v: usize) -> (usize, usize) {
    if u < v { (u, v) } else { (v, u) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn triangle() -> SignedGraph {
        SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).unwrap()
    }

    #[test]
    fn gauge_preserves_frustrated_triangle() {
        let graph = triangle();
        assert_eq!(
            graph.gauge_invariance(&[0, 1, 2]).unwrap(),
            GaugeCheck::Invariant { parity: 1, gauges: 8 }
        );
    }

    #[test]
    fn gauge_hand_check_keeps_triangle_parity() {
        let graph = triangle();
        let signs = graph.signs_under_gauge(&[1, 0, 0]).unwrap();
        assert_eq!(signs, vec![0, 0, 1]);
        assert_eq!(signs.iter().fold(0u8, |acc, sign| acc ^ sign), 1);
    }

    #[test]
    fn gauge_preserves_even_four_cycle() {
        let graph = SignedGraph::try_new(
            4,
            &[(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)],
        )
        .unwrap();
        assert_eq!(
            graph.gauge_invariance(&[0, 1, 2, 3]).unwrap(),
            GaugeCheck::Invariant { parity: 0, gauges: 16 }
        );
    }

    #[test]
    fn gauge_enumeration_past_ten_vertices_is_refused() {
        let graph = SignedGraph::try_new(11, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).unwrap();
        assert_eq!(
            graph.gauge_invariance(&[0, 1, 2]).unwrap(),
            GaugeCheck::Refused {
                reason: "gauge enumeration refuses graphs with more than 10 vertices",
            }
        );
    }

    #[test]
    fn block_spin_merge_erases_odd_cycle() {
        let graph = triangle();
        assert_eq!(
            graph.block_spin(&[0, 0, 1], &[&[0, 1, 2]]).unwrap(),
            vec![BlockSpin::Erased {
                fine_parity: 1,
                reason: "cycle has no coarse image",
            }]
        );
    }

    #[test]
    fn block_spin_identity_blocks_preserve() {
        let graph = triangle();
        assert_eq!(
            graph.block_spin(&[0, 1, 2], &[&[0, 1, 2]]).unwrap(),
            vec![BlockSpin::Preserved { fine_parity: 1, coarse_parity: 1 }]
        );
    }

    #[test]
    fn disagreeing_crossing_signs_are_erased() {
        let graph = SignedGraph::try_new(3, &[(0, 1, 0), (0, 2, 0), (1, 2, 1)]).unwrap();
        assert_eq!(
            graph.block_spin(&[0, 0, 1], &[&[0, 1, 2]]).unwrap(),
            vec![BlockSpin::Erased {
                fine_parity: 1,
                reason: "crossing signs disagree",
            }]
        );
    }

    #[test]
    fn forgotten_internal_edge_changes_coarse_parity() {
        let graph = SignedGraph::try_new(
            5,
            &[(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, 1)],
        )
        .unwrap();
        assert_eq!(graph.cycle_parity(&[0, 1, 2, 3, 4]).unwrap(), 1);
        assert_eq!(
            graph.block_spin(&[0, 0, 1, 2, 3], &[&[0, 1, 2, 3, 4]]).unwrap(),
            vec![BlockSpin::Erased {
                fine_parity: 1,
                reason: "coarse parity differs from fine parity",
            }]
        );
    }

    #[test]
    fn even_cycle_with_no_coarse_image_stays_preserved() {
        let graph = SignedGraph::try_new(
            4,
            &[(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1)],
        )
        .unwrap();
        assert_eq!(
            graph.block_spin(&[0, 0, 1, 1], &[&[0, 1, 2, 3]]).unwrap(),
            vec![BlockSpin::Preserved { fine_parity: 0, coarse_parity: 0 }]
        );
    }

    #[test]
    fn triangle_orbit_count_is_two() {
        assert_eq!(
            triangle().gauge_orbits(),
            OrbitCount::Counted { orbits: 2, group_order: 8 }
        );
    }

    #[test]
    fn empty_edge_set_has_one_orbit() {
        let graph = SignedGraph::try_new(3, &[]).unwrap();
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Counted { orbits: 1, group_order: 8 }
        );
    }

    #[test]
    fn one_edge_has_one_orbit() {
        let graph = SignedGraph::try_new(2, &[(0, 1, 1)]).unwrap();
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Counted { orbits: 1, group_order: 4 }
        );
    }

    #[test]
    fn two_disjoint_edges_form_one_orbit() {
        let graph = SignedGraph::try_new(4, &[(0, 1, 1), (2, 3, 0)]).unwrap();
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Counted { orbits: 1, group_order: 16 }
        );
    }

    #[test]
    fn isolated_vertex_keeps_the_triangle_orbit_count() {
        let graph = SignedGraph::try_new(4, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]).unwrap();
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Counted { orbits: 2, group_order: 16 }
        );
    }

    #[test]
    fn orbit_request_above_vertex_fence_is_refused() {
        let graph = SignedGraph::try_new(7, &[]).unwrap();
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Refused {
                reason: "orbit enumeration refuses graphs with more than 6 vertices",
            }
        );
    }

    #[test]
    fn orbit_request_above_edge_fence_is_refused() {
        let mut edges = Vec::new();
        for u in 0..6 {
            for v in (u + 1)..6 {
                edges.push((u, v, 1u8));
                if edges.len() == 13 {
                    break;
                }
            }
            if edges.len() == 13 {
                break;
            }
        }
        let graph = SignedGraph::try_new(6, &edges).unwrap();
        assert_eq!(graph.edge_count(), 13);
        assert_eq!(
            graph.gauge_orbits(),
            OrbitCount::Refused {
                reason: "orbit enumeration refuses graphs with more than 12 edges",
            }
        );
    }

    #[test]
    fn missing_edge_is_an_error() {
        let graph = SignedGraph::try_new(3, &[(0, 1, 1)]).unwrap();
        assert_eq!(
            graph.cycle_parity(&[0, 1, 2]),
            Err(SignError::MissingEdge { u: 1, v: 2 })
        );
    }

    #[test]
    fn duplicate_edge_is_an_error() {
        assert_eq!(
            SignedGraph::try_new(2, &[(0, 1, 1), (1, 0, 0)]),
            Err(SignError::DuplicateEdge { u: 0, v: 1 })
        );
    }

    #[test]
    fn self_loop_is_an_error() {
        assert_eq!(
            SignedGraph::try_new(1, &[(0, 0, 1)]),
            Err(SignError::SelfLoop { vertex: 0 })
        );
    }

    #[test]
    fn short_walk_is_an_error() {
        let graph = triangle();
        assert_eq!(
            graph.cycle_parity(&[0, 1]),
            Err(SignError::WalkTooShort { steps: 2 })
        );
    }
}
