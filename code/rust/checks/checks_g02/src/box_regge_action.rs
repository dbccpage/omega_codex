//! Finite mirror of DER-12700 (`WitnessedDifference.BoxReggeAction`): a Regge action on
//! complexes of box cells and its exact Euler–Lagrange step.
//!
//! The Lean module states the step for an abstract hinge table and checks one complex (the
//! boundary of the four-cube). This module builds complexes from their cells: each cell is a
//! box given by its corner vertices, hinges are the edges with the number of cells around
//! them, and zones are computed (not supplied) as the classes of edges tied together by being
//! parallel in a common cell. Integers only; every operation is checked.

use std::collections::BTreeMap;

/// A vertex: integer coordinates (with a period applied when the complex is periodic).
pub type Vertex = Vec<i64>;

/// An edge: its two ends, sorted.
pub type Edge = (Vertex, Vertex);

/// A cell: a box given by its base corner and the axes it spans (three of them).
#[derive(Clone, Debug)]
pub struct Cell {
    pub base: Vertex,
    pub axes: [usize; 3],
}

/// A complex of box cells in `dim` coordinates; `period` wraps coordinates when given.
#[derive(Clone, Debug)]
pub struct Complex {
    pub dim: usize,
    pub period: Option<i64>,
    pub cells: Vec<Cell>,
}

/// A hinge: number of cells around the edge and the zone of its length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hinge {
    pub cells: i64,
    pub zone: usize,
}

fn wrap(c: &Complex, v: Vertex) -> Vertex {
    match c.period {
        Some(p) => v.into_iter().map(|x| x.rem_euclid(p)).collect(),
        None => v,
    }
}

fn shifted(base: &Vertex, bits: &[(usize, i64)]) -> Vertex {
    let mut v = base.clone();
    for &(a, d) in bits {
        v[a] += d;
    }
    v
}

fn edge(c: &Complex, a: Vertex, b: Vertex) -> Edge {
    let (a, b) = (wrap(c, a), wrap(c, b));
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

/// The 12 edges of a cell, grouped in 3 parallel classes of 4.
pub fn cell_edges(c: &Complex, cell: &Cell) -> [[Edge; 4]; 3] {
    let mk = |k: usize| -> [Edge; 4] {
        let along = cell.axes[k];
        let others: Vec<usize> = (0..3).filter(|&j| j != k).map(|j| cell.axes[j]).collect();
        let mut out: Vec<Edge> = Vec::new();
        for s in 0..2 {
            for t in 0..2 {
                let start = shifted(&cell.base, &[(others[0], s), (others[1], t)]);
                let end = shifted(&start, &[(along, 1)]);
                out.push(edge(c, start, end));
            }
        }
        [out[0].clone(), out[1].clone(), out[2].clone(), out[3].clone()]
    };
    [mk(0), mk(1), mk(2)]
}

struct Dsu(Vec<usize>);
impl Dsu {
    fn find(&mut self, x: usize) -> usize {
        let p = self.0[x];
        if p == x {
            x
        } else {
            let r = self.find(p);
            self.0[x] = r;
            r
        }
    }
    fn union(&mut self, a: usize, b: usize) {
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.0[ra] = rb;
        }
    }
}

/// Hinges of a complex: for every edge, how many cells contain it, and its zone (classes of
/// edges tied by being parallel in a common cell, numbered from 0 in edge order).
pub fn hinges(c: &Complex) -> Vec<Hinge> {
    let mut index: BTreeMap<Edge, usize> = BTreeMap::new();
    let mut count: Vec<i64> = Vec::new();
    let mut ties: Vec<[usize; 4]> = Vec::new();
    for cell in &c.cells {
        for class in cell_edges(c, cell) {
            let mut ids = [0usize; 4];
            for (k, e) in class.into_iter().enumerate() {
                let n = index.len();
                let id = *index.entry(e).or_insert(n);
                if id == count.len() {
                    count.push(0);
                }
                count[id] += 1;
                ids[k] = id;
            }
            ties.push(ids);
        }
    }
    let mut dsu = Dsu((0..count.len()).collect());
    for t in &ties {
        for k in 1..4 {
            dsu.union(t[0], t[k]);
        }
    }
    let mut zone_of_root: BTreeMap<usize, usize> = BTreeMap::new();
    let mut out = Vec::with_capacity(count.len());
    for id in 0..count.len() {
        let r = dsu.find(id);
        let n = zone_of_root.len();
        let z = *zone_of_root.entry(r).or_insert(n);
        out.push(Hinge { cells: count[id], zone: z });
    }
    out
}

pub fn zone_count(hs: &[Hinge]) -> usize {
    hs.iter().map(|h| h.zone + 1).max().unwrap_or(0)
}

/// Deficit in quarter turns.
pub fn deficit(h: &Hinge) -> i64 {
    4 - h.cells
}

/// `Σ_h deficit h · L(zone h)`, checked.
pub fn action(hs: &[Hinge], l: &[i64]) -> Option<i64> {
    let mut s: i64 = 0;
    for h in hs {
        s = s.checked_add(deficit(h).checked_mul(*l.get(h.zone)?)?)?;
    }
    Some(s)
}

/// Sum of the deficits of the hinges in each zone.
pub fn zone_totals(hs: &[Hinge]) -> Vec<i64> {
    let mut t = vec![0i64; zone_count(hs)];
    for h in hs {
        t[h.zone] += deficit(h);
    }
    t
}

/// The finite Euler–Lagrange equation: every free zone has total zero.
pub fn stationary(hs: &[Hinge], fixed: &[bool]) -> bool {
    zone_totals(hs).iter().enumerate().all(|(z, &t)| fixed[z] || t == 0)
}

/// Boundary of the four-cube `[0,1]^4`: its 8 cubical facets.
pub fn tesseract_boundary() -> Complex {
    let mut cells = Vec::new();
    for cut in 0..4 {
        for side in 0..2 {
            let mut base = vec![0i64; 4];
            base[cut] = side;
            let axes: Vec<usize> = (0..4).filter(|&a| a != cut).collect();
            cells.push(Cell { base, axes: [axes[0], axes[1], axes[2]] });
        }
    }
    Complex { dim: 4, period: None, cells }
}

/// The cubical three-torus of `n^3` unit cubes (`n ≥ 3` keeps the cells' edges distinct).
pub fn three_torus(n: i64) -> Complex {
    let mut cells = Vec::new();
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                cells.push(Cell { base: vec![i, j, k], axes: [0, 1, 2] });
            }
        }
    }
    Complex { dim: 3, period: Some(n), cells }
}

/// An open `n × n × n` block of unit cubes, no identifications.
pub fn open_block(n: i64) -> Complex {
    let mut c = three_torus(n);
    c.period = None;
    c
}

/// Deterministic integer sequence (a linear congruential step), for sampled lengths and moves.
pub struct Lcg(pub u64);
impl Lcg {
    pub fn next_in(&mut self, lo: i64, hi: i64) -> i64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let span = (hi - lo + 1) as u64;
        lo + ((self.0 >> 33) % span) as i64
    }
}
