//! DER-16208 (`MODULARDIGONS`).
//!
//! Finite census of `lean4/Computation/ModularDigons.lean`.
//! The Lean file is not changed. `digon_cost`, `complex_cost`,
//! `reduction_size`, `colouring_reduction`, and `binary_cut_cost` stay
//! there. This census does not range over every graph or every modulus.
//! It does not close the rational dual certificate in DER-12910.
//!
//! For an edge `(u, v)` and a modulus `p` at least `2`, the digons are the
//! `p - 1` faces with terms `(u, 1)` and `(v, p - 1)` and targets
//! `1, …, p - 1`. A face is satisfied when
//! `(label(u) + (p - 1) * label(v)) mod p` equals the target. `label` reads
//! the assignment at that index, or `0` when the index is past the end.
//! The face count of an edge list is the number of those digons. The
//! unsatisfied-face count is the number of digons that fail the residue
//! equation. A monochromatic edge has equal endpoint labels. At `p = 2`
//! the cut size counts edges whose endpoints differ on the predicate
//! `label == 1`. No floating value is formed.
//!
//! Task: on each row, check that the face count equals `m * (p - 1)` and
//! that the unsatisfied-face count equals `m * (p - 2)` plus the
//! monochromatic-edge count. At `p = 2`, also check that the unsatisfied-face
//! count plus the cut size equals `m`. Comparison class: moduli `p` from `2`
//! through `4`; vertex counts `n` from `0` through `3`; every edge list of
//! length `0` through `2` whose endpoints are strictly below `n` (ordered
//! pairs, loops included); every assignment of length `n` with each label
//! strictly below `p`. That is `9648` rows (`819` at `p = 2`, `2656` at
//! `p = 3`, `6173` at `p = 4`). The cut check is the `819` rows at `p = 2`.
//! Cost measure: one face count, one unsatisfied-face count, one
//! monochromatic count, and the two equalities, on each of the `9648` rows;
//! plus one cut count and one sum, on each of the `819` rows at `p = 2`.
//! The mathematical cost is the unsatisfied-face count. A modulus outside
//! `2` through `4` is not a row. A vertex count of `4` or greater is not a
//! row. An edge list of length `3` or greater is not a row. An endpoint
//! that is not strictly below `n` is not an endpoint of a row. A label that
//! is not strictly below `p`, or an assignment whose length is not `n`, is
//! not an assignment of a row. The two checks do not claim every graph or
//! every modulus.

/// Least modulus in the comparison class. The moduli are `2` through `4`.
pub const MODULUS_MIN: u32 = 2;

/// Greatest modulus in the comparison class.
pub const MODULUS_MAX: u32 = 4;

/// Greatest vertex count in the comparison class. The counts are `0` through `3`.
pub const VERTEX_MAX: u32 = 3;

/// Greatest edge-list length in the comparison class. The lengths are `0` through `2`.
pub const EDGE_LIST_MAX: usize = 2;

/// One directed edge. Both endpoints are strictly below `n` on a census row.
pub type Edge = (u32, u32);

/// Counts for the rows inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DigonCensus {
    pub rows: u32,
    pub rows_by_modulus: [u32; 3],
    pub rows_by_vertices: [u32; 4],
    pub face_holds: u32,
    pub cost_holds: u32,
    pub cut_rows: u32,
    pub cut_holds: u32,
    pub max_modulus: u32,
    pub max_vertices: u32,
    pub max_edges: u32,
}

/// `true` when `(p, n, edges, assign)` is one row of the comparison class.
pub fn row_in_census(p: u32, n: u32, edges: &[Edge], assign: &[u32]) -> bool {
    if p < MODULUS_MIN || p > MODULUS_MAX || n > VERTEX_MAX {
        return false;
    }
    if edges.len() > EDGE_LIST_MAX || assign.len() != n as usize {
        return false;
    }
    edges.iter().all(|&(u, v)| u < n && v < n) && assign.iter().all(|&label| label < p)
}

fn label_at(assign: &[u32], index: u32) -> u32 {
    assign.get(index as usize).copied().unwrap_or(0)
}

/// Number of digons attached to `edges` at modulus `p`. `None` when `p < 2`.
pub fn face_count(p: u32, edges: &[Edge]) -> Option<u32> {
    if p < MODULUS_MIN {
        return None;
    }
    let mut count = 0u32;
    for _edge in edges {
        for _target in 1..p {
            count = count.checked_add(1)?;
        }
    }
    Some(count)
}

/// Unsatisfied digons: residue `(label(u) + (p - 1) * label(v)) mod p` misses the target.
pub fn unsatisfied_faces(p: u32, edges: &[Edge], assign: &[u32]) -> Option<u32> {
    if p < MODULUS_MIN {
        return None;
    }
    let mut count = 0u32;
    for &(u, v) in edges {
        let scaled = (p - 1).checked_mul(label_at(assign, v))?;
        let lhs = label_at(assign, u).checked_add(scaled)? % p;
        for target in 1..p {
            if lhs != target % p {
                count = count.checked_add(1)?;
            }
        }
    }
    Some(count)
}

/// Edges whose endpoint labels are equal.
pub fn monochromatic_edges(edges: &[Edge], assign: &[u32]) -> u32 {
    edges
        .iter()
        .filter(|&&(u, v)| label_at(assign, u) == label_at(assign, v))
        .count() as u32
}

/// Lean `cutSize` for the predicate `label == 1`.
pub fn cut_size(edges: &[Edge], assign: &[u32]) -> u32 {
    edges
        .iter()
        .filter(|&&(u, v)| (label_at(assign, u) == 1) != (label_at(assign, v) == 1))
        .count() as u32
}

fn face_formula(p: u32, m: u32) -> Option<u32> {
    if p < MODULUS_MIN {
        return None;
    }
    m.checked_mul(p - 1)
}

fn cost_formula(p: u32, m: u32, monochromatic: u32) -> Option<u32> {
    if p < MODULUS_MIN {
        return None;
    }
    m.checked_mul(p - 2)?.checked_add(monochromatic)
}

/// Ordered edge lists of length `0` through [`EDGE_LIST_MAX`] with endpoints strictly below `n`.
fn edge_lists(n: u32) -> Vec<Vec<Edge>> {
    let mut lists = vec![Vec::new()];
    if n == 0 {
        return lists;
    }
    for u in 0..n {
        for v in 0..n {
            lists.push(vec![(u, v)]);
        }
    }
    for u1 in 0..n {
        for v1 in 0..n {
            for u2 in 0..n {
                for v2 in 0..n {
                    lists.push(vec![(u1, v1), (u2, v2)]);
                }
            }
        }
    }
    lists
}

fn each_assignment(n: u32, p: u32, mut body: impl FnMut(&[u32])) {
    let width = n as usize;
    let mut assign = vec![0u32; width];
    loop {
        body(&assign);
        if width == 0 {
            break;
        }
        let mut index = 0;
        let mut finished = false;
        while index < width {
            assign[index] += 1;
            if assign[index] < p {
                break;
            }
            assign[index] = 0;
            index += 1;
            if index == width {
                finished = true;
            }
        }
        if finished {
            break;
        }
    }
}

/// Census of the comparison class. Modulus `5` and vertex count `4` are not visited.
pub fn integer_census() -> DigonCensus {
    let mut census = DigonCensus::default();
    for p in MODULUS_MIN..=MODULUS_MAX {
        for n in 0..=VERTEX_MAX {
            let lists = edge_lists(n);
            each_assignment(n, p, |assign| {
                for edges in &lists {
                    let m = edges.len() as u32;
                    census.rows += 1;
                    census.rows_by_modulus[(p - MODULUS_MIN) as usize] += 1;
                    census.rows_by_vertices[n as usize] += 1;
                    if m > census.max_edges {
                        census.max_edges = m;
                    }
                    let mono = monochromatic_edges(edges, assign);
                    let faces_hold = face_count(p, edges) == face_formula(p, m);
                    let unsatisfied = unsatisfied_faces(p, edges, assign);
                    let cost_holds = unsatisfied == cost_formula(p, m, mono);
                    if faces_hold {
                        census.face_holds += 1;
                    }
                    if cost_holds {
                        census.cost_holds += 1;
                    }
                    if p == 2 {
                        census.cut_rows += 1;
                        if unsatisfied.and_then(|missed| missed.checked_add(cut_size(edges, assign)))
                            == Some(m)
                        {
                            census.cut_holds += 1;
                        }
                    }
                }
            });
            census.max_vertices = n;
        }
        census.max_modulus = p;
    }
    census
}

/// Closed count of the comparison class: `sum_{p=2}^{4} sum_{n=0}^{3} (sum_{m=0}^{2} (n^2)^m) * p^n`.
pub fn comparison_class_rows() -> u32 {
    let mut total = 0u32;
    for p in MODULUS_MIN..=MODULUS_MAX {
        for n in 0..=VERTEX_MAX {
            let pairs = n * n;
            let lists = 1 + pairs + pairs * pairs;
            let assignments = p.pow(n);
            total += lists * assignments;
        }
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modular_digons_census() {
        let census = integer_census();
        assert_eq!(comparison_class_rows(), 9648);
        assert_eq!(census.rows, 9648);
        assert_eq!(census.rows_by_modulus, [819, 2656, 6173]);
        assert_eq!(census.rows_by_vertices, [3, 27, 609, 9009]);
        assert_eq!(census.face_holds, census.rows);
        assert_eq!(census.cost_holds, census.rows);
        assert_eq!(census.cut_rows, 819);
        assert_eq!(census.cut_holds, census.cut_rows);
        assert_eq!(census.max_modulus, MODULUS_MAX);
        assert_eq!(census.max_vertices, VERTEX_MAX);
        assert_eq!(census.max_edges, EDGE_LIST_MAX as u32);

        let edges = [(0, 1)];
        let assign = [0, 1];
        assert!(row_in_census(3, 2, &edges, &assign));
        assert_eq!(face_count(3, &edges), Some(2));
        assert_eq!(unsatisfied_faces(3, &edges, &assign), Some(1));
        assert_eq!(monochromatic_edges(&edges, &assign), 0);

        let binary = [(0, 1), (0, 0)];
        let bits = [0, 1];
        assert!(row_in_census(2, 2, &binary, &bits));
        assert_eq!(face_count(2, &binary), Some(2));
        assert_eq!(unsatisfied_faces(2, &binary, &bits), Some(1));
        assert_eq!(cut_size(&binary, &bits), 1);
        assert_eq!(
            unsatisfied_faces(2, &binary, &bits).and_then(|missed| missed.checked_add(cut_size(&binary, &bits))),
            Some(2)
        );
    }

    /// Modulus `5`, vertex count `4`, an edge list of length `3`, an endpoint
    /// equal to `n`, and a label equal to `p` are not rows.
    #[test]
    fn modular_digons_outside_rows_are_not_counted() {
        assert!(row_in_census(2, 0, &[], &[]));
        assert!(row_in_census(4, 3, &[(2, 0), (0, 2)], &[3, 0, 1]));
        assert!(!row_in_census(1, 0, &[], &[]));
        assert!(!row_in_census(5, 0, &[], &[]));
        assert!(!row_in_census(2, 4, &[], &[0, 0, 0, 0]));
        assert!(!row_in_census(2, 1, &[(0, 0), (0, 0), (0, 0)], &[0]));
        assert!(!row_in_census(3, 2, &[(2, 0)], &[0, 1]));
        assert!(!row_in_census(3, 2, &[(0, 1)], &[0, 3]));
        assert!(!row_in_census(3, 2, &[(0, 1)], &[0]));

        let long = [(0u32, 0u32), (0, 0), (0, 0)];
        let zero = [0u32];
        assert_eq!(face_count(2, &long), Some(3));
        assert_eq!(unsatisfied_faces(2, &long, &zero), Some(3));
        assert_eq!(cut_size(&long, &zero), 0);
        assert_eq!(monochromatic_edges(&long, &zero), 3);

        let census = integer_census();
        assert_eq!(census.max_modulus, 4);
        assert_eq!(census.max_vertices, 3);
        assert_eq!(census.max_edges, 2);
        assert_eq!(census.rows, 9648);
        assert_eq!(census.cut_rows, 819);
        assert!(census.rows < 9648 + 1);
    }
}
