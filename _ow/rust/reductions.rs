// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__reductions.rs bytes=3255 sha256=95c8fb35c01aa5d69dea5c3cd7a94491eaefd230a343863d2795347bd206f43c
//! Reductions: 3-SAT to CLIQUE, NP-completeness
//!
//! P-IV-026: 3-SAT to CLIQUE polynomial reduction

/// A 3-CNF clause for SAT.
#[derive(Debug, Clone)]
pub struct Clause3 {
    pub literals: [(usize, bool); 3], // (variable_index, is_positive)
}

/// Graph for CLIQUE reduction.
#[derive(Debug, Clone)]
pub struct CliqueGraph {
    pub vertices: Vec<(usize, usize, bool)>, // (clause_idx, literal_pos, value)
    pub edges: Vec<(usize, usize)>,
    pub n_clauses: usize,
}

// ============================================================================
// P-IV-026: 3-SAT to CLIQUE Reduction
// ============================================================================

/// Polynomial reduction from 3-SAT to CLIQUE.
///
/// Given 3-CNF phi = C_1 AND C_2 AND ... AND C_k, construct graph G:
/// - Vertices: one per literal occurrence (clause_idx, literal_pos, value)
/// - Edges: connect (i, l_1) to (j, l_2) iff i != j and l_1 does not conflict with l_2
/// - phi is satisfiable iff G has a k-clique
pub fn sat_to_clique(clauses: &[Clause3]) -> CliqueGraph {
    let k = clauses.len();

    // Build vertices: (clause_idx, position_in_clause, is_positive)
    let vertices: Vec<(usize, usize, bool)> = clauses
        .iter()
        .enumerate()
        .flat_map(|(ci, clause)| {
            (0..3).map(move |pos| (ci, clause.literals[pos].0, clause.literals[pos].1))
        })
        .collect();

    // Build edges: connect vertices from different clauses that don't conflict
    let n = vertices.len();
    let verts = &vertices;
    let edges: Vec<(usize, usize)> = (0..n)
        .flat_map(|i| {
            let vi_data = verts[i];
            ((i + 1)..n)
                .filter(move |&j| {
                    let (ci, vi, pi) = vi_data;
                    let (cj, vj, pj) = verts[j];
                    // Different clauses AND not conflicting literals
                    ci != cj && !(vi == vj && pi != pj)
                })
                .map(move |j| (i, j))
        })
        .collect();

    CliqueGraph {
        vertices,
        edges,
        n_clauses: k,
    }
}

/// The example from P-IV-026:
/// (x_1 OR -x_2 OR x_3) AND (-x_1 OR x_2 OR -x_3) AND (x_1 OR x_2 OR x_3)
pub fn example_3sat() -> Vec<Clause3> {
    vec![
        Clause3 {
            literals: [(1, true), (2, false), (3, true)],
        },
        Clause3 {
            literals: [(1, false), (2, true), (3, false)],
        },
        Clause3 {
            literals: [(1, true), (2, true), (3, true)],
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sat_to_clique_construction() {
        let clauses = example_3sat();
        let graph = sat_to_clique(&clauses);
        assert_eq!(
            graph.vertices.len(),
            9,
            "3 clauses x 3 literals = 9 vertices"
        );
        assert_eq!(graph.n_clauses, 3);
        // Verify no intra-clause edges
        assert!(
            graph
                .edges
                .iter()
                .all(|&(i, j)| { graph.vertices[i].0 != graph.vertices[j].0 }),
            "No edges within the same clause"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__reductions.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__reductions.rs bytes=2174 sha256=30f081bacb38adbe3f7d4c388254a347ad69beaa25116ad21b730b1273a44b06

#[derive(Debug, Clone)]
pub struct Clause3 {
    pub literals: [(usize, bool); 3], // (variable_index, is_positive)
}

#[derive(Debug, Clone)]
pub struct CliqueGraph {
    pub vertices: Vec<(usize, usize, bool)>, // (clause_idx, literal_pos, value)
    pub edges: Vec<(usize, usize)>,
    pub n_clauses: usize,
}

pub fn sat_to_clique(clauses: &[Clause3]) -> CliqueGraph {
    let k = clauses.len();

    let vertices: Vec<(usize, usize, bool)> = clauses
        .iter()
        .enumerate()
        .flat_map(|(ci, clause)| {
            (0..3).map(move |pos| (ci, clause.literals[pos].0, clause.literals[pos].1))
        })
        .collect();

    let n = vertices.len();
    let verts = &vertices;
    let edges: Vec<(usize, usize)> = (0..n)
        .flat_map(|i| {
            let vi_data = verts[i];
            ((i + 1)..n)
                .filter(move |&j| {
                    let (ci, vi, pi) = vi_data;
                    let (cj, vj, pj) = verts[j];
                    ci != cj && !(vi == vj && pi != pj)
                })
                .map(move |j| (i, j))
        })
        .collect();

    CliqueGraph {
        vertices,
        edges,
        n_clauses: k,
    }
}

pub fn example_3sat() -> Vec<Clause3> {
    vec![
        Clause3 {
            literals: [(1, true), (2, false), (3, true)],
        },
        Clause3 {
            literals: [(1, false), (2, true), (3, false)],
        },
        Clause3 {
            literals: [(1, true), (2, true), (3, true)],
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sat_to_clique_construction() {
        let clauses = example_3sat();
        let graph = sat_to_clique(&clauses);
        assert_eq!(
            graph.vertices.len(),
            9,
            "3 clauses x 3 literals = 9 vertices"
        );
        assert_eq!(graph.n_clauses, 3);
        assert!(
            graph
                .edges
                .iter()
                .all(|&(i, j)| { graph.vertices[i].0 != graph.vertices[j].0 }),
            "No edges within the same clause"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__reductions.rs
