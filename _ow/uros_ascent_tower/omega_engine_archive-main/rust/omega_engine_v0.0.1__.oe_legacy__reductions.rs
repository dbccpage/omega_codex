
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
