/// Exact minimum vertex cover witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VertexCoverWitness {
    pub vertices: Vec<usize>,
}

/// Computes one exact minimum vertex cover by deterministic branching.
///
/// Ties are resolved lexicographically. This is not an approximation and does
/// not expose scores, priorities, or acceptance policy.
pub fn minimal_vertex_cover_exact(
    vertex_count: usize,
    edges: &[(usize, usize)],
) -> Result<VertexCoverWitness, String> {
    for &(u, v) in edges {
        if u >= vertex_count || v >= vertex_count {
            return Err("edge endpoint out of bounds".to_string());
        }
    }

    let mut cover = Vec::new();
    let vertices = branch(edges, &mut cover);
    Ok(VertexCoverWitness { vertices })
}

fn branch(edges: &[(usize, usize)], cover: &mut Vec<usize>) -> Vec<usize> {
    let uncovered = edges
        .iter()
        .copied()
        .find(|&(u, v)| !cover.contains(&u) && !cover.contains(&v));

    let Some((u, v)) = uncovered else {
        let mut result = cover.clone();
        result.sort_unstable();
        result.dedup();
        return result;
    };

    let mut left_cover = cover.clone();
    left_cover.push(u);
    let left = branch(edges, &mut left_cover);

    let mut right_cover = cover.clone();
    right_cover.push(v);
    let right = branch(edges, &mut right_cover);

    choose_min_lex(left, right)
}

fn choose_min_lex(left: Vec<usize>, right: Vec<usize>) -> Vec<usize> {
    match left.len().cmp(&right.len()) {
        std::cmp::Ordering::Less => left,
        std::cmp::Ordering::Greater => right,
        std::cmp::Ordering::Equal => {
            if left <= right {
                left
            } else {
                right
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triangle_cover_has_size_two() {
        let witness = minimal_vertex_cover_exact(3, &[(0, 1), (1, 2), (0, 2)]).unwrap();

        assert_eq!(witness.vertices.len(), 2);
        assert_eq!(witness.vertices, vec![0, 1]);
    }
}
