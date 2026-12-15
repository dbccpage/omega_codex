use serde::{Deserialize, Serialize};

/// A topological edge used to generate a 0-cochain -> 1-cochain coboundary matrix.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct TypedEdge {
    pub src: usize,
    pub tgt: usize,
}

/// A single nonzero entry in a sparse coboundary matrix.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct CoboundaryEntry {
    pub row: usize,
    pub col: usize,
    pub value: i8,
}

/// Sparse representation of the coboundary map d0 : C^0 -> C^1.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct CoboundaryMatrix {
    source_dim: usize,
    target_dim: usize,
    entries: Vec<CoboundaryEntry>,
}

impl CoboundaryMatrix {
    pub fn new(
        source_dim: usize,
        target_dim: usize,
        entries: Vec<CoboundaryEntry>,
    ) -> Result<Self, String> {
        for entry in &entries {
            if entry.row >= target_dim {
                return Err(format!(
                    "coboundary row {} out of bounds for target dimension {}",
                    entry.row, target_dim
                ));
            }
            if entry.col >= source_dim {
                return Err(format!(
                    "coboundary col {} out of bounds for source dimension {}",
                    entry.col, source_dim
                ));
            }
            if !matches!(entry.value, -1 | 1) {
                return Err(format!(
                    "coboundary entry at ({}, {}) has invalid sign {}",
                    entry.row, entry.col, entry.value
                ));
            }
        }

        Ok(Self {
            source_dim,
            target_dim,
            entries,
        })
    }

    pub fn from_edges(source_dim: usize, edges: &[TypedEdge]) -> Result<Self, String> {
        let entries = edges
            .iter()
            .enumerate()
            .flat_map(|(row, edge)| {
                [
                    CoboundaryEntry {
                        row,
                        col: edge.src,
                        value: -1,
                    },
                    CoboundaryEntry {
                        row,
                        col: edge.tgt,
                        value: 1,
                    },
                ]
            })
            .collect();

        Self::new(source_dim, edges.len(), entries)
    }

    pub fn source_dim(&self) -> usize {
        self.source_dim
    }

    pub fn target_dim(&self) -> usize {
        self.target_dim
    }

    pub fn entries(&self) -> &[CoboundaryEntry] {
        &self.entries
    }

    pub fn apply(&self, alpha: &[f64]) -> Result<Vec<f64>, String> {
        if alpha.len() != self.source_dim {
            return Err(format!(
                "cochain dimension {} does not match coboundary source dimension {}",
                alpha.len(),
                self.source_dim
            ));
        }

        let mut image = vec![0.0; self.target_dim];
        for entry in &self.entries {
            image[entry.row] += f64::from(entry.value) * alpha[entry.col];
        }
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_canonical_d0_from_edges() {
        let edges = vec![TypedEdge { src: 0, tgt: 1 }, TypedEdge { src: 1, tgt: 2 }];
        let d0 = CoboundaryMatrix::from_edges(3, &edges).unwrap();
        assert_eq!(d0.source_dim(), 3);
        assert_eq!(d0.target_dim(), 2);
        assert_eq!(d0.entries().len(), 4);
    }

    #[test]
    fn applies_sparse_coboundary() {
        let edges = vec![TypedEdge { src: 0, tgt: 1 }];
        let d0 = CoboundaryMatrix::from_edges(2, &edges).unwrap();
        let omega1 = d0.apply(&[2.0, 5.0]).unwrap();
        assert_eq!(omega1, vec![3.0]);
    }
}
