use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2Row {
    pub cols: Vec<usize>,
}

impl Gf2Row {
    pub fn new(cols: Vec<usize>) -> Self {
        let mut cols = cols;
        cols.sort_unstable();
        cols.dedup();
        Self { cols }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CochainVector {
    pub n_edges: usize,
    pub support: Gf2Row,
}

impl CochainVector {
    pub fn new(edges: Vec<usize>, n_edges: usize) -> Self {
        Self::from_edges(n_edges, edges)
    }

    pub fn from_edges(n_edges: usize, edges: Vec<usize>) -> Self {
        Self {
            n_edges,
            support: Gf2Row::new(edges),
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.n_edges, other.n_edges);

        let mut result = Vec::with_capacity(self.support.cols.len() + other.support.cols.len());
        let mut i = 0usize;
        let mut j = 0usize;

        while i < self.support.cols.len() && j < other.support.cols.len() {
            match self.support.cols[i].cmp(&other.support.cols[j]) {
                std::cmp::Ordering::Less => {
                    result.push(self.support.cols[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    result.push(other.support.cols[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }

        result.extend_from_slice(&self.support.cols[i..]);
        result.extend_from_slice(&other.support.cols[j..]);

        Self {
            n_edges: self.n_edges,
            support: Gf2Row { cols: result },
        }
    }

    pub fn weight(&self) -> usize {
        self.support.cols.len()
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Gf2Matrix {
    pub rows: Vec<Gf2Row>,
    pub n_cols: usize,
}

impl Gf2Matrix {
    pub fn new(n_cols: usize, rows: Vec<Gf2Row>) -> Self {
        Self { rows, n_cols }
    }

    pub fn n_rows(&self) -> usize {
        self.rows.len()
    }
}
