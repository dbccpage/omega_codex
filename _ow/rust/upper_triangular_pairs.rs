#[derive(Debug, Clone, Default)]
pub struct UpperTriangularPairs {
    pub pairs: Vec<(usize, usize)>,
}

impl UpperTriangularPairs {
    pub fn build(n: usize) -> Self {
        let mut pairs = Vec::new();

        for i in 0..n {
            for j in (i + 1)..n {
                pairs.push((i, j));
            }
        }

        Self { pairs }
    }

    pub fn add_edges_for_new_vertex(&mut self, new_vertex: usize) {
        for i in 0..new_vertex {
            self.pairs.push((i, new_vertex));
        }
    }
}
