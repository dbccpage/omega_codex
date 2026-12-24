
#[derive(Debug)]
pub struct TQFTData {
    pub dim: usize,                  // dimension of the cobordism
    pub manifold_to_dim: Vec<usize>, // Z(Σᵢ) = ℝ^{dimᵢ}
}

impl TQFTData {
    pub fn disjoint_union_dim(&self, i: usize, j: usize) -> usize {
        self.manifold_to_dim[i] * self.manifold_to_dim[j]
    }
    pub fn empty_manifold_dim() -> usize {
        1
    }
}

pub fn torus_partition_function(frobenius_trace: f64) -> f64 {
    frobenius_trace
}

pub fn cs_partition_s3(k: u32) -> f64 {
    1.0 / ((k as f64 + 2.0).sqrt())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_empty_manifold() {
        assert_eq!(TQFTData::empty_manifold_dim(), 1);
    }
}
