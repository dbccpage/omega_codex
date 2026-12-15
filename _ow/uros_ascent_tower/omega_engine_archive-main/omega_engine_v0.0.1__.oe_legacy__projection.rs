
pub struct NonlinearProjection {
    pub is_affine: bool,
    pub space_dim: usize,
}

impl NonlinearProjection {
    pub fn new(dim: usize) -> Self {
        Self {
            is_affine: false, // The core principle of factorization (discarding correlations)
            space_dim: dim,
        }
    }

    pub fn admits_global_linear_dilation(&self) -> bool {
        self.is_affine
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nonlinear_projection_creation() {
        let proj = NonlinearProjection::new(5);
        assert_eq!(proj.space_dim, 5);
        assert!(!proj.is_affine);
    }

    #[test]
    fn test_admits_global_linear_dilation() {
        let proj = NonlinearProjection::new(3);
        assert!(!proj.admits_global_linear_dilation());
    }
}
