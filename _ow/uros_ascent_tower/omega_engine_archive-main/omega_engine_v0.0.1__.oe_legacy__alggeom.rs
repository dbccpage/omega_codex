
#[derive(Debug, Clone)]
pub struct AffineVariety {
    pub dim_ambient: usize,          // dimension of ambient space ℝⁿ
    pub defining_polynomials: usize, // number of generators of the ideal
}

impl AffineVariety {
    pub fn expected_codim(&self) -> usize {
        self.defining_polynomials.min(self.dim_ambient)
    }

    pub fn dim_estimate(&self) -> i64 {
        self.dim_ambient as i64 - self.expected_codim() as i64
    }
}

#[derive(Debug)]
pub struct Spec {
    pub ring_description: String,
    pub krull_dim: usize, // Krull dimension = length of longest prime chain
}

pub fn nullstellensatz_bound(deg_f: usize, dim: usize) -> usize {
    deg_f.pow(dim as u32)
}

pub fn bezout_count(degrees: &[usize]) -> usize {
    degrees.iter().product()
}

pub fn is_smooth(tangent_space_dim: usize, variety_dim: usize) -> bool {
    tangent_space_dim == variety_dim
}

pub fn hilbert_polynomial_curve(degree: i64, genus: i64, n: i64) -> i64 {
    degree * n + 1 - genus
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bezout_conics() {
        assert_eq!(bezout_count(&[2, 2]), 4);
    }

    #[test]
    fn test_curve_dim() {
        let v = AffineVariety {
            dim_ambient: 2,
            defining_polynomials: 1,
        };
        assert_eq!(v.dim_estimate(), 1);
    }

    #[test]
    fn test_hilbert_poly_p1() {
        assert_eq!(hilbert_polynomial_curve(1, 0, 5), 6);
    }
}
