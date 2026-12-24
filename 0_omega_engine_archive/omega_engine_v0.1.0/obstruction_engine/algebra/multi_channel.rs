use nalgebra::DMatrix;

/// A field with multiple channels (e.g. independent scalar flows) on the graph.
pub struct MultiChannelField {
    pub values: Vec<Vec<f64>>, // edges × channels
}

/// A generic linear operator acting on channel space.
pub trait ChannelOperator {
    fn apply(&self, x: &[f64]) -> Vec<f64>;
}

/// A Lie algebra generator realized as a matrix acting on channel space.
pub struct LieGenerator {
    pub matrix: DMatrix<f64>,
}

impl ChannelOperator for LieGenerator {
    fn apply(&self, x: &[f64]) -> Vec<f64> {
        let vec = nalgebra::DVector::from_row_slice(x);
        let res = &self.matrix * vec;
        res.as_slice().to_vec()
    }
}

/// Computes the commutator [a, b] = a*b - b*a of two square matrices.
pub fn commutator(a: &DMatrix<f64>, b: &DMatrix<f64>) -> DMatrix<f64> {
    a * b - b * a
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lie_generator_applies_correctly() {
        let matrix = DMatrix::from_row_slice(2, 2, &[1.0, 2.0, 3.0, 4.0]);
        let gen = LieGenerator { matrix };
        let x = vec![1.0, 1.0];
        let out = gen.apply(&x);
        assert_eq!(out, vec![3.0, 7.0]);
    }

    #[test]
    fn commutator_computes_correctly() {
        // a = [0 -1]
        //     [1  0]
        let a = DMatrix::from_row_slice(2, 2, &[0.0, -1.0, 1.0, 0.0]);

        // b = [1  0]
        //     [0 -1]
        let b = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, -1.0]);

        // a*b = [0 1]
        //       [1 0]
        // b*a = [0 -1]
        //       [-1 0]
        // a*b - b*a = [0  2]
        //             [2  0]

        let c = commutator(&a, &b);
        assert_eq!(c[(0, 0)], 0.0);
        assert_eq!(c[(0, 1)], 2.0);
        assert_eq!(c[(1, 0)], 2.0);
        assert_eq!(c[(1, 1)], 0.0);
    }
}
