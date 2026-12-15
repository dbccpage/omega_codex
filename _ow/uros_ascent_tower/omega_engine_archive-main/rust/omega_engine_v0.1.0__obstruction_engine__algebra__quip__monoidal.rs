use nalgebra::DMatrix;
use num_complex::Complex;

pub type C64 = Complex<f64>;
pub type CMatrix = DMatrix<C64>;

pub trait Monoidal: Sized {
    fn tensor(&self, other: &Self) -> Self;
}

impl Monoidal for CMatrix {
    fn tensor(&self, other: &Self) -> Self {
        let (ar, ac) = self.shape();
        let (br, bc) = other.shape();

        (0..ar).flat_map(|i| (0..ac).map(move |j| (i, j))).fold(
            CMatrix::zeros(ar * br, ac * bc),
            |mut out, (i, j)| {
                let aij = self[(i, j)];
                (0..br)
                    .flat_map(|k| (0..bc).map(move |l| (k, l)))
                    .for_each(|(k, l)| {
                        out[(i * br + k, j * bc + l)] = aij * other[(k, l)];
                    });
                out
            },
        )
    }
}
