
use super::complex::C64;

fn packed_index(dim: usize, i: usize, j: usize) -> usize {
    debug_assert!(i <= j && j < dim);
    i * (2 * dim - i - 1) / 2 + j
}

#[derive(Clone, Debug)]
pub struct PackedHermitian {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl PackedHermitian {
    pub fn packed_len(dim: usize) -> usize {
        dim * (dim + 1) / 2
    }

    pub fn from_density_matrix(dm: &super::density_matrix::DensityMatrix) -> Self {
        let dim = dm.dim;
        let mut data = Vec::with_capacity(Self::packed_len(dim));
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data.push(dm.data[i * dim + j]);
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        PackedHermitian { dim, data }
    }

    pub fn to_density_matrix(&self) -> super::density_matrix::DensityMatrix {
        let dim = self.dim;
        let mut data = vec![C64::ZERO; dim * dim];
        {
            let mut __iter = (0..dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (i..dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let val = self.data[packed_index(dim, i, j)];
                                    data[i * dim + j] = val;
                                    if i != j {
                                        data[j * dim + i] = val.conj();
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        super::density_matrix::DensityMatrix { dim, data }
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        if i <= j {
            self.data[packed_index(self.dim, i, j)]
        } else {
            self.data[packed_index(self.dim, j, i)].conj()
        }
    }

    pub fn diagonal(&self) -> Vec<f64> {
        (0..self.dim)
            .map(|i| self.data[packed_index(self.dim, i, i)].re)
            .collect()
    }
}
