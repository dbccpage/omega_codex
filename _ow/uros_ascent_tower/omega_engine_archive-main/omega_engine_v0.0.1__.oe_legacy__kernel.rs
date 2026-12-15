
use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::hybrid_eigen_full;

pub trait FeatureMap {
    type Input;

    fn dim(&self) -> usize;

    fn embed(&self, input: &Self::Input) -> Vec<f64>;

    fn density_matrix(&self, inputs: &[Self::Input]) -> DensityMatrix {
        let d = self.dim();
        let n = inputs.len();

        if n == 0 {
            return DensityMatrix::maximally_mixed(d.max(1));
        }

        let mut f_matrix: Vec<f64> = Vec::with_capacity(n * d);
        {
            let mut __iter = (inputs).into_iter();
            loop {
                match __iter.next() {
                    Some(input) => {
                        let mut v = self.embed(input);
                        let norm2: f64 = v.iter().map(|x| x * x).sum();
                        if norm2 > 1e-30 {
                            let inv_norm = 1.0 / norm2.sqrt();
                            {
                                let mut __iter = (&mut v).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(x) => {
                                            *x *= inv_norm;
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                        f_matrix.extend_from_slice(&v);
                    }
                    None => break,
                }
            }
        }

        if n < d {
            density_from_dual(&f_matrix, n, d)
        } else {
            density_from_primal(&f_matrix, n, d)
        }
    }
}

fn density_from_primal(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    let inv_n = 1.0 / n as f64;

    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..n).map(|k| f[k * d + i] * f[k * d + j] * inv_n).sum();
            C64::real(sum)
        })
        .collect();

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim: d, data }
}

fn density_from_dual(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    let mut g: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..d).map(|k| f[i * d + k] * f[j * d + k]).sum();
            C64::real(dot)
        })
        .collect();

    let (eigs, u_vecs) = hybrid_eigen_full(&mut g, n);

    let inv_n = 1.0 / n as f64;
    let mut data = vec![C64::ZERO; d * d];

    (0..n).filter(|&k| eigs[k].max(0.0) >= 1e-15).for_each(|k| {
        let lam = eigs[k].max(0.0);

        let inv_sqrt_lam = 1.0 / lam.sqrt();
        let v: Vec<f64> = (0..d)
            .map(|j| {
                let sum: f64 = (0..n).map(|i| f[i * d + j] * u_vecs[i * n + k].re).sum();
                sum * inv_sqrt_lam
            })
            .collect();

        let weight = lam * inv_n;
        (0..d)
            .flat_map(|i| (0..d).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                data[i * d + j] += C64::real(weight * v[i] * v[j]);
            });
    });

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

pub fn nystrom_density_matrix(f_matrix: &[f64], n: usize, d: usize, m: usize) -> DensityMatrix {
    let m = m.min(d).max(1);

    if m >= d {
        return density_from_primal(f_matrix, n, d);
    }

    let step = d as f64 / m as f64;
    let cols: Vec<usize> = (0..m)
        .map(|i| ((i as f64 * step) as usize).min(d - 1))
        .collect();

    let f_sub: Vec<f64> = (0..n)
        .flat_map(|row| cols.iter().map(move |&col| f_matrix[row * d + col]))
        .collect();

    let inv_n = 1.0 / n as f64;
    let mut c: Vec<C64> = (0..m)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_sub[k * m + i] * f_sub[k * m + j]).sum();
            C64::real(dot * inv_n)
        })
        .collect();

    let (eigs_c, vecs_c) = hybrid_eigen_full(&mut c, m);

    let w: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_matrix[k * d + i] * f_sub[k * m + j]).sum();
            dot * inv_n
        })
        .collect();

    let z: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |k| (i, k)))
        .map(|(i, k)| {
            let lam = eigs_c[k].max(1e-15);
            let inv_sqrt_lam = 1.0 / lam.sqrt();
            let sum: f64 = (0..m).map(|j| w[i * m + j] * vecs_c[j * m + k].re).sum();
            sum * inv_sqrt_lam
        })
        .collect();

    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..m).map(|k| z[i * m + k] * z[j * m + k]).sum();
            C64::real(sum)
        })
        .collect();

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });
    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

pub struct BigramFeatureMap {
    pub dim: usize,
    pub binner: Box<dyn Fn(char) -> usize>,
}

impl BigramFeatureMap {
    pub fn new(dim: usize) -> Self {
        let binner = super::encoders::make_char_binner(dim);
        BigramFeatureMap { dim, binner }
    }

    pub fn feature_matrix(&self, text: &str) -> (Vec<f64>, usize) {
        let chars: Vec<usize> = text.chars().map(|c| (self.binner)(c)).collect();
        if chars.len() < 2 {
            return (vec![], 0);
        }

        let n = chars.len() - 1;
        let d = self.dim;
        let f = chars
            .windows(2)
            .enumerate()
            .fold(vec![0.0f64; n * d], |mut acc, (idx, w)| {
                acc[idx * d + w[1]] = 1.0;
                acc[idx * d + w[0]] += 0.5;
                acc
            });

        (f, n)
    }

    pub fn density_matrix_from_text(&self, text: &str) -> DensityMatrix {
        let (f, n) = self.feature_matrix(text);
        if n == 0 {
            return DensityMatrix::maximally_mixed(self.dim);
        }

        if n < self.dim {
            density_from_dual(&f, n, self.dim)
        } else {
            density_from_primal(&f, n, self.dim)
        }
    }
}
