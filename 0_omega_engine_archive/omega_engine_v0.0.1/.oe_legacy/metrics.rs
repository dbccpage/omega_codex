
use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::{hybrid_eigen_full, hybrid_eigenvalues};

pub trait QuantumMetric {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64;
}

pub struct TraceDistance;

impl QuantumMetric for TraceDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim, "density matrices must have same dimension");
        let n = a.dim;

        let mut diff = vec![C64::ZERO; n * n];
        {
            let mut __iter = (0..n * n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        diff[i] = a.data[i] - b.data[i];
                    }
                    None => break,
                }
            }
        }

        let eigs = hybrid_eigenvalues(&mut diff, n);

        0.5 * eigs.iter().map(|e| e.abs()).sum::<f64>()
    }
}

pub fn quantum_fidelity(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    assert_eq!(a.dim, b.dim);
    let n = a.dim;

    if n == 0 {
        return 1.0;
    }

    let (eigs_a, vecs_a) = {
        let mut work = a.data.clone();
        hybrid_eigen_full(&mut work, n)
    };

    let sqrt_a = build_sqrt_from_eigen(&eigs_a, &vecs_a, n);

    let m = mat_mul_triple(&sqrt_a, &b.data, &sqrt_a, n);

    let mut m_work = m;
    let eigs_m = hybrid_eigenvalues(&mut m_work, n);

    let sum_sqrt: f64 = eigs_m.iter().map(|&e| e.max(0.0).sqrt()).sum();
    let f = sum_sqrt * sum_sqrt;

    f.clamp(0.0, 1.0)
}

pub struct BuresDistance;

impl QuantumMetric for BuresDistance {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        let f = quantum_fidelity(a, b);
        (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt()
    }
}

pub struct RelativeEntropy;

impl QuantumMetric for RelativeEntropy {
    fn distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
        assert_eq!(a.dim, b.dim);
        let n = a.dim;

        if n == 0 {
            return 0.0;
        }

        let (eigs_a, vecs_a) = {
            let mut work = a.data.clone();
            hybrid_eigen_full(&mut work, n)
        };
        let (eigs_b, vecs_b) = {
            let mut work = b.data.clone();
            hybrid_eigen_full(&mut work, n)
        };

        let eps = 1e-30;
        let mut s = 0.0f64;

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let p_i = eigs_a[i].max(0.0);
                        if p_i < eps {
                            continue; // zero eigenvalue of ρ contributes 0
                        }

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let q_j = eigs_b[j].max(0.0);

                                        let mut overlap = C64::ZERO;
                                        {
                                            let mut __iter = (0..n).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(k) => {
                                                        overlap += vecs_a[k * n + i].conj()
                                                            * vecs_b[k * n + j];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        let overlap_sq = overlap.norm_sq();

                                        if overlap_sq < eps {
                                            continue;
                                        }

                                        if q_j < eps {
                                            return f64::INFINITY;
                                        }

                                        s += overlap_sq * p_i * (p_i.ln() - q_j.ln());
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        s.max(0.0) // Clamp numerical noise
    }
}

pub fn trace_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    TraceDistance::distance(a, b)
}

pub fn bures_distance(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    BuresDistance::distance(a, b)
}

pub fn relative_entropy(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    RelativeEntropy::distance(a, b)
}

fn build_sqrt_from_eigen(eigs: &[f64], vecs: &[C64], n: usize) -> Vec<C64> {
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let sqrt_lam = eigs[col].max(0.0).sqrt();
                    if sqrt_lam < 1e-15 {
                        continue;
                    }
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    result[i * n + j] += (vecs[i * n + col]
                                                        * vecs[j * n + col].conj())
                                                    .scale(sqrt_lam);
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

fn mat_mul_triple(a: &[C64], b: &[C64], c: &[C64], n: usize) -> Vec<C64> {
    let mut tmp = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += a[i * n + k] * b[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                tmp[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let mut result = vec![C64::ZERO; n * n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut s = C64::ZERO;
                                {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                s += tmp[i * n + k] * c[k * n + j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                result[i * n + j] = s;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_quantum_fidelity_self() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        let fid = quantum_fidelity(&dm, &dm);
        assert!((fid - 1.0).abs() < 1e-10);
    }
}
