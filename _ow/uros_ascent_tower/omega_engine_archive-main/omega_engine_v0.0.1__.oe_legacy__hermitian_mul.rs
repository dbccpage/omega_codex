
use super::complex::C64;

pub fn mul_yielding_hermitian(a: &[C64], b: &[C64], n: usize) -> Vec<C64> {
    (0..n).flat_map(|i| (i..n).map(move |j| (i, j))).fold(
        vec![C64::ZERO; n * n],
        |mut c, (i, j)| {
            let sum = (0..n)
                .map(|k| a[i * n + k] * b[k * n + j])
                .fold(C64::ZERO, |acc, x| acc + x);
            c[i * n + j] = sum;
            if i != j {
                c[j * n + i] = sum.conj();
            }
            c
        },
    )
}

pub fn hermitian_square(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian(rho, rho, n)
}

pub fn hermitian_conjugation(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    let tmp: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            (0..n)
                .map(|k| a[i * n + k] * u[j * n + k].conj()) // U^dagger[k,j] = conj(U[j,k])
                .fold(C64::ZERO, |acc, x| acc + x)
        })
        .collect();

    (0..n).flat_map(|i| (i..n).map(move |j| (i, j))).fold(
        vec![C64::ZERO; n * n],
        |mut c, (i, j)| {
            let sum = (0..n)
                .map(|k| u[i * n + k] * tmp[k * n + j])
                .fold(C64::ZERO, |acc, x| acc + x);
            c[i * n + j] = sum;
            if i != j {
                c[j * n + i] = sum.conj();
            }
            c
        },
    )
}

const BLOCK_SIZE: usize = 32;

pub fn mul_yielding_hermitian_blocked(a: &[C64], b: &[C64], n: usize) -> Vec<C64> {
    if n <= BLOCK_SIZE {
        return mul_yielding_hermitian(a, b, n);
    }

    let bs = BLOCK_SIZE;
    let n_blocks = (n + bs - 1) / bs;

    let c = (0..n_blocks)
        .flat_map(|ib| (ib..n_blocks).map(move |jb| (ib, jb)))
        .fold(vec![C64::ZERO; n * n], |mut c, (ib, jb)| {
            let i_start = ib * bs;
            let i_end = (i_start + bs).min(n);
            let j_start = jb * bs;
            let j_end = (j_start + bs).min(n);

            (0..n_blocks).for_each(|kb| {
                let k_start = kb * bs;
                let k_end = (k_start + bs).min(n);

                (i_start..i_end).for_each(|i| {
                    let j_lo = if ib == jb { i } else { j_start };

                    (j_lo..j_end).for_each(|j| {
                        let sum = (k_start..k_end)
                            .map(|k| a[i * n + k] * b[k * n + j])
                            .fold(C64::ZERO, |acc, x| acc + x);
                        c[i * n + j] += sum;
                    });
                });
            });

            if ib != jb {
                (i_start..i_end)
                    .flat_map(|i| (j_start..j_end).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        c[j * n + i] = c[i * n + j].conj();
                    });
            } else {
                (i_start..i_end)
                    .flat_map(|i| ((i + 1)..j_end).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        c[j * n + i] = c[i * n + j].conj();
                    });
            }
            c
        });

    c
}

pub fn hermitian_square_blocked(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian_blocked(rho, rho, n)
}

pub fn hermitian_conjugation_blocked(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    if n <= BLOCK_SIZE {
        return hermitian_conjugation(u, a, n);
    }

    let bs = BLOCK_SIZE;
    let n_blocks = (n + bs - 1) / bs;

    let tmp = (0..n_blocks)
        .flat_map(|ib| (0..n_blocks).map(move |jb| (ib, jb)))
        .fold(vec![C64::ZERO; n * n], |mut tmp, (ib, jb)| {
            let i_start = ib * bs;
            let i_end = (i_start + bs).min(n);
            let j_start = jb * bs;
            let j_end = (j_start + bs).min(n);

            (0..n_blocks).for_each(|kb| {
                let k_start = kb * bs;
                let k_end = (k_start + bs).min(n);

                (i_start..i_end)
                    .flat_map(|i| (j_start..j_end).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        let sum = (k_start..k_end)
                            .map(|k| a[i * n + k] * u[j * n + k].conj())
                            .fold(C64::ZERO, |acc, x| acc + x);
                        tmp[i * n + j] += sum;
                    });
            });
            tmp
        });

    mul_yielding_hermitian_blocked(u, &tmp, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;

    #[test]
    fn test_hermitian_mul_self() {
        let n = 2;
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::new(0.6, 0.0);
        dm.data[3] = C64::new(0.4, 0.0);

        let squared = mul_yielding_hermitian(&dm.data, &dm.data, n);
        assert!((squared[0].re - 0.36).abs() < 1e-10);
        assert!((squared[3].re - 0.16).abs() < 1e-10);
    }
}
