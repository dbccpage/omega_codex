// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__hermitian_mul.rs bytes=9246 sha256=af2460ef69e6f8f9b3d16e03ce00b075aa9e6c5dffd0ea78b2be7a958f17cad8
// --- yaml
// title: Hermitian Matrix Multiplication
// file_name: hermitian_mul.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/morphisms/l097/sbe/hermitian_mul.rs
// status: Coal
// invariance_level: Tier 8
// logic_system: Hermitian Symmetry / Cache-Tiled Matrix Kernels
// substrate: Rust
// ---
//
// Hermitian matrix multiplication kernels.
//
// Density matrices are Hermitian: ρ_ij = conj(ρ_ji).
// Operations like ρ² and UρU† produce Hermitian results.
// Exploiting this symmetry saves ~50% of the arithmetic.
//
// Two implementations:
// - `mul_yielding_hermitian` — upper-triangle kernel (simple, correct)
// - `mul_yielding_hermitian_blocked` — cache-tiled kernel (fast for d > ~32)
//
// # WARNING
// These functions ASSUME the theoretical result of `A * B` is a Hermitian matrix.
// This only holds true if A and B commute, or under specific operations like U ρ U†.
// Do NOT use for general matrix multiplication.

use crate::obstruction_engine::algebra::scalars::complex::C64;

// ============================================================================
// Hermitian multiply: compute only upper triangle, mirror via conjugation
// ============================================================================

/// Hermitian matrix multiplication: C = A · B where the result is Hermitian.
///
/// Computes only the upper triangle (j ≥ i) and fills the lower triangle
/// by conjugate symmetry: C_ji = conj(C_ij).
///
/// Cost: ~n³/2 complex multiplications instead of n³.
///
/// Precondition: A and B are n×n row-major. Result C is Hermitian.
/// This is valid when the product is known to be Hermitian (e.g., ρ²).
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

/// Hermitian self-multiply: ρ² = ρ · ρ. Always Hermitian.
///
/// This is the most common case in density matrix work.
pub fn hermitian_square(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian(rho, rho, n)
}

/// Hermitian conjugation: C = U · A · U†.
///
/// Result is Hermitian when A is Hermitian. This is the standard form
/// for quantum evolution: ρ' = U ρ U†.
///
/// We compute the full product since U is not necessarily Hermitian,
/// but exploit the fact that the result is Hermitian.
pub fn hermitian_conjugation(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    // Step 1: tmp = A * U^dagger
    let tmp: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            (0..n)
                .map(|k| a[i * n + k] * u[j * n + k].conj()) // U^dagger[k,j] = conj(U[j,k])
                .fold(C64::ZERO, |acc, x| acc + x)
        })
        .collect();

    // Step 2: C = U * tmp, upper triangle only (result is Hermitian)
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

// ============================================================================
// Block-Hermitian multiplication (cache-tiled)
// ============================================================================

/// Block size for tiled multiplication.
///
/// 32 means 32×32 tiles = 32×32×16 = 16KB per tile.
/// Fits comfortably in L1 cache (typically 32-64KB).
const BLOCK_SIZE: usize = 32;

/// Block-Hermitian matrix multiplication: C = A · B (result Hermitian).
///
/// Processes the matrix in B×B tiles for cache locality.
/// Each tile computes a partial contribution to C_ij, and
/// we only compute tiles in the upper triangle of the result.
///
/// For n > ~32, this is significantly faster than the naive kernel
/// due to reduced cache misses.
///
/// Performance model:
/// - Naive: ~n³/2 muls, but O(n³) cache misses
/// - Blocked: ~n³/2 muls, but O(n³/B) cache misses
///
/// | n | naive cache misses | blocked (B=32) |
/// |---|-------------------|----------------|
/// | 64 | ~262K | ~8K |
/// | 128 | ~2.1M | ~66K |
/// | 256 | ~16.8M | ~524K |
pub fn mul_yielding_hermitian_blocked(a: &[C64], b: &[C64], n: usize) -> Vec<C64> {
    // Fall back to naive for small matrices
    if n <= BLOCK_SIZE {
        return mul_yielding_hermitian(a, b, n);
    }

    let bs = BLOCK_SIZE;
    let n_blocks = (n + bs - 1) / bs;

    // Tile over (i_block, j_block, k_block)
    // Only compute upper-triangle tiles: j_block >= i_block
    let c = (0..n_blocks)
        .flat_map(|ib| (ib..n_blocks).map(move |jb| (ib, jb)))
        .fold(vec![C64::ZERO; n * n], |mut c, (ib, jb)| {
            let i_start = ib * bs;
            let i_end = (i_start + bs).min(n);
            let j_start = jb * bs;
            let j_end = (j_start + bs).min(n);

            // Accumulate contributions from all k-blocks
            (0..n_blocks).for_each(|kb| {
                let k_start = kb * bs;
                let k_end = (k_start + bs).min(n);

                // Micro-kernel: C[i_start..i_end, j_start..j_end] +=
                //               A[i_start..i_end, k_start..k_end] *
                //               B[k_start..k_end, j_start..j_end]
                (i_start..i_end).for_each(|i| {
                    // For diagonal blocks, only compute upper triangle
                    let j_lo = if ib == jb { i } else { j_start };

                    (j_lo..j_end).for_each(|j| {
                        let sum = (k_start..k_end)
                            .map(|k| a[i * n + k] * b[k * n + j])
                            .fold(C64::ZERO, |acc, x| acc + x);
                        c[i * n + j] += sum;
                    });
                });
            });

            // Mirror the upper-triangle tile to the lower triangle
            if ib != jb {
                (i_start..i_end)
                    .flat_map(|i| (j_start..j_end).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        c[j * n + i] = c[i * n + j].conj();
                    });
            } else {
                // Diagonal block: mirror within the block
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

/// Block-Hermitian self-multiply: ρ² with cache tiling.
pub fn hermitian_square_blocked(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian_blocked(rho, rho, n)
}

/// Block-Hermitian conjugation: C = U · A · U† with cache tiling.
pub fn hermitian_conjugation_blocked(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    if n <= BLOCK_SIZE {
        return hermitian_conjugation(u, a, n);
    }

    // Step 1: tmp = A * U^dagger (full multiply, O(n^3))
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

    // Step 2: C = U * tmp, upper-triangle blocked
    mul_yielding_hermitian_blocked(u, &tmp, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    //     use crate::obstruction_engine::types::operators::l097::sbe::density_matrix::DensityMatrix;

    #[test]
    fn test_hermitian_mul_self() {
        let n = 2;
        let mut dm_data = vec![C64::ZERO; 4];
        dm_data[0] = C64::new(0.6, 0.0);
        dm_data[3] = C64::new(0.4, 0.0);

        let squared = mul_yielding_hermitian(&dm_data, &dm_data, n);
        assert!((squared[0].re - 0.36).abs() < 1e-10);
        assert!((squared[3].re - 0.16).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__linear__hermitian_mul.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__hermitian_mul.rs bytes=8913 sha256=b11486cb508b32bade93d0f30845eb9732a0308fb33bddef97d555ac54316dae
//! Hermitian matrix multiplication kernels.
//!
//! Density matrices are Hermitian: ρ_ij = conj(ρ_ji).
//! Operations like ρ² and UρU† produce Hermitian results.
//! Exploiting this symmetry saves ~50% of the arithmetic.
//!
//! Two implementations:
//! - `mul_yielding_hermitian` — upper-triangle kernel (simple, correct)
//! - `mul_yielding_hermitian_blocked` — cache-tiled kernel (fast for d > ~32)
//!
//! # WARNING
//! These functions ASSUME the theoretical result of `A * B` is a Hermitian matrix.
//! This only holds true if A and B commute, or under specific operations like U ρ U†.
//! Do NOT use for general matrix multiplication.

use super::complex::C64;

// ============================================================================
// Hermitian multiply: compute only upper triangle, mirror via conjugation
// ============================================================================

/// Hermitian matrix multiplication: C = A · B where the result is Hermitian.
///
/// Computes only the upper triangle (j ≥ i) and fills the lower triangle
/// by conjugate symmetry: C_ji = conj(C_ij).
///
/// Cost: ~n³/2 complex multiplications instead of n³.
///
/// Precondition: A and B are n×n row-major. Result C is Hermitian.
/// This is valid when the product is known to be Hermitian (e.g., ρ²).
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

/// Hermitian self-multiply: ρ² = ρ · ρ. Always Hermitian.
///
/// This is the most common case in density matrix work.
pub fn hermitian_square(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian(rho, rho, n)
}

/// Hermitian conjugation: C = U · A · U†.
///
/// Result is Hermitian when A is Hermitian. This is the standard form
/// for quantum evolution: ρ' = U ρ U†.
///
/// We compute the full product since U is not necessarily Hermitian,
/// but exploit the fact that the result is Hermitian.
pub fn hermitian_conjugation(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    // Step 1: tmp = A * U^dagger
    let tmp: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            (0..n)
                .map(|k| a[i * n + k] * u[j * n + k].conj()) // U^dagger[k,j] = conj(U[j,k])
                .fold(C64::ZERO, |acc, x| acc + x)
        })
        .collect();

    // Step 2: C = U * tmp, upper triangle only (result is Hermitian)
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

// ============================================================================
// Block-Hermitian multiplication (cache-tiled)
// ============================================================================

/// Block size for tiled multiplication.
///
/// 32 means 32×32 tiles = 32×32×16 = 16KB per tile.
/// Fits comfortably in L1 cache (typically 32-64KB).
const BLOCK_SIZE: usize = 32;

/// Block-Hermitian matrix multiplication: C = A · B (result Hermitian).
///
/// Processes the matrix in B×B tiles for cache locality.
/// Each tile computes a partial contribution to C_ij, and
/// we only compute tiles in the upper triangle of the result.
///
/// For n > ~32, this is significantly faster than the naive kernel
/// due to reduced cache misses.
///
/// Performance model:
/// - Naive: ~n³/2 muls, but O(n³) cache misses
/// - Blocked: ~n³/2 muls, but O(n³/B) cache misses
///
/// | n | naive cache misses | blocked (B=32) |
/// |---|-------------------|----------------|
/// | 64 | ~262K | ~8K |
/// | 128 | ~2.1M | ~66K |
/// | 256 | ~16.8M | ~524K |
pub fn mul_yielding_hermitian_blocked(a: &[C64], b: &[C64], n: usize) -> Vec<C64> {
    // Fall back to naive for small matrices
    if n <= BLOCK_SIZE {
        return mul_yielding_hermitian(a, b, n);
    }

    let bs = BLOCK_SIZE;
    let n_blocks = (n + bs - 1) / bs;

    // Tile over (i_block, j_block, k_block)
    // Only compute upper-triangle tiles: j_block >= i_block
    let c = (0..n_blocks)
        .flat_map(|ib| (ib..n_blocks).map(move |jb| (ib, jb)))
        .fold(vec![C64::ZERO; n * n], |mut c, (ib, jb)| {
            let i_start = ib * bs;
            let i_end = (i_start + bs).min(n);
            let j_start = jb * bs;
            let j_end = (j_start + bs).min(n);

            // Accumulate contributions from all k-blocks
            (0..n_blocks).for_each(|kb| {
                let k_start = kb * bs;
                let k_end = (k_start + bs).min(n);

                // Micro-kernel: C[i_start..i_end, j_start..j_end] +=
                //               A[i_start..i_end, k_start..k_end] *
                //               B[k_start..k_end, j_start..j_end]
                (i_start..i_end).for_each(|i| {
                    // For diagonal blocks, only compute upper triangle
                    let j_lo = if ib == jb { i } else { j_start };

                    (j_lo..j_end).for_each(|j| {
                        let sum = (k_start..k_end)
                            .map(|k| a[i * n + k] * b[k * n + j])
                            .fold(C64::ZERO, |acc, x| acc + x);
                        c[i * n + j] += sum;
                    });
                });
            });

            // Mirror the upper-triangle tile to the lower triangle
            if ib != jb {
                (i_start..i_end)
                    .flat_map(|i| (j_start..j_end).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        c[j * n + i] = c[i * n + j].conj();
                    });
            } else {
                // Diagonal block: mirror within the block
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

/// Block-Hermitian self-multiply: ρ² with cache tiling.
pub fn hermitian_square_blocked(rho: &[C64], n: usize) -> Vec<C64> {
    mul_yielding_hermitian_blocked(rho, rho, n)
}

/// Block-Hermitian conjugation: C = U · A · U† with cache tiling.
pub fn hermitian_conjugation_blocked(u: &[C64], a: &[C64], n: usize) -> Vec<C64> {
    if n <= BLOCK_SIZE {
        return hermitian_conjugation(u, a, n);
    }

    // Step 1: tmp = A * U^dagger (full multiply, O(n^3))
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

    // Step 2: C = U * tmp, upper-triangle blocked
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__hermitian_mul.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hermitian_mul.rs bytes=5113 sha256=ace6268e93a08557361d0140768f205f6b010a6423dc5c15b09f037de5116c9e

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__hermitian_mul.rs
