//! CUDA proposer for mod-p rank certificates (feature `cuda`).
//!
//! **Experimental.** This path is compile-checked only; it has not yet run on
//! hardware. Its certificates are host-checked like any other engine's, so a
//! wrong kernel yields `CertificateRejected`, never a wrong `Certified`.
//!
//! The device runs the same Gauss-Jordan elimination on `[A | I_m]` as
//! [`crate::modp::reduce_augmented_cpu`]: pivot on the lowest-index row with a
//! nonzero entry, normalise, clear the column in every other row. All arithmetic
//! is `u32` residues with `u64` products (`p < 2^31`), so there is no rounding.
//! The device result is turned into a certificate on the host and checked there;
//! a wrong kernel can only produce a rejected certificate.
//!
//! v0 keeps one host round trip per column (the pivot row index). That is
//! simple and correct, not fast; it is the baseline the bench measures.

use crate::error::{AtpuError, RefusalReason};
use crate::matrix::IntMatrix;
use crate::modp::{
    admit_modulus, certificate_from_rref, dense_entries_admitted, ModPRankCertificate, RankEngine,
};
use crate::vm::AtpuBudget;
use cudarc::driver::{CudaContext, CudaFunction, CudaStream, LaunchConfig, PushKernelArg};
use cudarc::nvrtc::compile_ptx;
use std::sync::Arc;

pub const KERNEL_SOURCE: &str = r#"
extern "C" __global__ void atpu_find_pivot(const unsigned int* m, unsigned long long width, unsigned int rows,
                                           unsigned int start, unsigned int col, unsigned int* out) {
    unsigned int r = start + blockIdx.x * blockDim.x + threadIdx.x;
    if (r < rows && m[(unsigned long long)r * width + col] != 0u) { atomicMin(out, r); }
}

extern "C" __global__ void atpu_swap_rows(unsigned int* m, unsigned long long width, unsigned int a, unsigned int b) {
    unsigned long long j = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
    if (j < width) {
        unsigned long long ia = (unsigned long long)a * width + j, ib = (unsigned long long)b * width + j;
        unsigned int t = m[ia]; m[ia] = m[ib]; m[ib] = t;
    }
}

extern "C" __global__ void atpu_pivot_inverse(const unsigned int* m, unsigned long long width, unsigned int row,
                                              unsigned int col, unsigned int p, unsigned int* inv) {
    if (blockIdx.x == 0 && threadIdx.x == 0) {
        unsigned long long a = m[(unsigned long long)row * width + col], acc = 1ull % p, e = p - 2u;
        while (e > 0ull) { if (e & 1ull) acc = (acc * a) % p; a = (a * a) % p; e >>= 1; }
        inv[0] = (unsigned int)acc;
    }
}

extern "C" __global__ void atpu_scale_row(unsigned int* m, unsigned long long width, unsigned int row,
                                          const unsigned int* inv, unsigned int p) {
    unsigned long long j = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
    if (j < width) {
        unsigned long long i = (unsigned long long)row * width + j;
        m[i] = (unsigned int)(((unsigned long long)m[i] * inv[0]) % p);
    }
}

extern "C" __global__ void atpu_copy_column(const unsigned int* m, unsigned long long width, unsigned int rows,
                                            unsigned int col, unsigned int* f) {
    unsigned int r = blockIdx.x * blockDim.x + threadIdx.x;
    if (r < rows) { f[r] = m[(unsigned long long)r * width + col]; }
}

extern "C" __global__ void atpu_eliminate(unsigned int* m, unsigned long long width, unsigned int rows,
                                          unsigned int prow, const unsigned int* f, unsigned int p) {
    unsigned long long j = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
    unsigned int r = blockIdx.y * blockDim.y + threadIdx.y;
    if (r < rows && j < width && r != prow) {
        unsigned int fr = f[r];
        if (fr != 0u) {
            unsigned long long i = (unsigned long long)r * width + j;
            unsigned long long pv = m[(unsigned long long)prow * width + j];
            m[i] = (unsigned int)(((unsigned long long)m[i] + (unsigned long long)(p - fr) * pv) % p);
        }
    }
}
"#;

pub struct CudaEngine {
    stream: Arc<CudaStream>,
    device_name: String,
    find_pivot: CudaFunction,
    swap_rows: CudaFunction,
    pivot_inverse: CudaFunction,
    scale_row: CudaFunction,
    copy_column: CudaFunction,
    eliminate: CudaFunction,
}

fn backend(e: impl std::fmt::Display) -> AtpuError {
    AtpuError::Refused(RefusalReason::Backend {
        detail: e.to_string(),
    })
}

fn grid_1d(n: u64, block: u32) -> Result<LaunchConfig, AtpuError> {
    let blocks = n.div_ceil(u64::from(block));
    let blocks = u32::try_from(blocks.max(1)).map_err(backend)?;
    Ok(LaunchConfig {
        grid_dim: (blocks, 1, 1),
        block_dim: (block, 1, 1),
        shared_mem_bytes: 0,
    })
}

impl CudaEngine {
    /// Open device `ordinal`, compile the kernels with NVRTC and load them.
    pub fn new(ordinal: usize) -> Result<Self, AtpuError> {
        let ctx = CudaContext::new(ordinal).map_err(backend)?;
        let device_name = ctx.name().map_err(backend)?;
        let ptx = compile_ptx(KERNEL_SOURCE).map_err(backend)?;
        let module = ctx.load_module(ptx).map_err(backend)?;
        let f = |name: &str| module.load_function(name).map_err(backend);
        Ok(Self {
            stream: ctx.default_stream(),
            device_name,
            find_pivot: f("atpu_find_pivot")?,
            swap_rows: f("atpu_swap_rows")?,
            pivot_inverse: f("atpu_pivot_inverse")?,
            scale_row: f("atpu_scale_row")?,
            copy_column: f("atpu_copy_column")?,
            eliminate: f("atpu_eliminate")?,
        })
    }

    pub fn device_name(&self) -> &str {
        &self.device_name
    }

    /// Device elimination of `[A | I_m]`; returns the reduced matrix and the pivot columns.
    pub fn reduce_augmented(
        &self,
        a: &IntMatrix,
        p: u32,
    ) -> Result<(Vec<u32>, Vec<usize>), AtpuError> {
        let rows = u32::try_from(a.rows).map_err(backend)?;
        let cols = a.cols;
        let width_usize = cols + a.rows;
        let width = width_usize as u64;
        let res = a.residues(p);
        let mut host = vec![0u32; a.rows * width_usize];
        for r in 0..a.rows {
            host[r * width_usize..r * width_usize + cols]
                .copy_from_slice(&res[r * cols..(r + 1) * cols]);
            host[r * width_usize + cols + r] = 1 % p;
        }
        let s = &self.stream;
        let mut m = s.clone_htod(&host).map_err(backend)?;
        let mut out = s.alloc_zeros::<u32>(1).map_err(backend)?;
        let mut inv = s.alloc_zeros::<u32>(1).map_err(backend)?;
        let mut f = s.alloc_zeros::<u32>(a.rows.max(1)).map_err(backend)?;
        let row_cfg = grid_1d(width, 256)?;
        let col_cfg = grid_1d(u64::from(rows), 256)?;
        let elim_cfg = LaunchConfig {
            grid_dim: (
                row_cfg.grid_dim.0,
                u32::try_from(u64::from(rows).div_ceil(4).max(1)).map_err(backend)?,
                1,
            ),
            block_dim: (256, 4, 1),
            shared_mem_bytes: 0,
        };
        if elim_cfg.grid_dim.1 > 65_535 {
            return Err(AtpuError::BudgetExhausted {
                resource: "cuda_grid_rows".into(),
                limit: 65_535 * 4,
                required: u64::from(rows),
            });
        }
        let mut pivots = Vec::new();
        let mut r: u32 = 0;
        for c in 0..cols {
            if r == rows {
                break;
            }
            let col = u32::try_from(c).map_err(backend)?;
            s.memcpy_htod(&[u32::MAX], &mut out).map_err(backend)?;
            let remaining = u64::from(rows - r);
            let mut b = s.launch_builder(&self.find_pivot);
            b.arg(&m)
                .arg(&width)
                .arg(&rows)
                .arg(&r)
                .arg(&col)
                .arg(&mut out);
            // SAFETY: argument types and order match `atpu_find_pivot`; all indices are bounds-checked in the kernel.
            unsafe { b.launch(grid_1d(remaining, 256)?) }.map_err(backend)?;
            let piv = s.clone_dtoh(&out).map_err(backend)?[0];
            if piv == u32::MAX {
                continue;
            }
            if piv != r {
                let mut b = s.launch_builder(&self.swap_rows);
                b.arg(&mut m).arg(&width).arg(&piv).arg(&r);
                // SAFETY: as above, for `atpu_swap_rows`.
                unsafe { b.launch(row_cfg) }.map_err(backend)?;
            }
            let mut b = s.launch_builder(&self.pivot_inverse);
            b.arg(&m)
                .arg(&width)
                .arg(&r)
                .arg(&col)
                .arg(&p)
                .arg(&mut inv);
            // SAFETY: single-thread kernel; reads one in-bounds entry.
            unsafe { b.launch(grid_1d(1, 1)?) }.map_err(backend)?;
            let mut b = s.launch_builder(&self.scale_row);
            b.arg(&mut m).arg(&width).arg(&r).arg(&inv).arg(&p);
            // SAFETY: as above, for `atpu_scale_row`.
            unsafe { b.launch(row_cfg) }.map_err(backend)?;
            let mut b = s.launch_builder(&self.copy_column);
            b.arg(&m).arg(&width).arg(&rows).arg(&col).arg(&mut f);
            // SAFETY: as above, for `atpu_copy_column`.
            unsafe { b.launch(col_cfg) }.map_err(backend)?;
            let mut b = s.launch_builder(&self.eliminate);
            b.arg(&mut m).arg(&width).arg(&rows).arg(&r).arg(&f).arg(&p);
            // SAFETY: the factor column is copied before elimination, so no thread reads an entry another writes.
            unsafe { b.launch(elim_cfg) }.map_err(backend)?;
            pivots.push(c);
            r += 1;
        }
        let reduced = s.clone_dtoh(&m).map_err(backend)?;
        Ok((reduced, pivots))
    }
}

impl RankEngine for CudaEngine {
    fn name(&self) -> String {
        format!("cuda:{}", self.device_name)
    }

    fn rank_certificate(
        &self,
        a: &IntMatrix,
        p: u32,
        budget: &AtpuBudget,
    ) -> Result<ModPRankCertificate, AtpuError> {
        admit_modulus(p)?;
        dense_entries_admitted(a, budget)?;
        if a.rows == 0 || a.cols == 0 {
            return crate::modp::CpuEngine.rank_certificate(a, p, budget);
        }
        let (m, pivots) = self.reduce_augmented(a, p)?;
        Ok(certificate_from_rref(p, a.rows, a.cols, &m, pivots))
    }
}
