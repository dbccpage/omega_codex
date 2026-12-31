
## Decisions already made (follow these exactly; they override anything vaguer above)

- Points: the indices 0..n of an n x n Hermitian density matrix `rho` given by the caller (n = 28 in use).
- Cover: `U_i = {x : x == i or |rho[(i,x)]| >= mean + 0.5 * std}`, with mean and std taken over the magnitudes of all off-diagonal entries of `rho`.
- Nerve: a simplex is a set of distinct indices whose cover sets have a common point. Keep dimensions 0, 1 and 2.
- Coefficients: Z2. Implement delta0 and delta1 exactly, and compute dim H1 = dim ker delta1 - rank delta0 by Gaussian elimination over Z2.
- Obstruction: none when dim H1 = 0; otherwise one representative 1-cocycle that is not in the image of delta0. dim H1 may be larger than 1.
- Lie action: `apply_generator(k, t)` maps rho to U rho U^dagger with U = exp(-i t G_k), where G_k is the k-th generalised Gell-Mann matrix of size n, and then rebuilds the cover and nerve.
- The named topic adds no further requirement.
- Use only `std` and `nalgebra` 0.33. The file must compile as a crate root (`lib.rs`) with exactly this public API:

```rust
pub struct Lambda; // any private fields
impl Lambda {
    pub fn new(rho: nalgebra::DMatrix<nalgebra::Complex<f64>>) -> Self;
    pub fn h1_rank(&self) -> usize;
    pub fn obstruction(&self) -> Option<Vec<bool>>; // one entry per 1-simplex
    pub fn apply_generator(&self, k: usize, t: f64) -> Self;
}
```
