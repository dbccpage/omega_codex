//! DER-11504. The least number of phase units per turn is forced; the coefficient phase is not.
//!
//! Lean module mirrored: `PhaseKernels.HbarTurnQuantum` (`core_force`, `forced_denominator`,
//! `least_units`, `attained`, `relabel_WD`, `relabel_Orth`, `relabel_readout`,
//! `units_not_forced`, `coefficient_phase_not_forced`). Kernel on `Z/N`:
//! `K(x, y) = zeta_M^(A (y - x)^2)`. Mass keeping: `K K† = N I`, decided exactly in
//! `Z[zeta_M]` by reduction modulo `Phi_M`.

use super::ring::{gcd, vanishes};

/// `WD`: the cost `A d^2 mod M` is well defined on `Z/N`.
pub fn well_defined(n: u64, m: u64, a: u64) -> bool {
    (0..m.max(n)).all(|d| (a * ((d + n) * (d + n) - d * d)) % m == 0)
}

/// `Orth`: no `0 < u < N` has `M | 2 A u`.
pub fn orth(n: u64, m: u64, a: u64) -> bool {
    (1..n).all(|u| (2 * a * u) % m != 0)
}

/// `D(N)`: `N` for odd `N`, `2 N` for even `N`.
pub fn least_units(n: u64) -> u64 {
    if n % 2 == 1 {
        n
    } else {
        2 * n
    }
}

/// `K K† = N I` in `Z[zeta_M]`, every off-diagonal pairing reduced modulo `Phi_M = phi`.
pub fn mass_keeping(n: u64, m: u64, a: u64, phi: &[i64]) -> bool {
    let cost = |r: u64| (a * r * r) % m;
    for x in 0..n {
        for y in 0..n {
            if x == y {
                continue;
            }
            let mut h = vec![0i64; m as usize];
            for d in 0..n {
                let rx = (d + n - x) % n;
                let ry = (d + n - y) % n;
                h[((cost(rx) + m - cost(ry)) % m) as usize] += 1;
            }
            if !vanishes(&h, phi) {
                return false;
            }
        }
    }
    true
}

/// The reduced fraction of a turn carried by displacement `d`: `A d^2 / M` in lowest terms.
pub fn readout(m: u64, a: u64, d: u64) -> (u64, u64) {
    let r = a * d * d % m;
    let g = gcd(r, m);
    (r / g, m / g)
}
