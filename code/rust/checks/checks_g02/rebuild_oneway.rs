//! Finite sample of N8: the least edge on two named points is one-way exactly when
//! the points differ.
//!
//! Comparison class: the four pairs of endpoints in `Fin 2`. The least relation holds
//! at `(a, b)` and nowhere else. This sweep is not a minimum: no cost measure is
//! fixed, and it does not replace the Lean statement on an arbitrary carrier.

fn least_holds(a: u8, b: u8, x: u8, y: u8) -> bool {
    x == a && y == b
}

fn oneway(a: u8, b: u8) -> bool {
    least_holds(a, b, a, b) && !least_holds(a, b, b, a)
}

/// One bit per pair `(a, b)` in `Fin 2`, in order `00, 01, 10, 11`.
/// The bit is set exactly when the least edge is one-way.
pub fn least_edge_oneway_on_fin2() -> [bool; 4] {
    let mut out = [false; 4];
    let mut i = 0;
    for a in 0u8..2 {
        for b in 0u8..2 {
            out[i] = oneway(a, b);
            i += 1;
        }
    }
    out
}
