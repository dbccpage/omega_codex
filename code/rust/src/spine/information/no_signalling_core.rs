//! Bipartite no-signalling marginals, PR-box nonlocality, and signalling contrast (`DER-12611`).
//!
//! Mirrors `lean4/WitnessedDifference/NoSignallingCore.lean`:
//! - exact unnormalized integer weight tables `W(a, b | x, y)` (`a, b, x, y in {0, 1}`) with uniform
//!   setting total `D > 0` (representing `P = W / D`);
//! - Alice/Bob marginal independence (`NoSignalling`);
//! - local product strategies always satisfy `NoSignalling` and `CHSH <= 2 * D` across all `16`
//!   deterministic `(f_A(x), f_B(y))` tables;
//! - Popescu-Rohrlich box `W(a, b | x, y) = 1` iff `a xor b == x & y` (`D = 2`): satisfies
//!   `NoSignalling` and achieves `CHSH = 4 * D` (`4` after dividing by `D = 2`);
//! - signalling control `W(a, b | x, y) = [a == y && b == 0]` (`D = 1`) violates Alice no-signalling.
//! Exact integer arithmetic only; zero floating point.

/// Bipartite binary correlation table `w[x][y][a][b]` (`x, y, a, b in {0, 1}`).
pub type BipartiteBox = [[[[i64; 2]; 2]; 2]; 2];

pub fn setting_total(w: &BipartiteBox, x: usize, y: usize) -> i64 {
    w[x][y][0][0] + w[x][y][0][1] + w[x][y][1][0] + w[x][y][1][1]
}

pub fn is_valid_box(w: &BipartiteBox) -> Option<i64> {
    let d = setting_total(w, 0, 0);
    if d <= 0 {
        return None;
    }
    for x in 0..2 {
        for y in 0..2 {
            if setting_total(w, x, y) != d {
                return None;
            }
            for a in 0..2 {
                for b in 0..2 {
                    if w[x][y][a][b] < 0 {
                        return None;
                    }
                }
            }
        }
    }
    Some(d)
}

pub fn alice_marginal(w: &BipartiteBox, a: usize, x: usize, y: usize) -> i64 {
    w[x][y][a][0] + w[x][y][a][1]
}

pub fn bob_marginal(w: &BipartiteBox, b: usize, x: usize, y: usize) -> i64 {
    w[x][y][0][b] + w[x][y][1][b]
}

pub fn satisfies_no_signalling(w: &BipartiteBox) -> bool {
    let alice_ok = (0..2).all(|x| (0..2).all(|a| alice_marginal(w, a, x, 0) == alice_marginal(w, a, x, 1)));
    let bob_ok = (0..2).all(|y| (0..2).all(|b| bob_marginal(w, b, 0, y) == bob_marginal(w, b, 1, y)));
    alice_ok && bob_ok
}

/// Unnormalized correlator `E(x, y) * D = W(0,0|x,y) + W(1,1|x,y) - W(0,1|x,y) - W(1,0|x,y)`.
pub fn correlator_num(w: &BipartiteBox, x: usize, y: usize) -> i64 {
    w[x][y][0][0] + w[x][y][1][1] - w[x][y][0][1] - w[x][y][1][0]
}

/// Unnormalized CHSH score `(E(0,0) + E(0,1) + E(1,0) - E(1,1)) * D`.
pub fn chsh_num(w: &BipartiteBox) -> i64 {
    correlator_num(w, 0, 0)
        + correlator_num(w, 0, 1)
        + correlator_num(w, 1, 0)
        - correlator_num(w, 1, 1)
}

/// Popescu-Rohrlich box (`D = 2`): `W(a, b | x, y) = 1` iff `(a ^ b) == (x & y)`.
pub fn pr_box() -> BipartiteBox {
    let mut w = [[[[0i64; 2]; 2]; 2]; 2];
    for x in 0..2 {
        for y in 0..2 {
            for a in 0..2 {
                for b in 0..2 {
                    if (a ^ b) == (x & y) {
                        w[x][y][a][b] = 1;
                    }
                }
            }
        }
    }
    w
}

/// Signalling box (`D = 1`): Alice's output `a` equals Bob's remote setting `y`, `b == 0`.
pub fn signalling_box() -> BipartiteBox {
    let mut w = [[[[0i64; 2]; 2]; 2]; 2];
    for x in 0..2 {
        for y in 0..2 {
            w[x][y][y][0] = 1;
        }
    }
    w
}

/// Deterministic local strategy indexed by `mask in 0..16` (`a(0), a(1), b(0), b(1)` bits), `D = 1`.
pub fn deterministic_local_box(mask: u8) -> BipartiteBox {
    let a_fn = |x: usize| -> usize { ((mask >> x) & 1) as usize };
    let b_fn = |y: usize| -> usize { ((mask >> (2 + y)) & 1) as usize };
    let mut w = [[[[0i64; 2]; 2]; 2]; 2];
    for x in 0..2 {
        for y in 0..2 {
            w[x][y][a_fn(x)][b_fn(y)] = 1;
        }
    }
    w
}
