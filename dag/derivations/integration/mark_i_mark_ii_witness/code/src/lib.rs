//! Finite checks for the Mark I / Mark II exhibit.
//!
//! Carriers are `u8` values 0 and 1, or Boolean assignments. No floating
//! point is used. A passing test checks that scope only.

/// Oriented instance: the only related ordered pair is `(0, 1)`.
pub fn pair(x: u8, y: u8) -> bool {
    x == 0 && y == 1
}

pub fn sym(x: u8, y: u8) -> bool {
    pair(x, y) || pair(y, x)
}

pub fn self_loop(x: u8, y: u8) -> bool {
    x == 0 && y == 0
}

pub fn loop_only(x: u8, y: u8) -> bool {
    self_loop(x, y)
}

/// Poles are `(incidence, side)`, each in `{0, 1}`. The filler is the pole.
pub fn poles() -> [(u8, u8); 4] {
    [(0, 0), (0, 1), (1, 0), (1, 1)]
}

pub fn bridges(p1: bool, p2: bool, p3: bool, p4: bool, c: bool, d: bool) -> bool {
    (!p1 || !p2 || c) && (!c || !p3 || d) && (!d || !p4)
}

pub fn all_four(p1: bool, p2: bool, p3: bool, p4: bool) -> bool {
    p1 && p2 && p3 && p4
}
