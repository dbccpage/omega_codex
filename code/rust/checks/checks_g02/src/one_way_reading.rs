//! Finite sample of the one-way reading `O` on the named fixtures of DER-705.
//!
//! Comparison class for the sweep: the 16 relations on `Fin 2`, endpoints fixed at
//! `0` and `1`, empty retention, protection and admitted family. That sweep is not a
//! minimum: no cost measure is fixed. The named fixtures are the carriers used by the
//! Lean countermodels. `E` on the empty family is endpoint inequality, and one constant
//! merger erases every pair. Locatedness of an explicit finite table is the table itself.

/// Relation on `n` points, bit `x * n + y`.
#[derive(Clone, Copy)]
struct Fix {
    n: u8,
    rel: u16,
    a: u8,
    b: u8,
    ret: bool,
    prot: bool,
    merger: bool,
}

fn holds(s: Fix, x: u8, y: u8) -> bool {
    s.rel & (1u16 << (x * s.n + y)) != 0
}

fn irrefl(s: Fix) -> bool {
    (0..s.n).all(|x| !holds(s, x, x))
}

fn symm(s: Fix) -> bool {
    (0..s.n).all(|x| (0..s.n).all(|y| !holds(s, x, y) || holds(s, y, x)))
}

fn cotrans(s: Fix) -> bool {
    (0..s.n).all(|x| {
        (0..s.n).all(|y| {
            !holds(s, x, y) || (0..s.n).all(|z| holds(s, x, z) || holds(s, z, y))
        })
    })
}

fn one_way(s: Fix) -> bool {
    holds(s, s.a, s.b) && !holds(s, s.b, s.a)
}

fn witnessed(s: Fix) -> bool {
    holds(s, s.a, s.b)
}

fn pointed_irrefl(s: Fix) -> bool {
    witnessed(s) && irrefl(s)
}

fn endpoints_differ(s: Fix) -> bool {
    s.a != s.b
}

/// `E` on these fixtures: empty family keeps distinct endpoints; a constant merger does not.
fn irreducible(s: Fix) -> bool {
    !s.merger && endpoints_differ(s)
}

/// `(implications that hold on every Fin-2 relation, countermodels found on the named fixtures)`.
///
/// Implication bits, in order: `O → W`, `O → D`, `O → ¬Bs`.
/// Countermodel bits, in order: `O` vs `A, Bs, Bc, Bl, C, E, F`, then
/// `W, A, Bs, Bc, Bl, C, D, E, F` vs `O`.
pub fn one_way_cell_census() -> ([bool; 3], [bool; 16]) {
    let mut imp = [true; 3];
    for code in 0u16..16 {
        let s = Fix { n: 2, rel: code, a: 0, b: 1, ret: false, prot: false, merger: false };
        if one_way(s) {
            imp[0] &= witnessed(s);
            imp[1] &= endpoints_differ(s);
            imp[2] &= !symm(s);
        }
    }
    let d2 = 0b0010;
    let s2 = 0b0110;
    let loop_r = 0b1010;
    let o_loop = Fix { n: 2, rel: loop_r, a: 0, b: 1, ret: false, prot: false, merger: false };
    let d2_bare = Fix { n: 2, rel: d2, a: 0, b: 1, ret: false, prot: false, merger: false };
    let d2_merged = Fix { n: 2, rel: d2, a: 0, b: 1, ret: false, prot: false, merger: true };
    let s2_bare = Fix { n: 2, rel: s2, a: 0, b: 1, ret: false, prot: false, merger: false };
    let s2_prot = Fix { n: 2, rel: s2, a: 0, b: 1, ret: true, prot: true, merger: false };
    let unit_bare = Fix { n: 1, rel: 0b1, a: 0, b: 0, ret: false, prot: false, merger: false };
    let unit_full = Fix { n: 1, rel: 0b1, a: 0, b: 0, ret: true, prot: true, merger: false };
    let empty = Fix { n: 2, rel: 0, a: 0, b: 1, ret: false, prot: false, merger: false };
    let bs = |s: Fix| pointed_irrefl(s) && symm(s);
    let bc = |s: Fix| pointed_irrefl(s) && cotrans(s);
    // An explicit finite table is its own locatedness witness, so Bl is pointed irreflexivity.
    let bl = pointed_irrefl;
    let c = |s: Fix| witnessed(s) && s.prot;
    let f = |s: Fix| pointed_irrefl(s) && s.ret && s.prot;
    let cms = [
        one_way(o_loop) && !pointed_irrefl(o_loop),
        one_way(d2_bare) && !bs(d2_bare),
        one_way(o_loop) && !bc(o_loop),
        one_way(o_loop) && !bl(o_loop),
        one_way(d2_bare) && !c(d2_bare),
        one_way(d2_merged) && !irreducible(d2_merged),
        one_way(d2_bare) && !f(d2_bare),
        witnessed(unit_bare) && !one_way(unit_bare),
        pointed_irrefl(s2_bare) && !one_way(s2_bare),
        bs(s2_bare) && !one_way(s2_bare),
        bc(s2_bare) && !one_way(s2_bare),
        bl(s2_bare) && !one_way(s2_bare),
        c(unit_full) && !one_way(unit_full),
        endpoints_differ(empty) && !one_way(empty),
        irreducible(empty) && !one_way(empty),
        f(s2_prot) && !one_way(s2_prot),
    ];
    (imp, cms)
}
