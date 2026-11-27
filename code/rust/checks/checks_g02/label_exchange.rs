//! Finite sample of end-label exchange on three incidences.
//!
//! Poles are `2 * i + b` with `b` in `{0, 1}`. A presentation is satisfiable when
//! uniting the links does not put both poles of one incidence in one class.
//! Each of the eight exchanges chooses, at each incidence, the identity or the swap.
//! The three-link obstruction stays unsatisfiable and the two-link subfamily stays
//! satisfiable. This sweep is not a minimum: no cost measure is fixed.

fn find(parent: &mut [u8; 6], mut x: u8) -> u8 {
    while parent[x as usize] != x {
        let p = parent[x as usize];
        parent[x as usize] = parent[p as usize];
        x = parent[x as usize];
    }
    x
}

fn unite(parent: &mut [u8; 6], a: u8, b: u8) {
    let ra = find(parent, a);
    let rb = find(parent, b);
    if ra != rb {
        parent[rb as usize] = ra;
    }
}

fn renamed(pole: u8, mask: u8) -> u8 {
    let i = pole / 2;
    let b = pole % 2;
    let bit = (mask >> i) & 1;
    2 * i + (b ^ bit)
}

fn satisfiable(links: &[(u8, u8)], mask: u8) -> bool {
    let mut parent = [0, 1, 2, 3, 4, 5];
    for &(a, b) in links {
        unite(&mut parent, renamed(a, mask), renamed(b, mask));
    }
    (0..3).all(|i| find(&mut parent, 2 * i) != find(&mut parent, 2 * i + 1))
}

/// Eight bits for the obstruction, then eight for the two-link subfamily.
/// Each block is the exchange mask `0..8`.
pub fn label_exchange_census() -> [bool; 16] {
    let obstruction = [(0, 2), (2, 4), (4, 1)];
    let two_link = [(0, 2), (2, 4)];
    let mut out = [false; 16];
    for mask in 0..8u8 {
        out[mask as usize] = satisfiable(&obstruction, mask);
        out[8 + mask as usize] = satisfiable(&two_link, mask);
    }
    out
}
