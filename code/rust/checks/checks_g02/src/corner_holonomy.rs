//! Finite mirror of DER-11301 (`WitnessedDifference.CornerHolonomy`): integer 3 × 3 frame maps
//! carried around a cube corner, a fold point, and two hinges.

/// A 3 × 3 integer matrix, row major.
pub type M3 = [[i64; 3]; 3];

pub const ONE: M3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
/// Quarter turn about the `z` line: `e_x ↦ e_y`.
pub const QZ: M3 = [[0, -1, 0], [1, 0, 0], [0, 0, 1]];
/// Quarter turn about the `x` line: `e_y ↦ e_z`.
pub const QX: M3 = [[1, 0, 0], [0, 0, -1], [0, 1, 0]];
/// Quarter turn about the `y` line: `e_z ↦ e_x`.
pub const QY: M3 = [[0, 0, 1], [0, 1, 0], [-1, 0, 0]];

/// `a · b` (apply `b` first), checked.
pub fn mul(a: &M3, b: &M3) -> Option<M3> {
    let mut c = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            let mut s: i64 = 0;
            for k in 0..3 {
                s = s.checked_add(a[i][k].checked_mul(b[k][j])?)?;
            }
            c[i][j] = s;
        }
    }
    Some(c)
}

pub fn transpose(a: &M3) -> M3 {
    let mut t = [[0i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            t[i][j] = a[j][i];
        }
    }
    t
}

pub fn act(a: &M3, v: [i64; 3]) -> Option<[i64; 3]> {
    let mut w = [0i64; 3];
    for i in 0..3 {
        let mut s: i64 = 0;
        for k in 0..3 {
            s = s.checked_add(a[i][k].checked_mul(v[k])?)?;
        }
        w[i] = s;
    }
    Some(w)
}

pub fn det(a: &M3) -> Option<i64> {
    let m = |p: i64, q: i64| p.checked_mul(q);
    let c0 = m(a[1][1], a[2][2])?.checked_sub(m(a[1][2], a[2][1])?)?;
    let c1 = m(a[1][0], a[2][2])?.checked_sub(m(a[1][2], a[2][0])?)?;
    let c2 = m(a[1][0], a[2][1])?.checked_sub(m(a[1][1], a[2][0])?)?;
    m(a[0][0], c0)?.checked_sub(m(a[0][1], c1)?)?.checked_add(m(a[0][2], c2)?)
}

/// Orthogonal with determinant one.
pub fn is_turn(a: &M3) -> bool {
    mul(&transpose(a), a) == Some(ONE) && det(a) == Some(1)
}

/// Holonomy around the corner `(1, 1, 1)` based on the face `x = 1`.
pub fn corner_holonomy() -> Option<M3> {
    mul(&QY, &mul(&QX, &QZ)?)
}

/// Least `k` in `1..=limit` with `a^k = 1`.
pub fn order(a: &M3, limit: u32) -> Option<u32> {
    let mut p = *a;
    for k in 1..=limit {
        if p == ONE {
            return Some(k);
        }
        p = mul(&p, a)?;
    }
    None
}

/// Every product of `gens` (the empty product included), found by closing `{1}` under left
/// multiplication; `None` on overflow or if more than `limit` maps appear.
pub fn generated(gens: &[M3], limit: usize) -> Option<Vec<M3>> {
    let mut found = vec![ONE];
    let mut next = 0;
    while next < found.len() {
        let a = found[next];
        next += 1;
        for g in gens {
            let p = mul(g, &a)?;
            if !found.contains(&p) {
                if found.len() == limit {
                    return None;
                }
                found.push(p);
            }
        }
    }
    Some(found)
}
