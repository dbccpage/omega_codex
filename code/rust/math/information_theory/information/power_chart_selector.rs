//! DER-12300. Which power chart keeps weight under two-sector mixing.
//!
//! Lean module mirrored: `WitnessedDifference.PowerChartSelector`
//! (`fm/lean/Math/WitnessedDifference/PowerChartSelector.lean`): `absPow`, `G`, `KeepsWeightAt`,
//! `selector`, `keeping_forces_scale_two`, `zero_exponent_keeps`, `zero_weights_keep`,
//! `swap_keeps`, `mix_not_onto`, `c4_parseval`, `c4_l1_not_scaled`.
//!
//! Legacy source: new, no legacy Rust source. Milestone 3, sub-derivation 3.6 of
//! `dag/derivations/08_spine/milestones/top_ten_milestones.md`.
//!
//! Integers only. The functions decide weight keeping on every state with entries in
//! `-bound..=bound`, which is a finite check and not the property on all integer states.
//! A mechanised mirror on finite instances, not a proof.

const OUT_OF_RANGE: &str =
    "power_chart_selector: exact value out of the i64/i128 range (no verdict)";

fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

/// Lean `absPow`: `|x|^p`.
pub fn abs_pow(x: i64, p: u32) -> i128 {
    ck((x.unsigned_abs() as i128).checked_pow(p))
}

/// Lean `G`: the weighted power gauge on two sectors.
pub fn chart(w0: i64, w1: i64, p: u32, a: i64, b: i64) -> i128 {
    let left = (w0 as i128).checked_mul(abs_pow(a, p));
    let right = (w1 as i128).checked_mul(abs_pow(b, p));
    ck(left.and_then(|l| l.checked_add(right?)))
}

/// The two-sector exchange `(a, b) -> (a + b, a - b)`.
pub fn mix(a: i64, b: i64) -> (i64, i64) {
    (ck(a.checked_add(b)), ck(a.checked_sub(b)))
}

/// The swap `(a, b) -> (b, a)`.
pub fn swap(a: i64, b: i64) -> (i64, i64) {
    (b, a)
}

/// Lean `KeepsWeightAt` for the map `m`, on the box `-bound..=bound` squared.
pub fn keeps_weight_at(m: fn(i64, i64) -> (i64, i64), w0: i64, w1: i64, p: u32, c: i64, bound: i64) -> bool {
    if bound < 0 {
        return true;
    }
    let neg = -bound;
    (neg..=bound).all(|a| {
        (neg..=bound).all(|b| {
            let (x, y) = m(a, b);
            chart(w0, w1, p, x, y) == ck((c as i128).checked_mul(chart(w0, w1, p, a, b)))
        })
    })
}

/// The scales in `-cmax..=cmax` at which the chart keeps weight under `m` on the box.
pub fn keeping_scales(m: fn(i64, i64) -> (i64, i64), w0: i64, w1: i64, p: u32, cmax: i64, bound: i64) -> Vec<i64> {
    if cmax < 0 {
        return Vec::new();
    }
    let neg = -cmax;
    (neg..=cmax).filter(|&c| keeps_weight_at(m, w0, w1, p, c, bound)).collect()
}

/// Lean `mix_not_onto`, on the box: no state maps to `(1, 0)`.
pub fn unit_has_preimage(bound: i64) -> bool {
    if bound < 0 {
        return false;
    }
    let neg = -bound;
    (neg..=bound).any(|a| (neg..=bound).any(|b| mix(a, b) == (1, 0)))
}

/// A Gaussian integer `(re, im)`.
pub type Gi = (i64, i64);

fn gi_add(x: Gi, y: Gi) -> Gi {
    (ck(x.0.checked_add(y.0)), ck(x.1.checked_add(y.1)))
}

/// Multiplication by `i^k`.
fn gi_rot(x: Gi, k: usize) -> Gi {
    match k % 4 {
        0 => x,
        1 => (ck(x.1.checked_neg()), x.0),
        2 => (ck(x.0.checked_neg()), ck(x.1.checked_neg())),
        _ => (x.1, ck(x.0.checked_neg())),
    }
}

/// Squared modulus.
pub fn gi_norm(x: Gi) -> i128 {
    let r2 = (x.0.unsigned_abs() as u128) * (x.0.unsigned_abs() as u128);
    let i2 = (x.1.unsigned_abs() as u128) * (x.1.unsigned_abs() as u128);
    ck(r2.checked_add(i2).and_then(|v| i128::try_from(v).ok()))
}

/// The four-point character transform with phase `i`: `F k = sum_j i^(j k) x_j`
/// (Lean `F0`..`F3`).
pub fn c4_transform(x: [Gi; 4]) -> [Gi; 4] {
    let mut out = [(0, 0); 4];
    for (k, o) in out.iter_mut().enumerate() {
        for (j, xj) in x.iter().enumerate() {
            *o = gi_add(*o, gi_rot(*xj, j * k));
        }
    }
    out
}

/// Every four-point Gaussian state with real and imaginary parts in `-bound..=bound`.
pub fn c4_box(bound: i64) -> Vec<[Gi; 4]> {
    if bound < 0 {
        return Vec::new();
    }
    let neg = -bound;
    let r: Vec<i64> = (neg..=bound).collect();
    let mut gis = Vec::new();
    for &a in &r {
        for &b in &r {
            gis.push((a, b));
        }
    }
    let mut out = Vec::new();
    for &x0 in &gis {
        for &x1 in &gis {
            for &x2 in &gis {
                for &x3 in &gis {
                    out.push([x0, x1, x2, x3]);
                }
            }
        }
    }
    out
}

/// Sum of squared moduli.
pub fn c4_norm(x: [Gi; 4]) -> i128 {
    ck(x.iter().try_fold(0i128, |acc, g| acc.checked_add(gi_norm(*g))))
}

/// L1 of the real parts.
pub fn c4_re_l1(x: [Gi; 4]) -> i128 {
    x.iter().map(|g| g.0.unsigned_abs() as i128).sum()
}
