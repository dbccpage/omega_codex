//! DER-16209 (`BLOCHDECAY`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/BlochDecay.lean`.
//! The Lean file is not changed. `turn_length`, `step_dist`, `history_dist`,
//! `pauli_square`, `attenuation_bound`, and `decay_le_inv` stay there.
//! This census does not range over every rational frame or every attenuation.
//!
//! A vector is three reduced rationals. The dot product, the difference, and
//! the scale are the coordinate formulas. A frame is three vectors that are
//! orthonormal under that dot product. `turn` sends a vector to the linear
//! combination of the frame with those coordinates. `step` scales the turn by
//! `1 - p`. A history folds `step` from the left. Its attenuation is the
//! product of the factors `1 - p_i`, and the empty product is `1`. Squared
//! distance is the dot product of a difference with itself. The traceless
//! Bloch matrix has Gaussian entries `(z, 0)`, `(x, -y)`, `(x, y)`, and
//! `(-z, 0)`. No floating value is formed.
//!
//! Task: check `turn_length`. Comparison class: the identity frame and the
//! three single-axis sign flips, entries in `{-1, 0, 1}`; every vector whose
//! coordinates lie in `{-1, 0, 1}`. That is `4 * 27 = 108` rows. Cost measure:
//! one squared-length comparison on each row. A frame outside those four is
//! not a row. A coordinate outside `{-1, 0, 1}` is not a coordinate of a row.
//!
//! Task: check `step_dist`. Comparison class: those four frames, attenuation
//! factors in `{0, 1/2, 1}`, and every ordered pair of those vectors. That is
//! `4 * 3 * 27 * 27 = 8748` rows. Cost measure: one squared-distance
//! comparison on each row. A factor outside `{0, 1/2, 1}` is not a factor of
//! a row.
//!
//! Task: check `history_dist`. Comparison class: histories of length `0`
//! through `2` drawn from those frames and factors (`1 + 12 + 144 = 157`
//! histories) and every ordered pair of those vectors. That is
//! `157 * 27 * 27 = 114453` rows. Cost measure: one squared-distance
//! comparison on each row. A history of length `3` or greater is not a row.
//!
//! Task: check `pauli_square` on those vectors. Comparison class: the `27`
//! vectors, and the four boolean pairs of matrix indices on each vector
//! (`108` entries). Cost measure: four Gaussian entry equalities on each
//! vector. A vector outside the `27` is not a row.
//!
//! Task: check `decay_le_inv`. Comparison class: `p` in `{0, 1/2, 1}` and `t`
//! from `0` through `8` (`27` rows). Cost measure: one power `(1 - p)^t` and
//! one comparison with the reciprocal of `1 + t * p` on each row. An exponent
//! above `8` is not a row. A rate outside `{0, 1/2, 1}` is not a row.
//!
//! Task: check `attenuation_bound` when every factor lies between `p` and `1`.
//! Comparison class: for each `p` in `{0, 1/2, 1}`, every history of length
//! `0` through `2` drawn from the four frames and from the census factors
//! that lie between that `p` and `1`. The factor counts are `3`, `2`, and
//! `1`, so the histories are `157 + 73 + 21 = 251` rows. Cost measure: one
//! attenuation comparison on each row. A history whose factor is strictly
//! below `p` is not a row at that `p`. The six checks do not claim every
//! rational frame or every attenuation.
//!
//! The mathematical cost is the squared Bloch distance. The scalar cost is
//! the attenuation product.

use crate::ExactRat;

/// Longest history in the comparison class. The lengths are `0` through `2`.
pub const HISTORY_LEN_MAX: u32 = 2;

/// Greatest exponent in the decay comparison class. The exponents are `0` through `8`.
pub const EXPONENT_MAX: u32 = 8;

/// Number of census frames: the identity and the three single-axis sign flips.
pub const FRAME_COUNT: u32 = 4;

/// Coordinates of a census vector. The coordinates are `-1`, `0`, and `1`.
pub const COORDINATES: [i128; 3] = [-1, 0, 1];

/// One Bloch vector. Each coordinate is a reduced rational.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V {
    pub x: ExactRat,
    pub y: ExactRat,
    pub z: ExactRat,
}

impl V {
    pub fn from_coords(x: i128, y: i128, z: i128) -> Self {
        Self {
            x: ExactRat::from_int(x),
            y: ExactRat::from_int(y),
            z: ExactRat::from_int(z),
        }
    }
}

/// Three images of a rational orthogonal map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub a: V,
    pub b: V,
    pub c: V,
}

/// One history step: a frame and an attenuation factor.
pub type Event = (Frame, ExactRat);

/// Gaussian entry `(real, imag)`.
pub type Gaussian = (ExactRat, ExactRat);

/// Counts for the rows inside the comparison class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BlochCensus {
    pub frames: u32,
    pub gram_holds: u32,
    pub vectors: u32,
    pub factors: u32,
    pub histories: u32,
    pub turn_rows: u32,
    pub turn_holds: u32,
    pub step_rows: u32,
    pub step_holds: u32,
    pub history_rows: u32,
    pub history_holds: u32,
    pub pauli_rows: u32,
    pub pauli_holds: u32,
    pub pauli_entries: u32,
    pub pauli_entry_holds: u32,
    pub decay_rows: u32,
    pub decay_holds: u32,
    pub attenuation_rows: u32,
    pub attenuation_holds: u32,
    pub max_history_len: u32,
    pub max_exponent: u32,
    pub max_coord_abs: i128,
}

fn axis(sign: i128, slot: u8) -> V {
    let s = ExactRat::from_int(sign);
    let o = ExactRat::zero();
    match slot {
        0 => V { x: s, y: o, z: o },
        1 => V { x: o, y: s, z: o },
        2 => V { x: o, y: o, z: s },
        _ => unreachable!("axis slot"),
    }
}

/// The identity and the three single-axis sign flips.
pub fn census_frames() -> [Frame; 4] {
    [
        Frame { a: axis(1, 0), b: axis(1, 1), c: axis(1, 2) },
        Frame { a: axis(-1, 0), b: axis(1, 1), c: axis(1, 2) },
        Frame { a: axis(1, 0), b: axis(-1, 1), c: axis(1, 2) },
        Frame { a: axis(1, 0), b: axis(1, 1), c: axis(-1, 2) },
    ]
}

/// Attenuation factors `0`, `1/2`, and `1`, each already reduced.
pub fn census_factors() -> [ExactRat; 3] {
    [ExactRat::zero(), ExactRat::new_reduced(1, 2), ExactRat::one()]
}

/// `true` when `r` is one of `-1`, `0`, or `1`.
pub fn coordinate_in_census(r: ExactRat) -> bool {
    COORDINATES.iter().any(|&n| r == ExactRat::from_int(n))
}

/// `true` when every coordinate lies in `{-1, 0, 1}`.
pub fn vector_in_census(v: V) -> bool {
    coordinate_in_census(v.x) && coordinate_in_census(v.y) && coordinate_in_census(v.z)
}

/// `true` when `p` is `0`, `1/2`, or `1`.
pub fn factor_in_census(p: ExactRat) -> bool {
    census_factors().iter().any(|&q| p == q)
}

/// `true` when `f` is the identity or one single-axis sign flip.
pub fn frame_in_census(f: Frame) -> bool {
    census_frames().iter().any(|&g| f == g)
}

pub fn dot(u: V, v: V) -> ExactRat {
    u.x.mul(v.x).add(u.y.mul(v.y)).add(u.z.mul(v.z))
}

pub fn scale(a: ExactRat, v: V) -> V {
    V { x: a.mul(v.x), y: a.mul(v.y), z: a.mul(v.z) }
}

pub fn add(u: V, v: V) -> V {
    V { x: u.x.add(v.x), y: u.y.add(v.y), z: u.z.add(v.z) }
}

pub fn diff(u: V, v: V) -> V {
    V { x: u.x.sub(v.x), y: u.y.sub(v.y), z: u.z.sub(v.z) }
}

pub fn dist_sq(u: V, v: V) -> ExactRat {
    let d = diff(u, v);
    dot(d, d)
}

/// Six Gram equations: three squared lengths equal `1` and three dots equal `0`.
pub fn frame_orthonormal(f: Frame) -> bool {
    let one = ExactRat::one();
    let zero = ExactRat::zero();
    dot(f.a, f.a) == one
        && dot(f.b, f.b) == one
        && dot(f.c, f.c) == one
        && dot(f.a, f.b) == zero
        && dot(f.a, f.c) == zero
        && dot(f.b, f.c) == zero
}

pub fn turn(f: Frame, v: V) -> V {
    add(add(scale(v.x, f.a), scale(v.y, f.b)), scale(v.z, f.c))
}

pub fn step(f: Frame, p: ExactRat, v: V) -> V {
    scale(ExactRat::one().sub(p), turn(f, v))
}

pub fn history(events: &[Event], v: V) -> V {
    let mut u = v;
    for &(frame, p) in events {
        u = step(frame, p, u);
    }
    u
}

pub fn attenuation(events: &[Event]) -> ExactRat {
    let mut acc = ExactRat::one();
    for &(_, p) in events.iter().rev() {
        acc = ExactRat::one().sub(p).mul(acc);
    }
    acc
}

fn neg(r: ExactRat) -> ExactRat {
    ExactRat::zero().sub(r)
}

pub fn cmul(s: Gaussian, t: Gaussian) -> Gaussian {
    (s.0.mul(t.0).sub(s.1.mul(t.1)), s.0.mul(t.1).add(s.1.mul(t.0)))
}

pub fn cadd(s: Gaussian, t: Gaussian) -> Gaussian {
    (s.0.add(t.0), s.1.add(t.1))
}

pub fn pauli(v: V, i: bool, j: bool) -> Gaussian {
    let zero = ExactRat::zero();
    match (i, j) {
        (false, false) => (v.z, zero),
        (false, true) => (v.x, neg(v.y)),
        (true, false) => (v.x, v.y),
        (true, true) => (neg(v.z), zero),
    }
}

pub fn npow(a: ExactRat, n: u32) -> ExactRat {
    let mut acc = ExactRat::one();
    for _ in 0..n {
        acc = acc.mul(a);
    }
    acc
}

fn reciprocal_one_plus(p: ExactRat, t: u32) -> ExactRat {
    let denom = ExactRat::one().add(ExactRat::from_int(i128::from(t)).mul(p));
    ExactRat::one().div(denom).expect("1 + t * p is positive on a decay row")
}

pub fn turn_length_holds(f: Frame, v: V) -> bool {
    let image = turn(f, v);
    dot(image, image) == dot(v, v)
}

pub fn step_dist_holds(f: Frame, p: ExactRat, v: V, w: V) -> bool {
    let factor = ExactRat::one().sub(p);
    dist_sq(step(f, p, v), step(f, p, w)) == factor.mul(factor).mul(dist_sq(v, w))
}

pub fn history_dist_holds(events: &[Event], v: V, w: V) -> bool {
    let att = attenuation(events);
    dist_sq(history(events, v), history(events, w)) == att.mul(att).mul(dist_sq(v, w))
}

/// Number of the four boolean index pairs whose Pauli product matches `(v · v) I`.
pub fn pauli_entries_held(v: V) -> u32 {
    let length = dot(v, v);
    let zero = ExactRat::zero();
    let mut held = 0u32;
    for i in [false, true] {
        for j in [false, true] {
            let prod = cadd(cmul(pauli(v, i, false), pauli(v, false, j)), cmul(pauli(v, i, true), pauli(v, true, j)));
            let expected = if i == j { (length, zero) } else { (zero, zero) };
            if prod == expected {
                held += 1;
            }
        }
    }
    held
}

pub fn pauli_square_holds(v: V) -> bool {
    pauli_entries_held(v) == 4
}

pub fn decay_le_inv_holds(p: ExactRat, t: u32) -> bool {
    if p < ExactRat::zero() || p > ExactRat::one() {
        return false;
    }
    npow(ExactRat::one().sub(p), t) <= reciprocal_one_plus(p, t)
}

pub fn attenuation_bound_holds(events: &[Event], p: ExactRat) -> bool {
    if p > ExactRat::one() || events.iter().any(|&(_, q)| q < p || q > ExactRat::one()) {
        return false;
    }
    attenuation(events) <= npow(ExactRat::one().sub(p), events.len() as u32)
}

pub fn turn_row_in_census(f: Frame, v: V) -> bool {
    frame_in_census(f) && vector_in_census(v)
}

pub fn step_row_in_census(f: Frame, p: ExactRat, v: V, w: V) -> bool {
    frame_in_census(f) && factor_in_census(p) && vector_in_census(v) && vector_in_census(w)
}

pub fn history_row_in_census(events: &[Event], v: V, w: V) -> bool {
    events.len() <= HISTORY_LEN_MAX as usize
        && events.iter().all(|&(f, p)| frame_in_census(f) && factor_in_census(p))
        && vector_in_census(v)
        && vector_in_census(w)
}

pub fn decay_row_in_census(p: ExactRat, t: u32) -> bool {
    factor_in_census(p) && t <= EXPONENT_MAX
}

pub fn attenuation_row_in_census(events: &[Event], p: ExactRat) -> bool {
    factor_in_census(p)
        && events.len() <= HISTORY_LEN_MAX as usize
        && events.iter().all(|&(f, q)| frame_in_census(f) && factor_in_census(q) && q >= p && q <= ExactRat::one())
}

/// Vectors with each coordinate in `{-1, 0, 1}`. There are `27`.
pub fn census_vectors() -> Vec<V> {
    let mut out = Vec::with_capacity(27);
    for &x in &COORDINATES {
        for &y in &COORDINATES {
            for &z in &COORDINATES {
                out.push(V::from_coords(x, y, z));
            }
        }
    }
    out
}

fn factors_from(p: ExactRat) -> Vec<ExactRat> {
    census_factors().into_iter().filter(|&q| q >= p && q <= ExactRat::one()).collect()
}

fn each_history(frames: &[Frame], factors: &[ExactRat], mut body: impl FnMut(&[Event])) {
    body(&[]);
    let mut events = Vec::with_capacity(frames.len() * factors.len());
    for &frame in frames {
        for &factor in factors {
            events.push((frame, factor));
        }
    }
    for event in &events {
        body(std::slice::from_ref(event));
    }
    for &left in &events {
        for &right in &events {
            body(&[left, right]);
        }
    }
}

/// Closed count of histories of length `0` through `len_max` on `events` many steps.
pub fn histories_through_len(events: u32, len_max: u32) -> u32 {
    let mut total = 0u32;
    let mut power = 1u32;
    for _ in 0..=len_max {
        total += power;
        power = power.saturating_mul(events);
    }
    total
}

pub fn turn_class_rows() -> u32 {
    FRAME_COUNT * 27
}

pub fn step_class_rows() -> u32 {
    FRAME_COUNT * 3 * 27 * 27
}

pub fn history_class_rows() -> u32 {
    histories_through_len(FRAME_COUNT * 3, HISTORY_LEN_MAX) * 27 * 27
}

pub fn decay_class_rows() -> u32 {
    3 * (EXPONENT_MAX + 1)
}

pub fn attenuation_class_rows() -> u32 {
    histories_through_len(FRAME_COUNT * 3, HISTORY_LEN_MAX)
        + histories_through_len(FRAME_COUNT * 2, HISTORY_LEN_MAX)
        + histories_through_len(FRAME_COUNT * 1, HISTORY_LEN_MAX)
}

/// Census of the comparison class. A quarter-turn frame, coordinate `2`, factor `1/3`,
/// history length `3`, and exponent `9` are not visited.
pub fn rational_census() -> BlochCensus {
    let frames = census_frames();
    let vectors = census_vectors();
    let factors = census_factors();
    let mut census = BlochCensus {
        vectors: vectors.len() as u32,
        factors: factors.len() as u32,
        max_coord_abs: 1,
        ..BlochCensus::default()
    };
    for &frame in &frames {
        census.frames += 1;
        if frame_orthonormal(frame) {
            census.gram_holds += 1;
        }
        for &v in &vectors {
            census.turn_rows += 1;
            if turn_length_holds(frame, v) {
                census.turn_holds += 1;
            }
        }
        for &p in &factors {
            for &v in &vectors {
                for &w in &vectors {
                    census.step_rows += 1;
                    if step_dist_holds(frame, p, v, w) {
                        census.step_holds += 1;
                    }
                }
            }
        }
    }
    each_history(&frames, &factors, |events| {
        census.histories += 1;
        let len = events.len() as u32;
        if len > census.max_history_len {
            census.max_history_len = len;
        }
        for &v in &vectors {
            for &w in &vectors {
                census.history_rows += 1;
                if history_dist_holds(events, v, w) {
                    census.history_holds += 1;
                }
            }
        }
    });
    for &v in &vectors {
        let held = pauli_entries_held(v);
        census.pauli_rows += 1;
        census.pauli_entries += 4;
        census.pauli_entry_holds += held;
        if held == 4 {
            census.pauli_holds += 1;
        }
    }
    for &p in &factors {
        for t in 0..=EXPONENT_MAX {
            census.decay_rows += 1;
            if decay_le_inv_holds(p, t) {
                census.decay_holds += 1;
            }
            if t > census.max_exponent {
                census.max_exponent = t;
            }
        }
        let bounded = factors_from(p);
        each_history(&frames, &bounded, |events| {
            census.attenuation_rows += 1;
            if attenuation_bound_holds(events, p) {
                census.attenuation_holds += 1;
            }
        });
    }
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bloch_decay_census() {
        let census = rational_census();
        assert_eq!(turn_class_rows(), 108);
        assert_eq!(step_class_rows(), 8748);
        assert_eq!(histories_through_len(12, 2), 157);
        assert_eq!(history_class_rows(), 114_453);
        assert_eq!(decay_class_rows(), 27);
        assert_eq!(attenuation_class_rows(), 251);
        assert_eq!(census.frames, FRAME_COUNT);
        assert_eq!(census.gram_holds, FRAME_COUNT);
        assert_eq!(census.vectors, 27);
        assert_eq!(census.factors, 3);
        assert_eq!(census.histories, 157);
        assert_eq!(census.turn_rows, 108);
        assert_eq!(census.turn_holds, census.turn_rows);
        assert_eq!(census.step_rows, 8748);
        assert_eq!(census.step_holds, census.step_rows);
        assert_eq!(census.history_rows, 114_453);
        assert_eq!(census.history_holds, census.history_rows);
        assert_eq!(census.pauli_rows, 27);
        assert_eq!(census.pauli_holds, census.pauli_rows);
        assert_eq!(census.pauli_entries, 108);
        assert_eq!(census.pauli_entry_holds, census.pauli_entries);
        assert_eq!(census.decay_rows, 27);
        assert_eq!(census.decay_holds, census.decay_rows);
        assert_eq!(census.attenuation_rows, 251);
        assert_eq!(census.attenuation_holds, census.attenuation_rows);
        assert_eq!(census.max_history_len, HISTORY_LEN_MAX);
        assert_eq!(census.max_exponent, EXPONENT_MAX);
        assert_eq!(census.max_coord_abs, 1);

        let id = census_frames()[0];
        let flip_x = census_frames()[1];
        let v = V::from_coords(1, 0, 0);
        let w = V::from_coords(0, 1, 0);
        let half = ExactRat::new_reduced(1, 2);
        assert!(turn_row_in_census(id, v));
        assert!(turn_length_holds(id, v));
        assert_eq!(dot(turn(id, v), turn(id, v)), ExactRat::one());
        assert!(step_row_in_census(id, half, v, w));
        assert_eq!(dist_sq(v, w), ExactRat::from_int(2));
        assert_eq!(dist_sq(step(id, half, v), step(id, half, w)), half);
        assert!(step_dist_holds(id, half, v, w));
        let events = [(id, half), (flip_x, ExactRat::one())];
        assert!(history_row_in_census(&events, v, w));
        assert_eq!(attenuation(&events), ExactRat::zero());
        assert_eq!(dist_sq(history(&events, v), history(&events, w)), ExactRat::zero());
        assert!(history_dist_holds(&events, v, w));
        assert!(pauli_square_holds(v));
        assert!(decay_row_in_census(half, 2));
        assert!(decay_le_inv_holds(half, 2));
        assert_eq!(npow(half, 2), ExactRat::new_reduced(1, 4));
        assert!(attenuation_row_in_census(&events, half));
        assert!(attenuation_bound_holds(&events, half));
    }

    /// A quarter turn, a two-axis sign flip, coordinate `2`, coordinate `1/2`,
    /// factor `1/3`, history length `3`, exponent `9`, and rate `1/4` are not rows.
    /// A factor `0` is a history row and is not an attenuation row at `p = 1/2`.
    #[test]
    fn bloch_decay_outside_rows_are_not_counted() {
        let id = census_frames()[0];
        let v = V::from_coords(1, 0, 0);
        let w = V::from_coords(0, 1, 0);
        let half = ExactRat::new_reduced(1, 2);
        let quarter = Frame {
            a: V::from_coords(0, -1, 0),
            b: V::from_coords(1, 0, 0),
            c: V::from_coords(0, 0, 1),
        };
        let double = Frame {
            a: V::from_coords(-1, 0, 0),
            b: V::from_coords(0, -1, 0),
            c: V::from_coords(0, 0, 1),
        };
        assert!(frame_orthonormal(quarter));
        assert!(frame_orthonormal(double));
        assert!(!frame_in_census(quarter));
        assert!(!frame_in_census(double));
        assert!(turn_length_holds(quarter, v));
        assert!(!turn_row_in_census(quarter, v));
        assert!(!vector_in_census(V::from_coords(2, 0, 0)));
        assert!(!coordinate_in_census(half));
        assert!(coordinate_in_census(ExactRat::new(2, 2).expect("two over two reduces")));
        let third = ExactRat::new(1, 3).expect("one third");
        assert!(!factor_in_census(third));
        assert!(!step_row_in_census(id, third, v, w));
        let long = [(id, ExactRat::zero()), (id, half), (id, ExactRat::one())];
        assert_eq!(long.len(), 3);
        assert!(!history_row_in_census(&long, v, w));
        assert!(history_dist_holds(&long, v, w));
        assert!(!decay_row_in_census(half, 9));
        assert!(decay_le_inv_holds(half, 9));
        let quarter_rate = ExactRat::new(1, 4).expect("one quarter");
        assert!(!decay_row_in_census(quarter_rate, 0));
        assert!(decay_le_inv_holds(quarter_rate, 0));
        assert!(history_row_in_census(&[(id, ExactRat::zero())], v, w));
        assert!(!attenuation_row_in_census(&[(id, ExactRat::zero())], half));
        assert!(attenuation_row_in_census(&[], half));
        assert!(attenuation_row_in_census(&[(id, ExactRat::zero())], ExactRat::zero()));

        let census = rational_census();
        assert_eq!(census.frames, 4);
        assert_eq!(census.max_history_len, 2);
        assert_eq!(census.max_exponent, 8);
        assert_eq!(census.max_coord_abs, 1);
        assert_eq!(census.histories, 157);
        assert_eq!(census.attenuation_rows, 251);
        assert_eq!(census.decay_rows, 27);
        assert!(census.turn_rows < 108 + 1);
    }
}
