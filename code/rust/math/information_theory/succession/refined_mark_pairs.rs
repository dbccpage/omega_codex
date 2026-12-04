//! DER-16221 (`REFINEDMARKPAIRS`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/RefinedMarkPairs.lean`.
//! The Lean file is unchanged. Every carrier, every renaming, and every
//! integer pair stay in Lean. No floating value is formed. Overflow is a
//! failed check, not a wrapped success. `chart_size` does not read names.
//!
//! Task: the carrier has one occurrence for each name with label in
//! `{0, 1}`, slot and axis booleans, and history in `{[], [false], [true]}`.
//! That is 24 names. The name map is the identity. Check `copy_compatible`
//! on every pair of these names and every pair of output bits. Check that
//! the compatible ordered pairs are exactly the pairs that agree on slot,
//! axis, and history, including both orders and the diagonal, and that
//! equal labels do not make an incompatible pair compatible. Check that
//! `split` and `join` are inverses on every compatible mixed pair and on
//! both copies of every compatible input pair. The renaming that swaps
//! labels 0 and 1 and preserves slot, axis, and history, and the identity
//! renaming, must satisfy `split_natural` on every mixed compatible pair.
//! A map that flips the slot fails `sameSlot`; do not treat it as a
//! renaming. For `a` and `b` each in `{-2, -1, 0, 1, 2}`, check
//! `cross_cancels` on every output bit and every pair of distinct source
//! bits, and check `same_source_survives` on every output bit and every
//! source bit. When the source bits are equal, the cross sum need not be
//! zero: record output false, both sources false, and `a = b = 1`, where
//! the sum is 2. For coordinates in `{-2, -1, 0, 1, 2}`, check `chart_size`
//! on every pair of points.
//!
//! Comparison class: those 24 names, the two output bits, the two source
//! bits, and the integers `-2` through `2` as coefficients and as
//! coordinates. A history of length 2 is not a carrier row. A coordinate
//! of 3 is not a chart row. The slot-flip map is not a renaming. An integer
//! pair outside this window is not a row.
//!
//! Cost: 24 names, 2304 `copy_compatible` rows, 48 compatible ordered
//! pairs (24 diagonal and 24 off-diagonal, both orders), 264 equal-label
//! incompatible pairs, 96 mixed compatible pairs, 96 `split_join` rows,
//! 96 `join_split` rows, 48 renaming-occurrence rows, 192 `split_natural`
//! rows, 24 slot-flip `sameSlot` failures, 0 `split_natural` rows on that
//! map, 100 `cross_cancels` rows, 100 `same_source_survives` rows, 1
//! equal-source sum equal to 2, 625 `chart_size` rows, 0 history-length-2
//! carrier rows, and 0 coordinate-3 rows.

/// Labels in the carrier.
pub const LABEL_COUNT: u32 = 2;

/// Slot or axis choices.
pub const BOOL_COUNT: u32 = 2;

/// Histories `[]`, `[false]`, and `[true]`.
pub const HISTORY_COUNT: u32 = 3;

/// One occurrence for each name in the class.
pub const NAME_COUNT: u32 = 24;

/// Ordered pairs of the 24 names.
pub const NAME_PAIR_ROWS: u32 = 576;

/// Output-bit pairs. `2 * 2`.
pub const OUTPUT_BIT_PAIRS: u32 = 4;

/// `copy_compatible` rows. `576 * 4`.
pub const COPY_COMPATIBLE_ROWS: u32 = 2_304;

/// Ordered pairs that agree on slot, axis, and history.
pub const COMPATIBLE_PAIRS: u32 = 48;

/// Diagonal compatible pairs.
pub const DIAGONAL_PAIRS: u32 = 24;

/// Off-diagonal compatible pairs, both orders.
pub const BOTH_ORDER_PAIRS: u32 = 24;

/// Equal labels that do not agree on slot, axis, and history.
pub const EQUAL_LABEL_INCOMPATIBLE: u32 = 264;

/// Compatible pairs in the mixed carrier. `2 * 48`.
pub const MIXED_COMPATIBLE_PAIRS: u32 = 96;

/// `split` after `join` on both copies of each compatible input pair.
pub const SPLIT_JOIN_ROWS: u32 = 96;

/// `join` after `split` on each compatible mixed pair.
pub const JOIN_SPLIT_ROWS: u32 = 96;

/// Identity and label-swap, once per name.
pub const RENAMING_ROWS: u32 = 48;

/// `split_natural` on two renamings and every mixed compatible pair.
pub const SPLIT_NATURAL_ROWS: u32 = 192;

/// The slot-flip map fails `sameSlot` on every name.
pub const SLOT_FLIP_FAILURES: u32 = 24;

/// `split_natural` is not run on the slot-flip map.
pub const SLOT_FLIP_NATURAL_ROWS: u32 = 0;

/// Coefficients `a` and `b`.
pub const COEFF_COUNT: u32 = 5;

/// Distinct ordered source-bit pairs.
pub const DISTINCT_SOURCE_PAIRS: u32 = 2;

/// `cross_cancels` rows. `2 * 2 * 25`.
pub const CROSS_CANCEL_ROWS: u32 = 100;

/// `same_source_survives` rows. `2 * 2 * 25`.
pub const SAME_SOURCE_ROWS: u32 = 100;

/// Recorded cross sum when both sources are false and `a = b = 1`.
pub const EQUAL_SOURCE_SUM: i128 = 2;

/// Points with both coordinates in `-2` through `2`.
pub const CHART_POINTS: u32 = 25;

/// `chart_size` rows. `25 * 25`.
pub const CHART_ROWS: u32 = 625;

const N: usize = 24;

const COEFFS: [i128; 5] = [-2, -1, 0, 1, 2];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct History {
    len: u8,
    bits: [bool; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Name {
    label: u8,
    slot: bool,
    axis: bool,
    history: History,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Inl,
    Inr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct OccPair {
    left: u8,
    right: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SumPair {
    side: Side,
    pair: OccPair,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MixedOcc {
    out: bool,
    index: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MixedPair {
    left: MixedOcc,
    right: MixedOcc,
}

/// Counts for the comparison class. A failed identity returns `None`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub names: u32,
    pub copy_compatible_rows: u32,
    pub compatible_pairs: u32,
    pub diagonal_pairs: u32,
    pub both_order_pairs: u32,
    pub equal_label_incompatible: u32,
    pub mixed_compatible_pairs: u32,
    pub split_join_rows: u32,
    pub join_split_rows: u32,
    pub renaming_rows: u32,
    pub split_natural_rows: u32,
    pub slot_flip_failures: u32,
    pub slot_flip_natural_rows: u32,
    pub slot_flip_is_renaming: bool,
    pub cross_cancel_rows: u32,
    pub same_source_rows: u32,
    pub equal_source_out: bool,
    pub equal_source_left: bool,
    pub equal_source_right: bool,
    pub equal_source_a: i128,
    pub equal_source_b: i128,
    pub equal_source_sum: i128,
    pub equal_source_is_zero: bool,
    pub chart_rows: u32,
    pub chart_reads_names: bool,
    pub history_len2_rows: u32,
    pub coordinate_3_rows: u32,
    pub every_carrier: bool,
    pub every_renaming: bool,
    pub every_integer_pair: bool,
}

/// A history length is a carrier row only for `[]` and the two one-bit lists.
pub fn history_length_row(len: u8) -> bool {
    len <= 1
}

/// A coordinate is a chart row only from `-2` through `2`.
pub fn coordinate_row(k: i128) -> bool {
    (-2..=2).contains(&k)
}

fn tick(slot: &mut u32) -> Option<()> {
    *slot = slot.checked_add(1)?;
    Some(())
}

fn history(len: u8, b0: bool, b1: bool) -> History {
    let mut bits = [false, false];
    if len >= 1 {
        bits[0] = b0;
    }
    if len >= 2 {
        bits[1] = b1;
    }
    History { len, bits }
}

fn history_eq(a: History, b: History) -> bool {
    if a.len != b.len {
        return false;
    }
    let n = a.len as usize;
    a.bits[..n] == b.bits[..n]
}

fn carrier_names() -> Option<[Name; N]> {
    let mut names = [Name {
        label: 0,
        slot: false,
        axis: false,
        history: history(0, false, false),
    }; N];
    let mut n = 0usize;
    for label in [0u8, 1] {
        for slot in [false, true] {
            for axis in [false, true] {
                for hist in [
                    history(0, false, false),
                    history(1, false, false),
                    history(1, true, false),
                ] {
                    if n >= N || !history_length_row(hist.len) {
                        return None;
                    }
                    names[n] = Name {
                        label,
                        slot,
                        axis,
                        history: hist,
                    };
                    n = n.checked_add(1)?;
                }
            }
        }
    }
    if n != N {
        return None;
    }
    for i in 0..N {
        if !history_length_row(names[i].history.len) || names[i].label > 1 {
            return None;
        }
        for j in (i + 1)..N {
            if names[i] == names[j] {
                return None;
            }
        }
    }
    Some(names)
}

fn compatible(a: Name, b: Name) -> bool {
    a.slot == b.slot && a.axis == b.axis && history_eq(a.history, b.history)
}

fn agrees(a: Name, b: Name) -> bool {
    a.slot == b.slot && a.axis == b.axis && history_eq(a.history, b.history)
}

fn copy(out: bool, a: Name) -> Option<Name> {
    if a.history.len > 1 {
        return None;
    }
    let len = a.history.len.checked_add(1)?;
    let b0 = a.slot;
    let b1 = if a.history.len == 1 {
        a.history.bits[0]
    } else {
        false
    };
    Some(Name {
        label: a.label,
        slot: out,
        axis: a.axis,
        history: history(len, b0, b1),
    })
}

fn index_of(names: &[Name; N], name: Name) -> Option<u8> {
    for (i, candidate) in names.iter().enumerate() {
        if *candidate == name {
            return u8::try_from(i).ok();
        }
    }
    None
}

fn flip_label(label: u8) -> Option<u8> {
    match label {
        0 => Some(1),
        1 => Some(0),
        _ => None,
    }
}

fn swap_index(names: &[Name; N], i: u8) -> Option<u8> {
    let name = names.get(i as usize)?;
    let flipped = Name {
        label: flip_label(name.label)?,
        slot: name.slot,
        axis: name.axis,
        history: name.history,
    };
    index_of(names, flipped)
}

fn slot_flip_index(names: &[Name; N], i: u8) -> Option<u8> {
    let name = names.get(i as usize)?;
    let flipped = Name {
        label: name.label,
        slot: !name.slot,
        axis: name.axis,
        history: name.history,
    };
    index_of(names, flipped)
}

fn same_pairing_data(names: &[Name; N], i: u8, image: u8) -> bool {
    let source = names[i as usize];
    let target = names[image as usize];
    target.slot == source.slot
        && target.axis == source.axis
        && history_eq(target.history, source.history)
}

fn join(q: SumPair) -> MixedPair {
    let out = match q.side {
        Side::Inl => false,
        Side::Inr => true,
    };
    MixedPair {
        left: MixedOcc {
            out,
            index: q.pair.left,
        },
        right: MixedOcc {
            out,
            index: q.pair.right,
        },
    }
}

fn mixed_compatible(names: &[Name; N], p: MixedPair) -> Option<bool> {
    let left = names.get(p.left.index as usize)?;
    let right = names.get(p.right.index as usize)?;
    let left = copy(p.left.out, *left)?;
    let right = copy(p.right.out, *right)?;
    Some(compatible(left, right))
}

fn split(names: &[Name; N], p: MixedPair) -> Option<SumPair> {
    if !mixed_compatible(names, p)? {
        return None;
    }
    let side = if p.left.out { Side::Inr } else { Side::Inl };
    Some(SumPair {
        side,
        pair: OccPair {
            left: p.left.index,
            right: p.right.index,
        },
    })
}

fn split_natural(
    names: &[Name; N],
    rename_at: &dyn Fn(u8) -> Option<u8>,
    p: MixedPair,
) -> Option<bool> {
    let renamed = MixedPair {
        left: MixedOcc {
            out: p.left.out,
            index: rename_at(p.left.index)?,
        },
        right: MixedOcc {
            out: p.right.out,
            index: rename_at(p.right.index)?,
        },
    };
    if !mixed_compatible(names, renamed)? {
        return Some(false);
    }
    let split_renamed = split(names, renamed)?;
    let split_source = split(names, p)?;
    let mapped = SumPair {
        side: split_source.side,
        pair: OccPair {
            left: rename_at(split_source.pair.left)?,
            right: rename_at(split_source.pair.right)?,
        },
    };
    Some(split_renamed == mapped)
}

fn coefficient(out: bool, source: bool) -> i128 {
    if out && source {
        -1
    } else {
        1
    }
}

fn signed(out: bool, source: bool, value: i128) -> Option<i128> {
    coefficient(out, source).checked_mul(value)
}

fn cross_sum(out: bool, s: bool, t: bool, a: i128, b: i128) -> Option<i128> {
    let left = signed(out, s, a)?.checked_mul(signed(out, t, b)?)?;
    let right = signed(!out, s, a)?.checked_mul(signed(!out, t, b)?)?;
    left.checked_add(right)
}

fn same_source_product(out: bool, source: bool, a: i128, b: i128) -> Option<i128> {
    signed(out, source, a)?.checked_mul(signed(out, source, b)?)
}

fn norm(x: (i128, i128)) -> Option<i128> {
    x.0.checked_mul(x.0)?.checked_add(x.1.checked_mul(x.1)?)
}

fn padd(x: (i128, i128), y: (i128, i128)) -> Option<(i128, i128)> {
    Some((x.0.checked_add(y.0)?, x.1.checked_add(y.1)?))
}

fn psub(x: (i128, i128), y: (i128, i128)) -> Option<(i128, i128)> {
    Some((x.0.checked_sub(y.0)?, x.1.checked_sub(y.1)?))
}

/// `norm(x + y) + norm(x - y) = 2 * (norm x + norm y)`. No name is an argument.
fn chart_size_holds(x: (i128, i128), y: (i128, i128)) -> Option<bool> {
    let left = norm(padd(x, y)?)?.checked_add(norm(psub(x, y)?)?)?;
    let right = norm(x)?.checked_add(norm(y)?)?.checked_mul(2)?;
    Some(left == right)
}

fn check_copy(names: &[Name; N], census: &mut Census) -> Option<()> {
    for a in names {
        for b in names {
            let comp = compatible(*a, *b);
            if comp != agrees(*a, *b) {
                return None;
            }
            if *a == *b {
                if !comp {
                    return None;
                }
                tick(&mut census.diagonal_pairs)?;
            } else if comp {
                if !compatible(*b, *a) {
                    return None;
                }
                tick(&mut census.both_order_pairs)?;
            }
            if comp {
                tick(&mut census.compatible_pairs)?;
            }
            if a.label == b.label && !agrees(*a, *b) {
                if comp {
                    return None;
                }
                tick(&mut census.equal_label_incompatible)?;
            }
            for out in [false, true] {
                for other in [false, true] {
                    let left = compatible(copy(out, *a)?, copy(other, *b)?);
                    let right = out == other && comp;
                    if left != right {
                        return None;
                    }
                    tick(&mut census.copy_compatible_rows)?;
                }
            }
        }
    }
    Some(())
}

fn check_inverses(names: &[Name; N], census: &mut Census) -> Option<()> {
    for i in 0..N {
        for j in 0..N {
            if !compatible(names[i], names[j]) {
                continue;
            }
            let pair = OccPair {
                left: u8::try_from(i).ok()?,
                right: u8::try_from(j).ok()?,
            };
            for side in [Side::Inl, Side::Inr] {
                let q = SumPair { side, pair };
                let joined = join(q);
                if !mixed_compatible(names, joined)? {
                    return None;
                }
                if split(names, joined)? != q {
                    return None;
                }
                tick(&mut census.split_join_rows)?;
            }
        }
    }
    for left_out in [false, true] {
        for i in 0..N {
            for right_out in [false, true] {
                for j in 0..N {
                    let p = MixedPair {
                        left: MixedOcc {
                            out: left_out,
                            index: u8::try_from(i).ok()?,
                        },
                        right: MixedOcc {
                            out: right_out,
                            index: u8::try_from(j).ok()?,
                        },
                    };
                    if !mixed_compatible(names, p)? {
                        continue;
                    }
                    let split_p = split(names, p)?;
                    if join(split_p) != p {
                        return None;
                    }
                    tick(&mut census.join_split_rows)?;
                    tick(&mut census.mixed_compatible_pairs)?;
                    let identity = |k: u8| Some(k);
                    if !split_natural(names, &identity, p)? {
                        return None;
                    }
                    tick(&mut census.split_natural_rows)?;
                    let swap = |k: u8| swap_index(names, k);
                    if !split_natural(names, &swap, p)? {
                        return None;
                    }
                    tick(&mut census.split_natural_rows)?;
                }
            }
        }
    }
    Some(())
}

fn check_renamings(names: &[Name; N], census: &mut Census) -> Option<()> {
    for i in 0..N {
        let i = u8::try_from(i).ok()?;
        if !same_pairing_data(names, i, i) {
            return None;
        }
        tick(&mut census.renaming_rows)?;
        let swapped = swap_index(names, i)?;
        if swapped == i || !same_pairing_data(names, i, swapped) {
            return None;
        }
        if names[swapped as usize].label != flip_label(names[i as usize].label)? {
            return None;
        }
        if swap_index(names, swapped)? != i {
            return None;
        }
        tick(&mut census.renaming_rows)?;
        let flipped = slot_flip_index(names, i)?;
        if names[flipped as usize].slot == names[i as usize].slot {
            return None;
        }
        tick(&mut census.slot_flip_failures)?;
    }
    census.slot_flip_is_renaming = false;
    census.slot_flip_natural_rows = 0;
    Some(())
}

fn check_coefficients(census: &mut Census) -> Option<()> {
    for out in [false, true] {
        for s in [false, true] {
            for t in [false, true] {
                for a in COEFFS {
                    for b in COEFFS {
                        if s != t {
                            if cross_sum(out, s, t, a, b)? != 0 {
                                return None;
                            }
                            tick(&mut census.cross_cancel_rows)?;
                        }
                    }
                }
            }
        }
    }
    for out in [false, true] {
        for source in [false, true] {
            for a in COEFFS {
                for b in COEFFS {
                    let product = a.checked_mul(b)?;
                    if same_source_product(out, source, a, b)? != product {
                        return None;
                    }
                    tick(&mut census.same_source_rows)?;
                }
            }
        }
    }
    let sum = cross_sum(false, false, false, 1, 1)?;
    if sum != EQUAL_SOURCE_SUM {
        return None;
    }
    census.equal_source_out = false;
    census.equal_source_left = false;
    census.equal_source_right = false;
    census.equal_source_a = 1;
    census.equal_source_b = 1;
    census.equal_source_sum = sum;
    census.equal_source_is_zero = sum == 0;
    Some(())
}

fn check_chart(census: &mut Census) -> Option<()> {
    let mut points = [(0i128, 0i128); 25];
    let mut n = 0usize;
    for x in COEFFS {
        for y in COEFFS {
            if !coordinate_row(x) || !coordinate_row(y) {
                return None;
            }
            points[n] = (x, y);
            n = n.checked_add(1)?;
        }
    }
    if n != 25 {
        return None;
    }
    for x in points {
        for y in points {
            if !chart_size_holds(x, y)? {
                return None;
            }
            tick(&mut census.chart_rows)?;
        }
    }
    census.chart_reads_names = false;
    Some(())
}

fn reject_outside(census: &mut Census) -> Option<()> {
    if history_length_row(2) || coordinate_row(3) || coordinate_row(-3) {
        return None;
    }
    let outside = history(2, false, true);
    if history_length_row(outside.len) {
        return None;
    }
    census.history_len2_rows = 0;
    census.coordinate_3_rows = 0;
    Some(())
}

fn counts_match(census: &Census) -> Option<()> {
    let names = LABEL_COUNT
        .checked_mul(BOOL_COUNT)?
        .checked_mul(BOOL_COUNT)?
        .checked_mul(HISTORY_COUNT)?;
    let name_pairs = names.checked_mul(names)?;
    let copy_rows = name_pairs.checked_mul(OUTPUT_BIT_PAIRS)?;
    let groups = BOOL_COUNT
        .checked_mul(BOOL_COUNT)?
        .checked_mul(HISTORY_COUNT)?;
    let compatible = groups.checked_mul(LABEL_COUNT)?.checked_mul(LABEL_COUNT)?;
    let diagonal = names;
    let both_orders = compatible.checked_sub(diagonal)?;
    let per_label = BOOL_COUNT
        .checked_mul(BOOL_COUNT)?
        .checked_mul(HISTORY_COUNT)?;
    let equal_label_pairs = LABEL_COUNT.checked_mul(per_label)?.checked_mul(per_label)?;
    let equal_label_incompatible = equal_label_pairs.checked_sub(diagonal)?;
    let mixed = BOOL_COUNT.checked_mul(compatible)?;
    let renaming_rows = BOOL_COUNT.checked_mul(names)?;
    let natural_rows = BOOL_COUNT.checked_mul(mixed)?;
    let coeff_pairs = COEFF_COUNT.checked_mul(COEFF_COUNT)?;
    let cross_rows = BOOL_COUNT
        .checked_mul(DISTINCT_SOURCE_PAIRS)?
        .checked_mul(coeff_pairs)?;
    let same_rows = BOOL_COUNT
        .checked_mul(BOOL_COUNT)?
        .checked_mul(coeff_pairs)?;
    let chart_points = COEFF_COUNT.checked_mul(COEFF_COUNT)?;
    let chart_rows = chart_points.checked_mul(chart_points)?;
    if names != NAME_COUNT
        || name_pairs != NAME_PAIR_ROWS
        || copy_rows != COPY_COMPATIBLE_ROWS
        || compatible != COMPATIBLE_PAIRS
        || diagonal != DIAGONAL_PAIRS
        || both_orders != BOTH_ORDER_PAIRS
        || equal_label_incompatible != EQUAL_LABEL_INCOMPATIBLE
        || mixed != MIXED_COMPATIBLE_PAIRS
        || mixed != SPLIT_JOIN_ROWS
        || mixed != JOIN_SPLIT_ROWS
        || renaming_rows != RENAMING_ROWS
        || natural_rows != SPLIT_NATURAL_ROWS
        || names != SLOT_FLIP_FAILURES
        || cross_rows != CROSS_CANCEL_ROWS
        || same_rows != SAME_SOURCE_ROWS
        || chart_points != CHART_POINTS
        || chart_rows != CHART_ROWS
        || census.names != NAME_COUNT
        || census.copy_compatible_rows != COPY_COMPATIBLE_ROWS
        || census.compatible_pairs != COMPATIBLE_PAIRS
        || census.diagonal_pairs != DIAGONAL_PAIRS
        || census.both_order_pairs != BOTH_ORDER_PAIRS
        || census.equal_label_incompatible != EQUAL_LABEL_INCOMPATIBLE
        || census.mixed_compatible_pairs != MIXED_COMPATIBLE_PAIRS
        || census.split_join_rows != SPLIT_JOIN_ROWS
        || census.join_split_rows != JOIN_SPLIT_ROWS
        || census.renaming_rows != RENAMING_ROWS
        || census.split_natural_rows != SPLIT_NATURAL_ROWS
        || census.slot_flip_failures != SLOT_FLIP_FAILURES
        || census.slot_flip_natural_rows != SLOT_FLIP_NATURAL_ROWS
        || census.slot_flip_is_renaming
        || census.cross_cancel_rows != CROSS_CANCEL_ROWS
        || census.same_source_rows != SAME_SOURCE_ROWS
        || census.equal_source_out
        || census.equal_source_left
        || census.equal_source_right
        || census.equal_source_a != 1
        || census.equal_source_b != 1
        || census.equal_source_sum != EQUAL_SOURCE_SUM
        || census.equal_source_is_zero
        || census.chart_rows != CHART_ROWS
        || census.chart_reads_names
        || census.history_len2_rows != 0
        || census.coordinate_3_rows != 0
        || census.every_carrier
        || census.every_renaming
        || census.every_integer_pair
    {
        return None;
    }
    Some(())
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn refined_mark_pairs_census() -> Option<Census> {
    let names = carrier_names()?;
    let mut census = Census {
        names: 0,
        copy_compatible_rows: 0,
        compatible_pairs: 0,
        diagonal_pairs: 0,
        both_order_pairs: 0,
        equal_label_incompatible: 0,
        mixed_compatible_pairs: 0,
        split_join_rows: 0,
        join_split_rows: 0,
        renaming_rows: 0,
        split_natural_rows: 0,
        slot_flip_failures: 0,
        slot_flip_natural_rows: 1,
        slot_flip_is_renaming: true,
        cross_cancel_rows: 0,
        same_source_rows: 0,
        equal_source_out: true,
        equal_source_left: true,
        equal_source_right: true,
        equal_source_a: 0,
        equal_source_b: 0,
        equal_source_sum: 0,
        equal_source_is_zero: true,
        chart_rows: 0,
        chart_reads_names: true,
        history_len2_rows: 1,
        coordinate_3_rows: 1,
        every_carrier: true,
        every_renaming: true,
        every_integer_pair: true,
    };
    census.names = u32::try_from(names.len()).ok()?;
    check_copy(&names, &mut census)?;
    check_inverses(&names, &mut census)?;
    check_renamings(&names, &mut census)?;
    check_coefficients(&mut census)?;
    check_chart(&mut census)?;
    reject_outside(&mut census)?;
    census.every_carrier = false;
    census.every_renaming = false;
    census.every_integer_pair = false;
    counts_match(&census)?;
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refined_mark_pairs_census_counts() {
        let census = refined_mark_pairs_census().expect("census identities hold");
        assert_eq!(census.names, NAME_COUNT);
        assert_eq!(census.copy_compatible_rows, COPY_COMPATIBLE_ROWS);
        assert_eq!(census.compatible_pairs, COMPATIBLE_PAIRS);
        assert_eq!(census.diagonal_pairs, DIAGONAL_PAIRS);
        assert_eq!(census.both_order_pairs, BOTH_ORDER_PAIRS);
        assert_eq!(census.equal_label_incompatible, EQUAL_LABEL_INCOMPATIBLE);
        assert_eq!(census.mixed_compatible_pairs, MIXED_COMPATIBLE_PAIRS);
        assert_eq!(census.split_join_rows, SPLIT_JOIN_ROWS);
        assert_eq!(census.join_split_rows, JOIN_SPLIT_ROWS);
        assert_eq!(census.renaming_rows, RENAMING_ROWS);
        assert_eq!(census.split_natural_rows, SPLIT_NATURAL_ROWS);
        assert_eq!(census.slot_flip_failures, SLOT_FLIP_FAILURES);
        assert_eq!(census.slot_flip_natural_rows, SLOT_FLIP_NATURAL_ROWS);
        assert!(!census.slot_flip_is_renaming);
        assert_eq!(census.cross_cancel_rows, CROSS_CANCEL_ROWS);
        assert_eq!(census.same_source_rows, SAME_SOURCE_ROWS);
        assert!(!census.equal_source_out);
        assert!(!census.equal_source_left);
        assert!(!census.equal_source_right);
        assert_eq!(census.equal_source_a, 1);
        assert_eq!(census.equal_source_b, 1);
        assert_eq!(census.equal_source_sum, EQUAL_SOURCE_SUM);
        assert!(!census.equal_source_is_zero);
        assert_eq!(census.chart_rows, CHART_ROWS);
        assert!(!census.chart_reads_names);
        assert!(!census.every_carrier);
        assert!(!census.every_renaming);
        assert!(!census.every_integer_pair);
    }

    /// A length-2 history and the coordinate 3 are not rows. The slot flip is not a renaming.
    #[test]
    fn refined_mark_pairs_outside_rows_are_not_counted() {
        assert!(history_length_row(0));
        assert!(history_length_row(1));
        assert!(!history_length_row(2));
        assert!(coordinate_row(-2));
        assert!(coordinate_row(2));
        assert!(!coordinate_row(3));
        assert!(!coordinate_row(-3));

        let census = refined_mark_pairs_census().expect("census identities hold");
        assert_eq!(census.history_len2_rows, 0);
        assert_eq!(census.coordinate_3_rows, 0);
        assert!(!census.slot_flip_is_renaming);
        assert_eq!(census.slot_flip_natural_rows, 0);
        assert_eq!(census.equal_source_sum, 2);
        assert!(!census.equal_source_is_zero);
        assert!(!census.chart_reads_names);
        assert!(!census.every_carrier);
        assert!(!census.every_renaming);
        assert!(!census.every_integer_pair);
    }
}
