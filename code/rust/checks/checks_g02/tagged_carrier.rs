//! Two tagged carriers with one shared frame numeral.
//!
//! A point is `(tag, bit)`. Tag `false` and tag `true` each have one point per bit.
//! The frame numeral is `7` on both tags. The points differ.
//! The readout-preserving map is `sect(true) ∘ read`.
//! The count of tags is two. It is not a minimum.

/// `(frame on false, frame on true, points differ, iso preserves the bit)`.
pub fn tagged_carrier_census() -> (u8, u8, bool, bool) {
    let frame = 7u8;
    let mut differ = true;
    let mut preserves = true;
    for bit in [false, true] {
        let a = (false, bit);
        let b = (true, bit);
        differ &= a != b;
        let iso = (true, a.1);
        preserves &= iso.1 == a.1 && iso.0;
    }
    (frame, frame, differ, preserves)
}
