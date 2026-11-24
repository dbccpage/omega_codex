//! DER-16219 (`TERMINALTRACK`).
//!
//! Finite census of `lean4/Computation/TerminalTrack.lean`. The Lean file is
//! unchanged and does not define machine M0. This census does not simulate
//! M0. The transfer sentence stays undischarged. `decode_terminal` and
//! `encodable` stay in Lean for every natural and every padding. No floating
//! value is formed. Overflow is a failed check, not a wrapped success.
//!
//! Task: for `none` and for one positive of each value from 1 through 255,
//! and for each padding `k` from 0 through 8, check `decode` of the reversed
//! word mapped to `some`, followed by `k` `none`s, equals `some` of the
//! number. Check `markedPrefix` of those marks plus the padding equals the
//! marks. Check that one interior `none` stops the prefix: `some bit1`, then
//! `none`, then `some cons`, has prefix `bit1` only and does not decode as
//! the longer stack `bit1` then `cons`. Check `decodeStack` of digits plus
//! `cons` equals the value. Check the `encodable` construction on 0 through
//! 255: `none` for 0, `one` for 1, and `bit0` or `bit1` of the half according
//! to the parity, and that its number equals `n`. Check that these stacks
//! decode to `none`: empty, a lone `bit0`, a lone `consList`, and `bit0`
//! followed by `consList`.
//!
//! Comparison class: the source `none` together with every positive whose
//! digit length is 1 through 8. That is the numbers 0 through 255, one
//! positive each for 1 through 255. Padding lengths are 0 through 8. A digit
//! length of 9 is not a row. An interior blank is not a `decode_terminal`
//! row. A padding above 8 is not a row. A natural above 255 is not a row.
//!
//! Cost: 256 sources, 9 paddings, 2304 decode rows, 2304 prefix rows, 27657
//! track cells, 1793 digit marks, 255 digits-plus-cons stacks (2048 marks),
//! 256 encodable rows, 4 rejected stacks, and 1 interior blank. The number
//! sum is 32640. The positive for 256 has digit length 9 and is not a row.

/// Sources in the class: `none` and one positive for each of 1..=255.
pub const SOURCE_COUNT: u32 = 256;

/// Positive sources. Digit lengths 1 through 8.
pub const POSITIVE_COUNT: u32 = 255;

/// The zero source.
pub const NONE_COUNT: u32 = 1;

/// Padding lengths `k` from 0 through 8.
pub const PADDING_COUNT: u32 = 9;

/// Largest padding in the class.
pub const MAX_PADDING: u32 = 8;

/// Largest digit length in the class.
pub const MAX_DIGIT_LENGTH: u32 = 8;

/// `decode_terminal` rows. `256 * 9`.
pub const DECODE_TERMINAL_ROWS: u32 = 2_304;

/// `markedPrefix` rows on the same tracks.
pub const MARKED_PREFIX_ROWS: u32 = 2_304;

/// Cells read on those tracks, marks and trailing blanks.
pub const TRACK_CELLS: u32 = 27_657;

/// Sum of digit lengths over the 255 positives.
pub const DIGIT_MARK_SUM: u32 = 1_793;

/// Marks in `digits ++ [cons]` over the 255 positives.
pub const DIGITS_RIGHT_CELLS: u32 = 2_048;

/// `digits_right` rows.
pub const DIGITS_RIGHT_ROWS: u32 = 255;

/// `encodable` rows, one per source.
pub const ENCODABLE_ROWS: u32 = 256;

/// Sum of the source numbers 0 through 255.
pub const NUMBER_SUM: u32 = 32_640;

/// Stacks that `decodeStack` sends to `none`.
pub const REJECTED_STACKS: u32 = 4;

/// Value of the excluded length-9 positive.
pub const EXCLUDED_VALUE: u32 = 256;

/// Marks on the terminal track. `consList` is not the singleton terminator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mark {
    Bit0,
    Bit1,
    Cons,
    ConsList,
}

/// Positive binary numeral. `one` is the leading `bit1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Positive {
    One,
    Bit0(Box<Positive>),
    Bit1(Box<Positive>),
}

/// `decodeStack` result. Ill-formed is Lean `none`, not an overflow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decode {
    Value(u32),
    IllFormed,
}

/// Counts from one pass. Flags that would claim a larger class stay false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub sources: u32,
    pub positives: u32,
    pub none_sources: u32,
    pub paddings: u32,
    pub decode_terminal_rows: u32,
    pub marked_prefix_rows: u32,
    pub track_cells: u32,
    pub digit_mark_sum: u32,
    pub word_mark_sum: u32,
    pub digits_right_rows: u32,
    pub digits_right_cells: u32,
    pub encodable_rows: u32,
    pub number_sum: u32,
    pub max_digit_length: u32,
    pub length_counts: [u32; 9],
    pub rejected_stacks: u32,
    pub interior_prefix_len: u32,
    pub longer_stack_value: u32,
    pub interior_decodes_none: bool,
    pub interior_decode_is_longer: bool,
    pub interior_is_terminal_row: bool,
    pub digit_length_9: u32,
    pub digit_length_9_rows: u32,
    pub padding_9_rows: u32,
    pub every_natural: bool,
    pub every_padding: bool,
    pub every_track: bool,
    pub transfer_discharged: bool,
    pub m0_defined: bool,
}

/// A natural is a source row only for 0 through 255.
pub fn source_number_row(n: u32) -> bool {
    n <= POSITIVE_COUNT
}

/// A positive digit length is a row only for 1 through 8.
pub fn positive_digit_row(len: u32) -> bool {
    (1..=MAX_DIGIT_LENGTH).contains(&len)
}

/// A padding length is a row only for 0 through 8.
pub fn padding_row(k: u32) -> bool {
    k <= MAX_PADDING
}

fn inc(slot: &mut u32) -> Option<()> {
    *slot = slot.checked_add(1)?;
    Some(())
}

fn add(slot: &mut u32, n: u32) -> Option<()> {
    *slot = slot.checked_add(n)?;
    Some(())
}

fn as_u32(len: usize) -> Option<u32> {
    u32::try_from(len).ok()
}

/// `value` from the Lean definition. Overflow fails the census.
pub fn value(p: &Positive) -> Option<u32> {
    match p {
        Positive::One => Some(1),
        Positive::Bit0(tail) => value(tail)?.checked_mul(2),
        Positive::Bit1(tail) => value(tail)?.checked_mul(2)?.checked_add(1),
    }
}

pub fn digit_length(p: &Positive) -> Option<u32> {
    match p {
        Positive::One => Some(1),
        Positive::Bit0(tail) | Positive::Bit1(tail) => digit_length(tail)?.checked_add(1),
    }
}

pub fn digits(p: &Positive) -> Vec<Mark> {
    match p {
        Positive::One => vec![Mark::Bit1],
        Positive::Bit0(tail) => {
            let mut out = vec![Mark::Bit0];
            out.extend(digits(tail));
            out
        }
        Positive::Bit1(tail) => {
            let mut out = vec![Mark::Bit1];
            out.extend(digits(tail));
            out
        }
    }
}

pub fn number(p: Option<&Positive>) -> Option<u32> {
    match p {
        None => Some(0),
        Some(p) => value(p),
    }
}

pub fn word(p: Option<&Positive>) -> Vec<Mark> {
    let mut out = match p {
        None => Vec::new(),
        Some(p) => digits(p),
    };
    out.push(Mark::Cons);
    out
}

pub fn decode_stack(stack: &[Mark]) -> Option<Decode> {
    if stack.len() == 1 && stack[0] == Mark::Cons {
        return Some(Decode::Value(0));
    }
    match stack.first() {
        Some(Mark::Bit0) => match decode_stack(&stack[1..])? {
            Decode::IllFormed => Some(Decode::IllFormed),
            Decode::Value(n) => n.checked_mul(2).map(Decode::Value),
        },
        Some(Mark::Bit1) => match decode_stack(&stack[1..])? {
            Decode::IllFormed => Some(Decode::IllFormed),
            Decode::Value(n) => n.checked_mul(2)?.checked_add(1).map(Decode::Value),
        },
        _ => Some(Decode::IllFormed),
    }
}

pub fn marked_prefix(track: &[Option<Mark>]) -> Vec<Mark> {
    let mut out = Vec::new();
    for cell in track {
        match cell {
            Some(mark) => out.push(*mark),
            None => break,
        }
    }
    out
}

pub fn decode(track: &[Option<Mark>]) -> Option<Decode> {
    let mut prefix = marked_prefix(track);
    prefix.reverse();
    decode_stack(&prefix)
}

/// Cases of `encodable` on 0..=255. A natural above 255 is not a row.
pub fn encodable(n: u32) -> Option<Option<Positive>> {
    if !source_number_row(n) {
        return None;
    }
    match n {
        0 => Some(None),
        1 => Some(Some(Positive::One)),
        n => {
            let half = n / 2;
            let parent = encodable(half)??;
            if number(Some(&parent))? != half {
                return None;
            }
            if n % 2 == 0 {
                Some(Some(Positive::Bit0(Box::new(parent))))
            } else {
                Some(Some(Positive::Bit1(Box::new(parent))))
            }
        }
    }
}

fn shape_matches(n: u32, src: Option<&Positive>) -> Option<bool> {
    match (n, src) {
        (0, None) => Some(true),
        (1, Some(Positive::One)) => Some(true),
        (n, Some(Positive::Bit0(tail))) if n >= 2 && n % 2 == 0 => {
            Some(number(Some(tail.as_ref()))? == n / 2)
        }
        (n, Some(Positive::Bit1(tail))) if n >= 3 && n % 2 == 1 => {
            Some(number(Some(tail.as_ref()))? == n / 2)
        }
        _ => Some(false),
    }
}

fn track_of(marks: &[Mark], k: u32) -> Option<Vec<Option<Mark>>> {
    let mut track = Vec::new();
    for mark in marks {
        track.push(Some(*mark));
    }
    for _ in 0..k {
        track.push(None);
    }
    let _ = as_u32(track.len())?;
    Some(track)
}

fn check_sources(census: &mut Census) -> Option<()> {
    for n in 0..=POSITIVE_COUNT {
        if !source_number_row(n) {
            return None;
        }
        let src = encodable(n)?;
        if !shape_matches(n, src.as_ref())? || number(src.as_ref())? != n {
            return None;
        }
        inc(&mut census.sources)?;
        inc(&mut census.encodable_rows)?;
        add(&mut census.number_sum, n)?;
        match src.as_ref() {
            None => {
                if n != 0 {
                    return None;
                }
                inc(&mut census.none_sources)?;
            }
            Some(p) => {
                let len = digit_length(p)?;
                if !positive_digit_row(len) || digits(p).len() != usize::try_from(len).ok()? {
                    return None;
                }
                let ix = usize::try_from(len).ok()?;
                inc(census.length_counts.get_mut(ix)?)?;
                if len > census.max_digit_length {
                    census.max_digit_length = len;
                }
                add(&mut census.digit_mark_sum, len)?;
                inc(&mut census.positives)?;
                let mut stack = digits(p);
                stack.push(Mark::Cons);
                match decode_stack(&stack)? {
                    Decode::Value(v) if v == n => {}
                    _ => return None,
                }
                inc(&mut census.digits_right_rows)?;
                add(&mut census.digits_right_cells, as_u32(stack.len())?)?;
            }
        }
        let forward = word(src.as_ref());
        match decode_stack(&forward)? {
            Decode::Value(v) if v == n => {}
            _ => return None,
        }
        add(&mut census.word_mark_sum, as_u32(forward.len())?)?;
        let mut rev = forward;
        rev.reverse();
        for k in 0..=MAX_PADDING {
            if !padding_row(k) {
                return None;
            }
            let track = track_of(&rev, k)?;
            if marked_prefix(&track) != rev {
                return None;
            }
            match decode(&track)? {
                Decode::Value(v) if v == n => {}
                _ => return None,
            }
            inc(&mut census.decode_terminal_rows)?;
            inc(&mut census.marked_prefix_rows)?;
            add(&mut census.track_cells, as_u32(track.len())?)?;
        }
    }
    if census.paddings != 0 {
        return None;
    }
    census.paddings = PADDING_COUNT;
    Some(())
}

fn check_interior(census: &mut Census) -> Option<()> {
    let track = [Some(Mark::Bit1), None, Some(Mark::Cons)];
    let prefix = marked_prefix(&track);
    if prefix != [Mark::Bit1] {
        return None;
    }
    let longer = match decode_stack(&[Mark::Bit1, Mark::Cons])? {
        Decode::Value(v) => v,
        Decode::IllFormed => return None,
    };
    let got = decode(&track)?;
    let decodes_none = got == Decode::IllFormed;
    let decode_is_longer = got == Decode::Value(longer);
    if !decodes_none || decode_is_longer || longer != 1 {
        return None;
    }
    census.interior_prefix_len = as_u32(prefix.len())?;
    census.longer_stack_value = longer;
    census.interior_decodes_none = true;
    census.interior_decode_is_longer = false;
    census.interior_is_terminal_row = false;
    Some(())
}

fn check_rejected(census: &mut Census) -> Option<()> {
    let stacks: [&[Mark]; 4] = [
        &[],
        &[Mark::Bit0],
        &[Mark::ConsList],
        &[Mark::Bit0, Mark::ConsList],
    ];
    for stack in stacks {
        if decode_stack(stack)? != Decode::IllFormed {
            return None;
        }
        inc(&mut census.rejected_stacks)?;
    }
    Some(())
}

fn check_excluded(census: &mut Census) -> Option<()> {
    if source_number_row(EXCLUDED_VALUE) || positive_digit_row(9) || padding_row(9) {
        return None;
    }
    if encodable(EXCLUDED_VALUE).is_some() {
        return None;
    }
    let parent = encodable(128)??;
    if value(&parent)? != 128 || digit_length(&parent)? != 8 {
        return None;
    }
    let excluded = Positive::Bit0(Box::new(parent));
    if value(&excluded)? != EXCLUDED_VALUE {
        return None;
    }
    let len = digit_length(&excluded)?;
    if len != 9 || positive_digit_row(len) {
        return None;
    }
    census.digit_length_9 = len;
    census.digit_length_9_rows = 0;
    census.padding_9_rows = 0;
    Some(())
}

fn length_histogram(counts: &[u32; 9]) -> Option<()> {
    if counts[0] != 0 {
        return None;
    }
    for d in 1..=MAX_DIGIT_LENGTH {
        let expected = 1u32.checked_shl(d - 1)?;
        if counts[usize::try_from(d).ok()?] != expected {
            return None;
        }
    }
    Some(())
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn terminal_track_census() -> Option<Census> {
    let mut census = Census {
        sources: 0,
        positives: 0,
        none_sources: 0,
        paddings: 0,
        decode_terminal_rows: 0,
        marked_prefix_rows: 0,
        track_cells: 0,
        digit_mark_sum: 0,
        word_mark_sum: 0,
        digits_right_rows: 0,
        digits_right_cells: 0,
        encodable_rows: 0,
        number_sum: 0,
        max_digit_length: 0,
        length_counts: [0; 9],
        rejected_stacks: 0,
        interior_prefix_len: 0,
        longer_stack_value: 0,
        interior_decodes_none: false,
        interior_decode_is_longer: true,
        interior_is_terminal_row: true,
        digit_length_9: 0,
        digit_length_9_rows: 1,
        padding_9_rows: 1,
        every_natural: true,
        every_padding: true,
        every_track: true,
        transfer_discharged: true,
        m0_defined: true,
    };
    check_sources(&mut census)?;
    check_interior(&mut census)?;
    check_rejected(&mut census)?;
    check_excluded(&mut census)?;
    length_histogram(&census.length_counts)?;
    census.every_natural = false;
    census.every_padding = false;
    census.every_track = false;
    census.transfer_discharged = false;
    census.m0_defined = false;
    if census.sources != SOURCE_COUNT
        || census.positives != POSITIVE_COUNT
        || census.none_sources != NONE_COUNT
        || census.paddings != PADDING_COUNT
        || census.decode_terminal_rows != DECODE_TERMINAL_ROWS
        || census.marked_prefix_rows != MARKED_PREFIX_ROWS
        || census.track_cells != TRACK_CELLS
        || census.digit_mark_sum != DIGIT_MARK_SUM
        || census.word_mark_sum != DIGIT_MARK_SUM.checked_add(SOURCE_COUNT)?
        || census.digits_right_rows != DIGITS_RIGHT_ROWS
        || census.digits_right_cells != DIGITS_RIGHT_CELLS
        || census.encodable_rows != ENCODABLE_ROWS
        || census.number_sum != NUMBER_SUM
        || census.max_digit_length != MAX_DIGIT_LENGTH
        || census.rejected_stacks != REJECTED_STACKS
        || census.interior_prefix_len != 1
        || census.longer_stack_value != 1
        || !census.interior_decodes_none
        || census.interior_decode_is_longer
        || census.interior_is_terminal_row
        || census.digit_length_9 != 9
        || census.digit_length_9_rows != 0
        || census.padding_9_rows != 0
        || census.every_natural
        || census.every_padding
        || census.every_track
        || census.transfer_discharged
        || census.m0_defined
    {
        return None;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terminal_track_census_counts() {
        let five = Positive::Bit1(Box::new(Positive::Bit0(Box::new(Positive::One))));
        assert_eq!(value(&five), Some(5));
        assert_eq!(
            digits(&five),
            vec![Mark::Bit1, Mark::Bit0, Mark::Bit1]
        );
        assert_eq!(
            decode_stack(&[Mark::Bit1, Mark::Bit0, Mark::Bit1, Mark::Cons]),
            Some(Decode::Value(5))
        );
        assert_eq!(number(None), Some(0));
        assert_eq!(word(None), vec![Mark::Cons]);
        assert_eq!(
            decode(&[Some(Mark::Cons), None, None]),
            Some(Decode::Value(0))
        );

        let census = terminal_track_census().expect("census identities hold");
        assert_eq!(census.sources, SOURCE_COUNT);
        assert_eq!(census.positives, POSITIVE_COUNT);
        assert_eq!(census.none_sources, NONE_COUNT);
        assert_eq!(census.paddings, PADDING_COUNT);
        assert_eq!(census.decode_terminal_rows, DECODE_TERMINAL_ROWS);
        assert_eq!(census.marked_prefix_rows, MARKED_PREFIX_ROWS);
        assert_eq!(census.track_cells, TRACK_CELLS);
        assert_eq!(census.digit_mark_sum, DIGIT_MARK_SUM);
        assert_eq!(
            census.word_mark_sum,
            DIGIT_MARK_SUM.checked_add(SOURCE_COUNT).expect("word marks")
        );
        assert_eq!(census.digits_right_rows, DIGITS_RIGHT_ROWS);
        assert_eq!(census.digits_right_cells, DIGITS_RIGHT_CELLS);
        assert_eq!(census.encodable_rows, ENCODABLE_ROWS);
        assert_eq!(census.number_sum, NUMBER_SUM);
        assert_eq!(census.max_digit_length, MAX_DIGIT_LENGTH);
        assert_eq!(census.length_counts[1], 1);
        assert_eq!(census.length_counts[8], 128);
        assert_eq!(census.rejected_stacks, REJECTED_STACKS);
        assert_eq!(census.interior_prefix_len, 1);
        assert_eq!(census.longer_stack_value, 1);
        assert!(census.interior_decodes_none);
        assert!(!census.interior_decode_is_longer);
        assert!(!census.interior_is_terminal_row);
        assert!(!census.every_natural);
        assert!(!census.every_padding);
        assert!(!census.every_track);
        assert!(!census.transfer_discharged);
        assert!(!census.m0_defined);
    }

    /// Digit length 9, padding 9, and an interior blank are not terminal rows.
    #[test]
    fn terminal_track_outside_rows_are_not_counted() {
        assert!(source_number_row(0));
        assert!(source_number_row(255));
        assert!(!source_number_row(256));
        assert!(positive_digit_row(1));
        assert!(positive_digit_row(8));
        assert!(!positive_digit_row(0));
        assert!(!positive_digit_row(9));
        assert!(padding_row(0));
        assert!(padding_row(8));
        assert!(!padding_row(9));
        assert!(encodable(256).is_none());

        let track = [Some(Mark::Bit1), None, Some(Mark::Cons)];
        assert_eq!(marked_prefix(&track), vec![Mark::Bit1]);
        assert_eq!(decode(&track), Some(Decode::IllFormed));
        assert_eq!(
            decode_stack(&[Mark::Bit1, Mark::Cons]),
            Some(Decode::Value(1))
        );
        assert_eq!(decode_stack(&[]), Some(Decode::IllFormed));
        assert_eq!(decode_stack(&[Mark::Bit0]), Some(Decode::IllFormed));
        assert_eq!(decode_stack(&[Mark::ConsList]), Some(Decode::IllFormed));
        assert_eq!(
            decode_stack(&[Mark::Bit0, Mark::ConsList]),
            Some(Decode::IllFormed)
        );
        assert_eq!(decode_stack(&[Mark::Cons]), Some(Decode::Value(0)));

        let census = terminal_track_census().expect("census identities hold");
        assert_eq!(census.digit_length_9, 9);
        assert_eq!(census.digit_length_9_rows, 0);
        assert_eq!(census.padding_9_rows, 0);
        assert_eq!(census.decode_terminal_rows, DECODE_TERMINAL_ROWS);
        assert!(!census.interior_is_terminal_row);
        assert!(!census.transfer_discharged);
        assert!(!census.m0_defined);
    }
}
