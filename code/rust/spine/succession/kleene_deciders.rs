//! DER-16226 (`KLEENEDECIDERS`).
//!
//! Finite census of `lean4/Computation/KleeneDeciders.lean`. The Lean file is
//! unchanged. It imports `Computation.DiagonalHalting`. This census does not
//! redo `realises`, `negation`, or `precompose`, and it does not decide
//! self-halting. Those four stay in Lean. No agreement with `Nat.Partrec` is
//! claimed. No floating value is formed. Overflow is a failed check, not a
//! wrapped success.
//!
//! `pair a b` is `b*b+a` when `a<b`, and `a*a+a+b` otherwise. `encode` sends
//! zero, succ, left, and right to 0, 1, 2, and 3. The compound codes are
//! `4*pair+4`, `4*pair+6`, `4*pair+5`, and `4*encode+7`. `bit true` is 0 and
//! `bit false` is 1. `flip` is `prec succ zero`.
//!
//! Task: for `a` and `b` from 0 through 8, check the shell
//! `max*max <= pair < (max+1)*(max+1)` and that the 81 pair values are
//! pairwise distinct. Check that the 56 codes — the 4 atoms, pair and comp
//! and prec of two atoms, and search of one atom — have pairwise distinct
//! encode values. A code of depth 2 is not a row of that class. For `x` from
//! 0 through 8, check that zero returns 0 and succ returns `x+1`, and that no
//! other value at most 8 is returned. For `a` and `b` from 0 through 8, check
//! that left returns `a` and right returns `b` on `pair a b`. Check that pair
//! of zero and succ returns `pair 0 (x+1)`, and that comp of succ after succ
//! returns `x+2`. Check that flip at 0 returns 1 and at 1 returns 0, and not
//! the other value. Check that comp of flip after zero returns 1 on `x` from
//! 0 through 8, and that comp of flip after comp of succ after zero returns 0
//! on `x` from 0 through 4. For `n` from 0 through 8, check that right of
//! `pair 0 n` returns `n`. Check that search of right at `pair 0 0` returns
//! 0, and that input 1 has no output `k <= 8`.
//!
//! Comparison class: those 81 pairs, those 56 codes, and the named evaluation
//! rows. The two bit values are rows of the encoding, not deciders. The nine
//! right-of-`pair 0 n` checks are the `a = 0` slice of the 81 right rows, not
//! a second carrier. A code of depth 2 is not a code-class row. The flip
//! compositions are evaluation rows outside that class.
//!
//! Cost: 355 checked rows. The bound 8 is the largest pair coordinate, the
//! largest zero and succ input, and the largest output candidate on those
//! rows and on the one diverging search. It is not a bound on every returned
//! integer: succ at 8 returns 9, and `pair 0 9` is 81.

/// Largest pair coordinate, zero or succ input, and output candidate.
pub const OUTPUT_BOUND: u32 = 8;

/// Largest input of comp of flip after comp of succ after zero.
pub const DEEPER_INPUT_MAX: u32 = 4;

/// Pairs with both coordinates in `0..=8`: `9*9`.
pub const PAIR_ROWS: u32 = 81;

/// Four atoms, three binary compounds of atoms, and search of one atom.
pub const CODE_ROWS: u32 = 56;

/// Inputs `0..=8` for zero, for succ, and for comp of flip after zero.
pub const INPUT_ROWS: u32 = 9;

/// Inputs `0..=4` for the deeper flip composition.
pub const DEEPER_ROWS: u32 = 5;

/// The two flip inputs, 0 and 1.
pub const FLIP_ROWS: u32 = 2;

/// `bit true`.
pub const BIT_TRUE: u32 = 0;

/// `bit false`.
pub const BIT_FALSE: u32 = 1;

/// The two bit values.
pub const BIT_ROWS: u32 = 2;

/// Search of right at `pair 0 0` returns this index.
pub const SEARCH_AT_ZERO: u32 = 0;

/// One search row inside the bound has no output `k <= 8`.
pub const DIVERGING_ROWS: u32 = 1;

/// Self-halting is not a row of this census.
pub const SELF_HALTING_ROWS: u32 = 0;

/// A code of depth 2 is not a row of the 56.
pub const DEPTH_TWO_ROWS: u32 = 0;

/// Checked rows. The nine `right (pair 0 n)` rows sit inside `RIGHT` and are
/// not added again. Depth 2 and self-halting add nothing.
pub const COST: u32 = 355;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub pair_rows: u32,
    pub pair_distinct: u32,
    pub code_rows: u32,
    pub encodes_distinct: u32,
    pub depth_two_rows: u32,
    pub zero_rows: u32,
    pub succ_rows: u32,
    pub left_rows: u32,
    pub right_rows: u32,
    pub right_zero_rows: u32,
    pub pair_program_rows: u32,
    pub comp_succ_rows: u32,
    pub flip_rows: u32,
    pub flip_at_zero: u32,
    pub flip_at_one: u32,
    pub comp_flip_zero_rows: u32,
    pub comp_flip_deeper_rows: u32,
    pub search_rows: u32,
    pub search_at_zero: u32,
    pub diverging_rows: u32,
    pub search_outputs_at_one: u32,
    pub bit_rows: u32,
    pub bit_true: u32,
    pub bit_false: u32,
    pub self_halting_rows: u32,
    pub cost: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Code {
    Zero,
    Succ,
    Left,
    Right,
    Pair(Box<Code>, Box<Code>),
    Comp(Box<Code>, Box<Code>),
    Prec(Box<Code>, Box<Code>),
    Search(Box<Code>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Step {
    Value(u32),
    /// No output whose search index is at most [`OUTPUT_BOUND`].
    /// This is not a claim about every larger index.
    NoOutputAtMostBound,
}

/// `true` is 0 and `false` is 1.
pub fn bit(value: bool) -> u32 {
    if value {
        BIT_TRUE
    } else {
        BIT_FALSE
    }
}

/// Square-shell pairing. `a < b` selects the `b*b+a` shell.
pub fn pair(a: u32, b: u32) -> Option<u32> {
    if a < b {
        b.checked_mul(b)?.checked_add(a)
    } else {
        a.checked_mul(a)?.checked_add(a)?.checked_add(b)
    }
}

/// `max*max <= pair < (max+1)*(max+1)`.
pub fn shell(a: u32, b: u32) -> Option<bool> {
    let value = pair(a, b)?;
    let max = if a > b { a } else { b };
    let low = max.checked_mul(max)?;
    let next = max.checked_add(1)?;
    let high = next.checked_mul(next)?;
    Some(low <= value && value < high)
}

/// Inverse of [`pair`] on the value's shell. Overflow is a failed check.
pub fn unpair(n: u32) -> Option<(u32, u32)> {
    let mut max = 0u32;
    loop {
        let square = max.checked_mul(max)?;
        let next = max.checked_add(1)?;
        let next_square = next.checked_mul(next)?;
        if square <= n && n < next_square {
            let offset = n.checked_sub(square)?;
            if offset < max {
                return Some((offset, max));
            }
            return Some((max, offset.checked_sub(max)?));
        }
        if square > n {
            return None;
        }
        max = next;
    }
}

fn encode(code: &Code) -> Option<u32> {
    match code {
        Code::Zero => Some(0),
        Code::Succ => Some(1),
        Code::Left => Some(2),
        Code::Right => Some(3),
        Code::Pair(left, right) => {
            let packed = pair(encode(left)?, encode(right)?)?;
            packed.checked_mul(4)?.checked_add(4)
        }
        Code::Comp(outer, inner) => {
            let packed = pair(encode(outer)?, encode(inner)?)?;
            packed.checked_mul(4)?.checked_add(6)
        }
        Code::Prec(base, step) => {
            let packed = pair(encode(base)?, encode(step)?)?;
            packed.checked_mul(4)?.checked_add(5)
        }
        Code::Search(body) => encode(body)?.checked_mul(4)?.checked_add(7),
    }
}

fn depth(code: &Code) -> Option<u32> {
    match code {
        Code::Zero | Code::Succ | Code::Left | Code::Right => Some(0),
        Code::Pair(left, right) | Code::Comp(left, right) | Code::Prec(left, right) => {
            let child = depth(left)?.max(depth(right)?);
            child.checked_add(1)
        }
        Code::Search(body) => depth(body)?.checked_add(1),
    }
}

/// A code-class row is an atom or a compound of atoms. Depth 2 is excluded.
pub fn code_row(code: &Code) -> bool {
    matches!(depth(code), Some(d) if d <= 1)
}

fn atoms() -> [Code; 4] {
    [Code::Zero, Code::Succ, Code::Left, Code::Right]
}

fn class_codes() -> Vec<Code> {
    let atom = atoms();
    let mut codes = Vec::new();
    for item in &atom {
        codes.push(item.clone());
    }
    for left in &atom {
        for right in &atom {
            codes.push(Code::Pair(Box::new(left.clone()), Box::new(right.clone())));
            codes.push(Code::Comp(Box::new(left.clone()), Box::new(right.clone())));
            codes.push(Code::Prec(Box::new(left.clone()), Box::new(right.clone())));
        }
    }
    for item in &atom {
        codes.push(Code::Search(Box::new(item.clone())));
    }
    codes
}

fn flip() -> Code {
    Code::Prec(Box::new(Code::Succ), Box::new(Code::Zero))
}

fn comp_flip_after_zero() -> Code {
    Code::Comp(Box::new(flip()), Box::new(Code::Zero))
}

fn comp_flip_after_succ_zero() -> Code {
    let inner = Code::Comp(Box::new(Code::Succ), Box::new(Code::Zero));
    Code::Comp(Box::new(flip()), Box::new(inner))
}

fn search_right() -> Code {
    Code::Search(Box::new(Code::Right))
}

fn depth_two_witness() -> Code {
    Code::Pair(
        Box::new(Code::Pair(Box::new(Code::Zero), Box::new(Code::Zero))),
        Box::new(Code::Zero),
    )
}

fn eval(code: &Code, input: u32) -> Option<Step> {
    match code {
        Code::Zero => Some(Step::Value(0)),
        Code::Succ => Some(Step::Value(input.checked_add(1)?)),
        Code::Left => {
            let (left, _) = unpair(input)?;
            Some(Step::Value(left))
        }
        Code::Right => {
            let (_, right) = unpair(input)?;
            Some(Step::Value(right))
        }
        Code::Pair(left, right) => match (eval(left, input)?, eval(right, input)?) {
            (Step::Value(y), Step::Value(z)) => Some(Step::Value(pair(y, z)?)),
            _ => Some(Step::NoOutputAtMostBound),
        },
        Code::Comp(outer, inner) => match eval(inner, input)? {
            Step::Value(y) => eval(outer, y),
            Step::NoOutputAtMostBound => Some(Step::NoOutputAtMostBound),
        },
        Code::Prec(base, step) => {
            let (x, n) = unpair(input)?;
            eval_prec(base, step, x, n)
        }
        Code::Search(body) => eval_search(body, input),
    }
}

fn eval_prec(base: &Code, step: &Code, x: u32, n: u32) -> Option<Step> {
    if n > OUTPUT_BOUND {
        return None;
    }
    if n == 0 {
        return eval(base, x);
    }
    let prev = n.checked_sub(1)?;
    let old = match eval_prec(base, step, x, prev)? {
        Step::Value(value) => value,
        Step::NoOutputAtMostBound => return Some(Step::NoOutputAtMostBound),
    };
    let packed = pair(prev, old)?;
    let arg = pair(x, packed)?;
    eval(step, arg)
}

fn eval_search(body: &Code, input: u32) -> Option<Step> {
    let (x, mut index) = unpair(input)?;
    loop {
        if index > OUTPUT_BOUND {
            return Some(Step::NoOutputAtMostBound);
        }
        let arg = pair(x, index)?;
        match eval(body, arg)? {
            Step::Value(0) => return Some(Step::Value(index)),
            Step::Value(_) => index = index.checked_add(1)?,
            Step::NoOutputAtMostBound => return Some(Step::NoOutputAtMostBound),
        }
    }
}

/// The zero and succ rules, used to count values at most the bound.
fn atom_accepts(code: &Code, input: u32, output: u32) -> Option<bool> {
    match code {
        Code::Zero => Some(output == 0),
        Code::Succ => Some(output == input.checked_add(1)?),
        _ => None,
    }
}

fn outputs_at_most(code: &Code, input: u32) -> Option<u32> {
    let mut hits = 0u32;
    for candidate in 0..=OUTPUT_BOUND {
        if atom_accepts(code, input, candidate)? {
            hits = hits.checked_add(1)?;
        }
    }
    Some(hits)
}

fn value_is(code: &Code, input: u32, expected: u32) -> Option<bool> {
    match eval(code, input)? {
        Step::Value(value) => Some(value == expected),
        Step::NoOutputAtMostBound => Some(false),
    }
}

fn all_distinct(values: &[u32]) -> Option<bool> {
    let n = u32::try_from(values.len()).ok()?;
    let mut i = 0u32;
    while i < n {
        let mut j = i.checked_add(1)?;
        while j < n {
            let left = *values.get(usize::try_from(i).ok()?)?;
            let right = *values.get(usize::try_from(j).ok()?)?;
            if left == right {
                return Some(false);
            }
            j = j.checked_add(1)?;
        }
        i = i.checked_add(1)?;
    }
    Some(true)
}

fn coordinate_row(a: u32, b: u32) -> bool {
    a <= OUTPUT_BOUND && b <= OUTPUT_BOUND
}

fn row_cost(census: &Census) -> Option<u32> {
    let mut cost = 0u32;
    for part in [
        census.pair_rows,
        census.code_rows,
        census.zero_rows,
        census.succ_rows,
        census.left_rows,
        census.right_rows,
        census.pair_program_rows,
        census.comp_succ_rows,
        census.flip_rows,
        census.comp_flip_zero_rows,
        census.comp_flip_deeper_rows,
        census.search_rows,
        census.diverging_rows,
        census.bit_rows,
    ] {
        cost = cost.checked_add(part)?;
    }
    Some(cost)
}

/// One pass over the comparison class. A failed arithmetic or row check returns nothing.
pub fn kleene_deciders_census() -> Option<Census> {
    let mut pair_values = Vec::new();
    let mut pair_rows = 0u32;
    for a in 0..=OUTPUT_BOUND {
        for b in 0..=OUTPUT_BOUND {
            if !coordinate_row(a, b) || shell(a, b)? != true {
                return None;
            }
            pair_values.push(pair(a, b)?);
            pair_rows = pair_rows.checked_add(1)?;
        }
    }
    if pair_rows != PAIR_ROWS || all_distinct(&pair_values)? != true {
        return None;
    }

    let codes = class_codes();
    let mut encodes = Vec::new();
    let mut code_rows = 0u32;
    for code in &codes {
        if !code_row(code) || depth(code)? > 1 {
            return None;
        }
        encodes.push(encode(code)?);
        code_rows = code_rows.checked_add(1)?;
    }
    if code_rows != CODE_ROWS || all_distinct(&encodes)? != true {
        return None;
    }
    let witness = depth_two_witness();
    if code_row(&witness) || depth(&witness)? != 2 {
        return None;
    }
    if code_row(&comp_flip_after_zero()) || code_row(&comp_flip_after_succ_zero()) {
        return None;
    }

    let mut zero_rows = 0u32;
    let mut succ_rows = 0u32;
    for x in 0..=OUTPUT_BOUND {
        if outputs_at_most(&Code::Zero, x)? != 1 || value_is(&Code::Zero, x, 0)? != true {
            return None;
        }
        zero_rows = zero_rows.checked_add(1)?;
        let expected = x.checked_add(1)?;
        let hits = if expected <= OUTPUT_BOUND { 1 } else { 0 };
        if outputs_at_most(&Code::Succ, x)? != hits || value_is(&Code::Succ, x, expected)? != true {
            return None;
        }
        succ_rows = succ_rows.checked_add(1)?;
    }
    if zero_rows != INPUT_ROWS || succ_rows != INPUT_ROWS {
        return None;
    }

    let mut left_rows = 0u32;
    let mut right_rows = 0u32;
    let mut right_zero_rows = 0u32;
    for a in 0..=OUTPUT_BOUND {
        for b in 0..=OUTPUT_BOUND {
            let input = pair(a, b)?;
            if value_is(&Code::Left, input, a)? != true || value_is(&Code::Right, input, b)? != true {
                return None;
            }
            left_rows = left_rows.checked_add(1)?;
            right_rows = right_rows.checked_add(1)?;
            if a == 0 && value_is(&Code::Right, input, b)? == true {
                right_zero_rows = right_zero_rows.checked_add(1)?;
            }
        }
    }
    if left_rows != PAIR_ROWS || right_rows != PAIR_ROWS || right_zero_rows != INPUT_ROWS {
        return None;
    }

    let paired = Code::Pair(Box::new(Code::Zero), Box::new(Code::Succ));
    let composed = Code::Comp(Box::new(Code::Succ), Box::new(Code::Succ));
    if !code_row(&paired) || !code_row(&composed) || !code_row(&flip()) || !code_row(&search_right()) {
        return None;
    }
    let mut pair_program_rows = 0u32;
    let mut comp_succ_rows = 0u32;
    for x in 0..=OUTPUT_BOUND {
        let image = pair(0, x.checked_add(1)?)?;
        let twice = x.checked_add(2)?;
        if value_is(&paired, x, image)? != true || value_is(&composed, x, twice)? != true {
            return None;
        }
        pair_program_rows = pair_program_rows.checked_add(1)?;
        comp_succ_rows = comp_succ_rows.checked_add(1)?;
    }

    let mut flip_rows = 0u32;
    if value_is(&flip(), 0, 1)? != true || value_is(&flip(), 0, 0)? != false {
        return None;
    }
    flip_rows = flip_rows.checked_add(1)?;
    if value_is(&flip(), 1, 0)? != true || value_is(&flip(), 1, 1)? != false {
        return None;
    }
    flip_rows = flip_rows.checked_add(1)?;
    for candidate in 0..=OUTPUT_BOUND {
        let at_zero = value_is(&flip(), 0, candidate)?;
        let at_one = value_is(&flip(), 1, candidate)?;
        if at_zero != (candidate == 1) || at_one != (candidate == 0) {
            return None;
        }
    }

    let flip_zero = comp_flip_after_zero();
    let flip_deeper = comp_flip_after_succ_zero();
    let mut comp_flip_zero_rows = 0u32;
    for x in 0..=OUTPUT_BOUND {
        if value_is(&flip_zero, x, 1)? != true {
            return None;
        }
        comp_flip_zero_rows = comp_flip_zero_rows.checked_add(1)?;
    }
    let mut comp_flip_deeper_rows = 0u32;
    for x in 0..=DEEPER_INPUT_MAX {
        if value_is(&flip_deeper, x, 0)? != true {
            return None;
        }
        comp_flip_deeper_rows = comp_flip_deeper_rows.checked_add(1)?;
    }
    if comp_flip_zero_rows != INPUT_ROWS || comp_flip_deeper_rows != DEEPER_ROWS {
        return None;
    }

    let search = search_right();
    let at_zero = pair(0, 0)?;
    let at_one = pair(0, 1)?;
    if at_zero != 0 || at_one != 1 {
        return None;
    }
    if value_is(&search, at_zero, SEARCH_AT_ZERO)? != true {
        return None;
    }
    let mut search_outputs_at_one = 0u32;
    for k in 0..=OUTPUT_BOUND {
        if value_is(&search, at_one, k)? == true {
            search_outputs_at_one = search_outputs_at_one.checked_add(1)?;
        }
    }
    if search_outputs_at_one != 0 {
        return None;
    }
    if !matches!(eval(&search, at_one)?, Step::NoOutputAtMostBound) {
        return None;
    }

    let mut bit_rows = 0u32;
    if bit(true) != BIT_TRUE {
        return None;
    }
    bit_rows = bit_rows.checked_add(1)?;
    if bit(false) != BIT_FALSE || bit(true) == bit(false) {
        return None;
    }
    bit_rows = bit_rows.checked_add(1)?;

    let census = Census {
        pair_rows,
        pair_distinct: pair_rows,
        code_rows,
        encodes_distinct: code_rows,
        depth_two_rows: DEPTH_TWO_ROWS,
        zero_rows,
        succ_rows,
        left_rows,
        right_rows,
        right_zero_rows,
        pair_program_rows,
        comp_succ_rows,
        flip_rows,
        flip_at_zero: 1,
        flip_at_one: 0,
        comp_flip_zero_rows,
        comp_flip_deeper_rows,
        search_rows: 1,
        search_at_zero: SEARCH_AT_ZERO,
        diverging_rows: DIVERGING_ROWS,
        search_outputs_at_one,
        bit_rows,
        bit_true: bit(true),
        bit_false: bit(false),
        self_halting_rows: SELF_HALTING_ROWS,
        cost: 0,
    };
    let cost = row_cost(&census)?;
    if cost != COST || census.right_zero_rows != INPUT_ROWS {
        return None;
    }
    Some(Census { cost, ..census })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kleene_deciders_census_counts() {
        assert_eq!(pair(0, 0), Some(0));
        assert_eq!(pair(0, 1), Some(1));
        assert_eq!(pair(1, 0), Some(2));
        assert_eq!(pair(1, 1), Some(3));
        assert_eq!(bit(true), BIT_TRUE);
        assert_eq!(bit(false), BIT_FALSE);
        assert_ne!(bit(true), bit(false));

        let census = kleene_deciders_census().expect("census arithmetic fits");
        assert_eq!(census.pair_rows, PAIR_ROWS);
        assert_eq!(census.pair_distinct, PAIR_ROWS);
        assert_eq!(census.code_rows, CODE_ROWS);
        assert_eq!(census.encodes_distinct, CODE_ROWS);
        assert_eq!(census.depth_two_rows, DEPTH_TWO_ROWS);
        assert_eq!(census.zero_rows, INPUT_ROWS);
        assert_eq!(census.succ_rows, INPUT_ROWS);
        assert_eq!(census.left_rows, PAIR_ROWS);
        assert_eq!(census.right_rows, PAIR_ROWS);
        assert_eq!(census.right_zero_rows, INPUT_ROWS);
        assert_eq!(census.pair_program_rows, INPUT_ROWS);
        assert_eq!(census.comp_succ_rows, INPUT_ROWS);
        assert_eq!(census.flip_rows, FLIP_ROWS);
        assert_eq!(census.flip_at_zero, 1);
        assert_eq!(census.flip_at_one, 0);
        assert_ne!(census.flip_at_zero, 0);
        assert_ne!(census.flip_at_one, 1);
        assert_eq!(census.comp_flip_zero_rows, INPUT_ROWS);
        assert_eq!(census.comp_flip_deeper_rows, DEEPER_ROWS);
        assert_eq!(census.search_rows, 1);
        assert_eq!(census.search_at_zero, SEARCH_AT_ZERO);
        assert_eq!(census.diverging_rows, DIVERGING_ROWS);
        assert_eq!(census.search_outputs_at_one, 0);
        assert_eq!(census.bit_rows, BIT_ROWS);
        assert_eq!(census.bit_true, BIT_TRUE);
        assert_eq!(census.bit_false, BIT_FALSE);
        assert_eq!(census.self_halting_rows, SELF_HALTING_ROWS);
        assert_eq!(census.cost, COST);
    }

    /// A code of depth 2 is not a row. A coordinate of 9 is not a pair row.
    /// An output candidate of 9 is not a row of the diverging search.
    /// Self-halting is not decided here.
    #[test]
    fn kleene_deciders_outside_rows_are_not_counted() {
        let witness = depth_two_witness();
        assert!(!code_row(&witness));
        assert_eq!(depth(&witness), Some(2));
        assert!(!code_row(&comp_flip_after_zero()));
        assert!(!code_row(&comp_flip_after_succ_zero()));
        assert!(code_row(&flip()));
        assert!(code_row(&search_right()));

        assert!(coordinate_row(OUTPUT_BOUND, OUTPUT_BOUND));
        assert!(!coordinate_row(OUTPUT_BOUND.checked_add(1).expect("9 fits"), 0));
        assert!(!coordinate_row(0, 9));
        assert!(9 > OUTPUT_BOUND);

        let census = kleene_deciders_census().expect("census arithmetic fits");
        assert_eq!(census.depth_two_rows, 0);
        assert_eq!(census.self_halting_rows, 0);
        assert_eq!(census.search_outputs_at_one, 0);
        assert_eq!(census.diverging_rows, 1);
        assert_ne!(census.cost, 0);
    }
}
