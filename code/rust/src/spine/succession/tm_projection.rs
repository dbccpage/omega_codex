//! DER-16222 (`TMPROJECTION`).
//!
//! Finite census of `lean4/Computation/TMProjection.lean`. The Lean file is
//! unchanged. `eraseRun`, `scanRun`, and every longer word stay there. This
//! census does not close DER-16223. It does not reuse the one-state machine
//! from DER-16212, and it does not call `tfqm_genesis_tm::tm_step`. No
//! floating value is formed. Overflow is a failed check, not a wrapped
//! success.
//!
//! `fstMachine` is the eight-state program. State 0 on any cell moves right
//! into state 1. State 1 on `some b` writes blank and enters 3 if `b` is
//! true and 2 if `b` is false. State 2 moves right into 4. State 3 moves
//! right into 5. State 4 on false and state 5 on true move right into 1.
//! State 4 on true and state 5 on false write blank and enter 6. State 6
//! moves right into 7. State 7 on `some` cell writes blank and enters 6.
//! Every other pair halts. The step is `TuringRewriting.step`: the head
//! starts blank, the right list is the word, moving off a list reads blank,
//! and a write replaces the head.
//!
//! `initial` puts state 0 on a blank head before the word. `output` reverses
//! the left list, appends the head and the right list, and drops blanks.
//! `clock` at budget 0 returns the configuration and cost 0 when halted, and
//! nothing when a step exists. A larger budget returns the halted pair with
//! the step count. `dec` reads equal adjacent bits into the first component.
//! At the first mismatch that clause returns the empty first component and
//! the remaining second component; equal bits already read stay in front of
//! it. A word shorter than 2 decodes to two empty lists. `tpair` doubles the
//! first word, appends true then false, then appends the second word.
//!
//! Task: check `fst_all` on every word of length 0 through 6, check budget 0
//! on each of those words, check `fst_pair` on every pair of words of length
//! 0 through 3, and check one tape whose cells are some true, blank, and
//! some false. Comparison class: those words, those pairs, and that one
//! tape. A word of length 7 is not a row. A pair whose component has length
//! 4 is not a row. Cost: the transition count `k` against the budget
//! `3|w|+1`.

/// Eight states. A ninth state is not a row.
pub const STATES: u8 = 8;

/// Greatest word length in the `fst_all` class. The lengths are 0 through 6.
pub const WORD_LEN_MAX: usize = 6;

/// Words of length 0 through 6: `2^7 - 1`.
pub const WORDS: u32 = 127;

/// Greatest component length in the `fst_pair` class. The lengths are 0 through 3.
pub const PAIR_LEN_MAX: usize = 3;

/// Words of length 0 through 3: `2^4 - 1`.
pub const PAIR_WORDS: u32 = 15;

/// Pairs of those words: `15 * 15`.
pub const PAIRS: u32 = 225;

/// One tape: some true, blank, some false.
pub const BLANK_SKIP_ROWS: u32 = 1;

/// A tape cell. Blank is `None`. False is zero. True is one.
pub type Cell = Option<bool>;

/// A statement this program can select. It never selects move left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    Write(Cell),
    MoveRight,
}

/// One enabled transition of `fstMachine`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trans {
    pub next: u8,
    pub stmt: Stmt,
}

/// State, scanned cell, left cells nearest first, and right cells nearest first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cfg {
    pub q: u8,
    pub head: Cell,
    pub left: Vec<Cell>,
    pub right: Vec<Cell>,
}

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub words: u32,
    pub fst_all: u32,
    pub budget_zero_none: u32,
    pub pairs: u32,
    pub fst_pair: u32,
    pub dec_tpair: u32,
    pub blank_skip: u32,
    pub length_seven_rows: u32,
    pub component_four_rows: u32,
}

/// `true` when the word has length 0 through 6.
pub fn word_in_census(word: &[bool]) -> bool {
    word.len() <= WORD_LEN_MAX
}

/// `true` when a pair component has length 0 through 3.
pub fn component_in_census(word: &[bool]) -> bool {
    word.len() <= PAIR_LEN_MAX
}

/// The Lean match for `fstMachine`, including the halting pairs.
pub fn fst_machine(q: u8, cell: Cell) -> Option<Trans> {
    match (q, cell) {
        (0, _) => Some(Trans {
            next: 1,
            stmt: Stmt::MoveRight,
        }),
        (1, Some(bit)) => Some(Trans {
            next: if bit { 3 } else { 2 },
            stmt: Stmt::Write(None),
        }),
        (2, _) => Some(Trans {
            next: 4,
            stmt: Stmt::MoveRight,
        }),
        (3, _) => Some(Trans {
            next: 5,
            stmt: Stmt::MoveRight,
        }),
        (4, Some(false)) | (5, Some(true)) => Some(Trans {
            next: 1,
            stmt: Stmt::MoveRight,
        }),
        (4, Some(true)) | (5, Some(false)) => Some(Trans {
            next: 6,
            stmt: Stmt::Write(None),
        }),
        (6, _) => Some(Trans {
            next: 7,
            stmt: Stmt::MoveRight,
        }),
        (7, Some(_)) => Some(Trans {
            next: 6,
            stmt: Stmt::Write(None),
        }),
        _ => None,
    }
}

/// Blank head before the word, in state 0. This is Lean `initial 0`.
pub fn initial(word: &[bool]) -> Cfg {
    Cfg {
        q: 0,
        head: None,
        left: Vec::new(),
        right: word.iter().copied().map(Some).collect(),
    }
}

/// Cells from far left to far right, blanks included.
pub fn tape_order(cfg: &Cfg) -> Vec<Cell> {
    let mut cells = Vec::new();
    cells.extend(cfg.left.iter().rev().copied());
    cells.push(cfg.head);
    cells.extend(cfg.right.iter().copied());
    cells
}

/// Occupied cells in tape order. Blanks are dropped. This is Lean `output`.
pub fn output(cfg: &Cfg) -> Vec<bool> {
    tape_order(cfg).into_iter().flatten().collect()
}

/// One `TuringRewriting.step` of `fstMachine`. Moving off a list reads blank.
pub fn step(cfg: &Cfg) -> Option<Cfg> {
    let trans = fst_machine(cfg.q, cfg.head)?;
    Some(match trans.stmt {
        Stmt::Write(cell) => Cfg {
            q: trans.next,
            head: cell,
            left: cfg.left.clone(),
            right: cfg.right.clone(),
        },
        Stmt::MoveRight => Cfg {
            q: trans.next,
            head: cfg.right.first().copied().unwrap_or(None),
            left: cons(cfg.head, &cfg.left),
            right: tail(&cfg.right),
        },
    })
}

/// Lean `clock` for `fstMachine`. `Some((z, k))` has no step. `k` is the
/// number of transitions taken. Nothing means a step was still enabled at
/// the budget.
pub fn clock(budget: u32, start: &Cfg) -> Option<(Cfg, u32)> {
    let mut cfg = start.clone();
    let mut used = 0u32;
    loop {
        match step(&cfg) {
            None => return Some((cfg, used)),
            Some(next) => {
                if used == budget {
                    return None;
                }
                used = used.checked_add(1)?;
                cfg = next;
            }
        }
    }
}

/// Lean `dec`. Equal adjacent bits extend the first component. The first
/// mismatch drops those two bits and leaves the tail as the second component.
/// A word shorter than 2 yields two empty lists.
pub fn dec(word: &[bool]) -> (Vec<bool>, Vec<bool>) {
    let mut first = Vec::new();
    let mut index = 0usize;
    loop {
        let Some(second) = index.checked_add(1) else {
            return (first, Vec::new());
        };
        if second >= word.len() {
            return (first, Vec::new());
        }
        let left = word[index];
        let right = word[second];
        let Some(after) = second.checked_add(1) else {
            return (first, Vec::new());
        };
        if left != right {
            return (first, word[after..].to_vec());
        }
        first.push(left);
        index = after;
    }
}

/// Lean `tpair`: doubled first word, then true, false, then the second word.
pub fn tpair(first: &[bool], second: &[bool]) -> Option<Vec<bool>> {
    let mut out = Vec::new();
    for bit in first {
        out.push(*bit);
        out.push(*bit);
    }
    out.push(true);
    out.push(false);
    out.extend_from_slice(second);
    Some(out)
}

/// Budget `3|w|+1`, or nothing if that product does not fit in `u32`.
pub fn projection_budget(len: usize) -> Option<u32> {
    u32::try_from(len).ok()?.checked_mul(3)?.checked_add(1)
}

/// `fst_all` on one word: the clock returns, the cost is at most the budget,
/// the machine is halted, and the output is the first component of `dec`.
pub fn fst_all_holds(word: &[bool]) -> bool {
    let Some(budget) = projection_budget(word.len()) else {
        return false;
    };
    let Some((halted, cost)) = clock(budget, &initial(word)) else {
        return false;
    };
    cost <= budget && step(&halted).is_none() && output(&halted) == dec(word).0
}

/// `fst_pair` on one pair, together with `dec (tpair x y) = (x, y)`.
pub fn fst_pair_holds(first: &[bool], second: &[bool]) -> bool {
    let Some(paired) = tpair(first, second) else {
        return false;
    };
    let (left, right) = dec(&paired);
    if left != first || right != second {
        return false;
    }
    let Some(budget) = projection_budget(paired.len()) else {
        return false;
    };
    let Some((halted, cost)) = clock(budget, &initial(&paired)) else {
        return false;
    };
    cost <= budget && step(&halted).is_none() && output(&halted) == first
}

/// Tape order some true, blank, some false. The blank is not an output bit.
pub fn blank_between_true_and_false() -> Cfg {
    Cfg {
        q: 0,
        head: None,
        left: vec![Some(true)],
        right: vec![Some(false)],
    }
}

/// Every word of length 0 through `max_len`, when `max_len` is at most 6.
pub fn census_words(max_len: usize) -> Option<Vec<Vec<bool>>> {
    if max_len > WORD_LEN_MAX {
        return None;
    }
    let mut words = vec![Vec::new()];
    for len in 1..=max_len {
        let patterns = 1u32.checked_shl(u32::try_from(len).ok()?)?;
        for mask in 0..patterns {
            let mut word = Vec::with_capacity(len);
            for bit in 0..len {
                let shift = u32::try_from(bit).ok()?;
                word.push(((mask >> shift) & 1) == 1);
            }
            words.push(word);
        }
    }
    Some(words)
}

/// One pass over the comparison class. A failed row stays uncounted.
/// Length 7 and component length 4 are not visited.
pub fn tm_projection_census() -> Option<Census> {
    let words = census_words(WORD_LEN_MAX)?;
    let pair_words = census_words(PAIR_LEN_MAX)?;
    let mut census = Census {
        words: 0,
        fst_all: 0,
        budget_zero_none: 0,
        pairs: 0,
        fst_pair: 0,
        dec_tpair: 0,
        blank_skip: 0,
        length_seven_rows: 0,
        component_four_rows: 0,
    };
    for word in &words {
        if !word_in_census(word) {
            return None;
        }
        census.words = census.words.checked_add(1)?;
        if fst_all_holds(word) {
            census.fst_all = census.fst_all.checked_add(1)?;
        }
        if clock(0, &initial(word)).is_none() {
            census.budget_zero_none = census.budget_zero_none.checked_add(1)?;
        }
    }
    for first in &pair_words {
        if !component_in_census(first) {
            return None;
        }
        for second in &pair_words {
            if !component_in_census(second) {
                return None;
            }
            census.pairs = census.pairs.checked_add(1)?;
            let paired = tpair(first, second)?;
            let (left, right) = dec(&paired);
            if left == *first && right == *second {
                census.dec_tpair = census.dec_tpair.checked_add(1)?;
            }
            if fst_pair_holds(first, second) {
                census.fst_pair = census.fst_pair.checked_add(1)?;
            }
        }
    }
    let skipped = blank_between_true_and_false();
    if tape_order(&skipped) == [Some(true), None, Some(false)] && output(&skipped) == [true, false]
    {
        census.blank_skip = census.blank_skip.checked_add(1)?;
    }
    Some(census)
}

fn cons(head: Cell, rest: &[Cell]) -> Vec<Cell> {
    let mut out = Vec::new();
    out.push(head);
    out.extend_from_slice(rest);
    out
}

fn tail(cells: &[Cell]) -> Vec<Cell> {
    if cells.is_empty() {
        Vec::new()
    } else {
        cells[1..].to_vec()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tm_projection_census_counts() {
        assert_eq!(STATES, 8);
        assert_eq!(WORDS, (1u32 << (WORD_LEN_MAX + 1)) - 1);
        assert_eq!(PAIR_WORDS, (1u32 << (PAIR_LEN_MAX + 1)) - 1);
        assert_eq!(PAIRS, PAIR_WORDS.checked_mul(PAIR_WORDS).expect("pair count"));
        assert!(fst_machine(0, None).is_some());
        assert!(fst_machine(0, Some(false)).is_some());
        assert!(fst_machine(0, Some(true)).is_some());
        assert!(step(&initial(&[])).is_some());

        let census = tm_projection_census().expect("census arithmetic fits");
        assert_eq!(census.words, WORDS);
        assert_eq!(census.fst_all, WORDS);
        assert_eq!(census.budget_zero_none, WORDS);
        assert_eq!(census.pairs, PAIRS);
        assert_eq!(census.fst_pair, PAIRS);
        assert_eq!(census.dec_tpair, PAIRS);
        assert_eq!(census.blank_skip, BLANK_SKIP_ROWS);
        assert_eq!(census.length_seven_rows, 0);
        assert_eq!(census.component_four_rows, 0);

        let empty = initial(&[]);
        let (halted, cost) = clock(1, &empty).expect("empty word halts");
        assert_eq!(cost, 1);
        assert!(step(&halted).is_none());
        assert_eq!(output(&halted), Vec::<bool>::new());
        assert_eq!(dec(&[]), (Vec::<bool>::new(), Vec::<bool>::new()));

        let matched = [false, false];
        assert!(fst_all_holds(&matched));
        assert_eq!(dec(&matched).0, vec![false]);

        let mismatched = [true, false];
        assert!(fst_all_holds(&mismatched));
        assert_eq!(dec(&mismatched), (Vec::<bool>::new(), Vec::<bool>::new()));

        assert!(fst_pair_holds(&[true], &[false]));
        let paired = tpair(&[true, false], &[true]).expect("pair fits");
        assert_eq!(dec(&paired), (vec![true, false], vec![true]));
    }

    /// A seventh input bit and a component of length 4 are not rows.
    #[test]
    fn tm_projection_outside_rows_are_not_counted() {
        let long = vec![false; 7];
        assert_eq!(long.len(), 7);
        assert!(!word_in_census(&long));
        assert!(census_words(7).is_none());
        let words = census_words(WORD_LEN_MAX).expect("census words");
        assert_eq!(words.len() as u32, WORDS);
        assert!(words.iter().all(|word| word.len() != 7));

        let wide = vec![true; 4];
        assert_eq!(wide.len(), 4);
        assert!(!component_in_census(&wide));
        let parts = census_words(PAIR_LEN_MAX).expect("pair words");
        assert_eq!(parts.len() as u32, PAIR_WORDS);
        assert!(parts.iter().all(|word| word.len() != 4));

        let census = tm_projection_census().expect("census arithmetic fits");
        assert_eq!(census.length_seven_rows, 0);
        assert_eq!(census.component_four_rows, 0);
    }
}
