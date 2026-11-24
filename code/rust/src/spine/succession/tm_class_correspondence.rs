//! DER-16224 (`TMCLASSCORRESPONDENCE`).
//!
//! Finite census of `lean4/Computation/TMClassCorrespondence.lean`. The Lean
//! file is unchanged. `p_iff`, `np_iff`, every language, and every program
//! stay there. This census does not close DER-16223. It does not implement
//! `left_step`, `switch`, `chain_run`, or `model_composition_cost`. It uses
//! the eight-state `fstMachine` table and `TuringRewriting.step` from
//! DER-16222, and it does not call `tfqm_genesis_tm::tm_step`. No floating
//! value is formed. Overflow is a failed check, not a wrapped success.
//!
//! `ready q w l r` is state `q`, a blank head, `l` blanks on the left, and
//! the word followed by `r` blanks on the right. `output` drops blanks, so
//! the ready configuration reads back `w`. The entry used here is state 0.
//! A second machine is not built.
//!
//! Task: check that output of ready equals the word for every word of length
//! 0 through 6 and every left and right pad from 0 through 3; run this one
//! machine from the unpadded ready configuration and from every left and
//! right pad in 0 through 2, on every word of length 0 through 4, at budget
//! `3|w|+1`; and on the 127 unpadded words of length 0 through 6 record
//! whether the output equals the one-bit list true and whether the observed
//! count is at most `3(|w|+1)`. Comparison class: those words and those pads
//! of this one machine. A word of length 7 is not a row. A pad of 4 is not a
//! row. A second machine is not a row. The 127-row table does not place a
//! language in P or NP. Cost: the transition count `k` against `3|w|+1` on
//! the runs, and against `3(|w|+1)` on the recorded table. Neither bound is
//! a minimum over machines.

/// Eight states. A ninth state is not a row. A second machine is not a row.
pub const STATES: u8 = 8;

/// Entry state of `fstMachine`. The census does not range over states.
pub const ENTRY: u8 = 0;

/// Greatest word length in the ready-output class and the finite table.
pub const WORD_LEN_MAX: usize = 6;

/// Words of length 0 through 6: `2^7 - 1`.
pub const WORDS: u32 = 127;

/// Greatest left or right pad in the ready-output class. The pads are 0 through 3.
pub const READY_PAD_MAX: usize = 3;

/// Pad amounts 0, 1, 2, and 3.
pub const READY_PAD_CHOICES: u32 = 4;

/// Ready rows: 127 words and 4 by 4 pads.
pub const READY_ROWS: u32 = 2032;

/// Greatest word length in the padded-run class. The lengths are 0 through 4.
pub const RUN_LEN_MAX: usize = 4;

/// Words of length 0 through 4: `2^5 - 1`.
pub const RUN_WORDS: u32 = 31;

/// Greatest left or right pad in the run class. The pads are 0 through 2.
pub const RUN_PAD_MAX: usize = 2;

/// Pad amounts 0, 1, and 2.
pub const RUN_PAD_CHOICES: u32 = 3;

/// Run rows: 31 words and 3 by 3 pads, including the unpadded corner.
pub const RUN_ROWS: u32 = 279;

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
    pub ready_rows: u32,
    pub ready_output: u32,
    pub run_words: u32,
    pub run_rows: u32,
    pub padded_same: u32,
    pub table_rows: u32,
    pub output_true: u32,
    pub within_loose: u32,
    pub length_seven_rows: u32,
    pub pad_four_rows: u32,
    pub second_machine_rows: u32,
}

/// `true` when the word has length 0 through 6.
pub fn word_in_census(word: &[bool]) -> bool {
    word.len() <= WORD_LEN_MAX
}

/// `true` when a ready pad is 0 through 3.
pub fn ready_pad_in_census(pad: usize) -> bool {
    pad <= READY_PAD_MAX
}

/// `true` when a run pad is 0 through 2.
pub fn run_pad_in_census(pad: usize) -> bool {
    pad <= RUN_PAD_MAX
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

/// Lean `ready`. The head is the blank before the word.
pub fn ready(q: u8, word: &[bool], left_pad: usize, right_pad: usize) -> Cfg {
    let mut right = Vec::new();
    for bit in word {
        right.push(Some(*bit));
    }
    for _ in 0..right_pad {
        right.push(None);
    }
    Cfg {
        q,
        head: None,
        left: blanks(left_pad),
        right,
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

/// Budget `3|w|+1`, or nothing if that sum does not fit in `u32`.
pub fn run_budget(len: usize) -> Option<u32> {
    u32::try_from(len).ok()?.checked_mul(3)?.checked_add(1)
}

/// Recorded bound `3(|w|+1)`, or nothing if that product does not fit in `u32`.
pub fn loose_bound(len: usize) -> Option<u32> {
    u32::try_from(len).ok()?.checked_add(1)?.checked_mul(3)
}

/// `true` when the halted word is the one-bit list true.
pub fn output_is_one_true(word: &[bool]) -> bool {
    matches!(word, [true])
}

/// Output of ready equals the word. Blanks on either side are dropped.
pub fn ready_output_holds(word: &[bool], left_pad: usize, right_pad: usize) -> bool {
    output(&ready(ENTRY, word, left_pad, right_pad)) == word
}

/// One clocked run from ready at budget `3|w|+1`. Nothing means it did not
/// halt inside the budget.
pub fn clocked_run(word: &[bool], left_pad: usize, right_pad: usize) -> Option<(Vec<bool>, u32)> {
    let budget = run_budget(word.len())?;
    let (halted, cost) = clock(budget, &ready(ENTRY, word, left_pad, right_pad))?;
    if step(&halted).is_some() || cost > budget {
        return None;
    }
    Some((output(&halted), cost))
}

/// Every word of length 0 through `max_len`, when `max_len` is at most 6.
pub fn words_through(max_len: usize) -> Option<Vec<Vec<bool>>> {
    if max_len > WORD_LEN_MAX {
        return None;
    }
    let mut words = vec![Vec::new()];
    for len in 1..=max_len {
        let bits = u32::try_from(len).ok()?;
        let patterns = 1u32.checked_shl(bits)?;
        for mask in 0..patterns {
            let mut word = Vec::with_capacity(len);
            for bit in 0..len {
                let shift = u32::try_from(bit).ok()?;
                let one = 1u32.checked_shl(shift)?;
                word.push(mask & one == one);
            }
            words.push(word);
        }
    }
    Some(words)
}

/// One pass over the comparison class. A failed row stays uncounted.
/// Length 7, pad 4, and a second machine are not visited.
pub fn tm_class_correspondence_census() -> Option<Census> {
    let words = words_through(WORD_LEN_MAX)?;
    let run_words = words_through(RUN_LEN_MAX)?;
    if u32::try_from(words.len()).ok()? != WORDS || u32::try_from(run_words.len()).ok()? != RUN_WORDS
    {
        return None;
    }
    let mut census = Census {
        words: 0,
        ready_rows: 0,
        ready_output: 0,
        run_words: 0,
        run_rows: 0,
        padded_same: 0,
        table_rows: 0,
        output_true: 0,
        within_loose: 0,
        length_seven_rows: 0,
        pad_four_rows: 0,
        second_machine_rows: 0,
    };
    for word in &words {
        if !word_in_census(word) || word.len() == 7 {
            return None;
        }
        census.words = census.words.checked_add(1)?;
        for left in 0..=READY_PAD_MAX {
            for right in 0..=READY_PAD_MAX {
                if !ready_pad_in_census(left) || !ready_pad_in_census(right) || left == 4 || right == 4
                {
                    return None;
                }
                census.ready_rows = census.ready_rows.checked_add(1)?;
                if ready_output_holds(word, left, right) {
                    census.ready_output = census.ready_output.checked_add(1)?;
                }
            }
        }
        census.table_rows = census.table_rows.checked_add(1)?;
        if let Some((y, cost)) = clocked_run(word, 0, 0) {
            if output_is_one_true(&y) {
                census.output_true = census.output_true.checked_add(1)?;
            }
            let bound = loose_bound(word.len())?;
            if cost <= bound {
                census.within_loose = census.within_loose.checked_add(1)?;
            }
        }
    }
    for word in &run_words {
        if word.len() > RUN_LEN_MAX {
            return None;
        }
        census.run_words = census.run_words.checked_add(1)?;
        let base = clocked_run(word, 0, 0);
        for left in 0..=RUN_PAD_MAX {
            for right in 0..=RUN_PAD_MAX {
                if !run_pad_in_census(left) || !run_pad_in_census(right) || left == 4 || right == 4 {
                    return None;
                }
                census.run_rows = census.run_rows.checked_add(1)?;
                let Some((base_word, base_cost)) = &base else {
                    continue;
                };
                let Some((y, cost)) = clocked_run(word, left, right) else {
                    continue;
                };
                if y == *base_word && cost == *base_cost {
                    census.padded_same = census.padded_same.checked_add(1)?;
                }
            }
        }
    }
    Some(census)
}

fn blanks(count: usize) -> Vec<Cell> {
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(None);
    }
    out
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

    /// `dec` keeps one true exactly when the word opens with two trues and
    /// the next pair is absent or unequal. This is the expected table bit,
    /// not a search over certificates.
    fn dec_first_is_one_true(word: &[bool]) -> bool {
        match word {
            [true, true] | [true, true, _] => true,
            [true, true, left, right, ..] => left != right,
            _ => false,
        }
    }

    #[test]
    fn tm_class_correspondence_census_counts() {
        assert_eq!(STATES, 8);
        assert_eq!(ENTRY, 0);
        assert_eq!(WORDS, (1u32 << (WORD_LEN_MAX as u32 + 1)) - 1);
        assert_eq!(RUN_WORDS, (1u32 << (RUN_LEN_MAX as u32 + 1)) - 1);
        let ready_square = READY_PAD_CHOICES
            .checked_mul(READY_PAD_CHOICES)
            .expect("ready pad square");
        assert_eq!(
            READY_ROWS,
            WORDS.checked_mul(ready_square).expect("ready rows")
        );
        let run_square = RUN_PAD_CHOICES
            .checked_mul(RUN_PAD_CHOICES)
            .expect("run pad square");
        assert_eq!(
            RUN_ROWS,
            RUN_WORDS.checked_mul(run_square).expect("run rows")
        );
        assert!(fst_machine(0, None).is_some());
        assert!(step(&ready(ENTRY, &[], 0, 0)).is_some());

        let empty = ready(ENTRY, &[], 3, 3);
        assert_eq!(output(&empty), Vec::<bool>::new());
        let marked = [true, false];
        assert!(ready_output_holds(&marked, 3, 2));
        assert_eq!(output(&ready(ENTRY, &marked, 1, 0)), marked);

        let (short, short_cost) = clocked_run(&[true, true], 0, 0).expect("pair halts");
        assert_eq!(short, vec![true]);
        let (padded, padded_cost) = clocked_run(&[true, true], 2, 1).expect("padded pair halts");
        assert_eq!(padded, short);
        assert_eq!(padded_cost, short_cost);
        let budget = run_budget(2).expect("budget");
        assert!(short_cost <= budget);
        assert!(short_cost <= loose_bound(2).expect("loose"));

        let census = tm_class_correspondence_census().expect("census arithmetic fits");
        assert_eq!(census.words, WORDS);
        assert_eq!(census.ready_rows, READY_ROWS);
        assert_eq!(census.ready_output, READY_ROWS);
        assert_eq!(census.run_words, RUN_WORDS);
        assert_eq!(census.run_rows, RUN_ROWS);
        assert_eq!(census.padded_same, RUN_ROWS);
        assert_eq!(census.table_rows, WORDS);
        assert_eq!(census.within_loose, WORDS);
        assert_eq!(census.length_seven_rows, 0);
        assert_eq!(census.pad_four_rows, 0);
        assert_eq!(census.second_machine_rows, 0);

        let table_words = words_through(WORD_LEN_MAX).expect("table words");
        let mut accepts = 0u32;
        for word in &table_words {
            if dec_first_is_one_true(word) {
                accepts = accepts.checked_add(1).expect("accept count");
            }
        }
        assert_eq!(census.output_true, accepts);
        assert_eq!(accepts, 17);
        assert_ne!(census.output_true, WORDS);
    }

    /// A seventh input bit, a pad of 4, and a second machine are not rows.
    #[test]
    fn tm_class_correspondence_outside_rows_are_not_counted() {
        let long = vec![false; 7];
        assert_eq!(long.len(), 7);
        assert!(!word_in_census(&long));
        assert!(words_through(7).is_none());
        let words = words_through(WORD_LEN_MAX).expect("census words");
        assert_eq!(u32::try_from(words.len()).ok(), Some(WORDS));
        assert!(words.iter().all(|word| word.len() != 7));

        let runs = words_through(RUN_LEN_MAX).expect("run words");
        assert_eq!(u32::try_from(runs.len()).ok(), Some(RUN_WORDS));
        assert!(runs.iter().all(|word| word.len() <= RUN_LEN_MAX));
        assert!(runs.iter().all(|word| word.len() != 5 && word.len() != 7));

        assert!(!ready_pad_in_census(4));
        assert!(!run_pad_in_census(4));
        assert!(ready_pad_in_census(3));
        assert!(!run_pad_in_census(3));

        let census = tm_class_correspondence_census().expect("census arithmetic fits");
        assert_eq!(census.length_seven_rows, 0);
        assert_eq!(census.pad_four_rows, 0);
        assert_eq!(census.second_machine_rows, 0);
        assert_eq!(census.table_rows, WORDS);
        assert!(census.output_true < census.table_rows);
    }
}
