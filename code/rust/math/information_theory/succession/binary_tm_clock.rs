//! DER-16212 (`BINARYTMCLOCK`).
//!
//! Finite census of `lean4/Computation/BinaryTMClock.lean`.
//! The Lean file is not changed. `output_initial`, `step_size`, `clock_sound`,
//! and `binary_size_law` stay there. This census does not range over every
//! machine. It does not close DER-16223. No floating value is formed.
//!
//! A cell is `Option<bool>`: `None` is blank, `Some(false)` is zero, and
//! `Some(true)` is one. There is one state. A program assigns to each of
//! those three cells either halt, write zero, write true, move left, or
//! move right. The step is the `TuringRewriting.step` recurrence. The
//! existing `tfqm_genesis_tm::tm_step` does not mirror it: that step treats
//! symbol `0` as blank and starts on the first input symbol, not on a blank
//! cell placed before the word.
//!
//! `initial` puts the only state on a blank head, with the word as occupied
//! cells to the right. `output` reads the tape from far left to far right
//! and drops blanks. `clock` returns the halted configuration and the number
//! of transitions taken, or nothing when a transition is still enabled at
//! the budget.
//!
//! Task: on each row, check that the initial output equals the word, and,
//! when the clock returns a configuration and a count `k`, that `k` is at
//! most the budget, that the result has no step, and that the output length
//! is at most the input length plus `k`. Comparison class: one state; every
//! program on the three cells; input words of length `0` through `2`;
//! budgets `t` from `0` through `3`. There are `5^3 = 125` programs, `7`
//! words, and `4` budgets, so `3500` rows. Cost measure: the transition
//! count `k` on a returned row, compared with `t`, and the output length,
//! compared with the input length plus `k`. A word of length `3` or greater
//! is not a row. A budget of `4` or greater is not a row. A program that
//! writes blank is not a row. A second state is not a row. The two checks
//! do not claim every machine.

/// Cells of a census program, in slot order: blank, zero, one.
pub const CELLS: [Cell; 3] = [None, Some(false), Some(true)];

/// Actions on one cell: halt, write zero, write one, move left, move right.
pub const ACTIONS_PER_CELL: u32 = 5;

/// One state. A second state is not a row.
pub const STATE_COUNT: u32 = 1;

/// Programs on the three cells: `5^3`.
pub const PROGRAMS: u32 = 125;

/// Greatest input length in the comparison class. The lengths are `0` through `2`.
pub const WORD_LEN_MAX: usize = 2;

/// Words of length `0` through `2`: `1 + 2 + 4`.
pub const WORDS: u32 = 7;

/// Greatest budget in the comparison class. The budgets are `0` through `3`.
pub const BUDGET_MAX: u32 = 3;

/// Budgets `0` through `3`.
pub const BUDGETS: u32 = 4;

/// Rows: every census program, word, and budget.
pub const ROWS: u32 = 3500;

/// Rows on which the clock returns a configuration.
pub const HALTED_ROWS: u32 = 1058;

/// Rows on which a transition is still enabled when the budget is spent.
pub const TIMEOUT_ROWS: u32 = 2442;

/// Returned rows with `k = 0, 1, 2, 3`.
pub const K_ROWS: [u32; 4] = [700, 300, 56, 2];

/// Returned rows at budgets `0, 1, 2, 3`.
pub const HALTED_BY_BUDGET: [u32; 4] = [175, 275, 303, 305];

/// Returned rows whose output length equals the input length.
pub const GROWTH_ZERO_ROWS: u32 = 806;

/// Returned rows whose output length is the input length plus one.
pub const GROWTH_ONE_ROWS: u32 = 252;

/// Blank writes one, zero moves left, one halts. Inside the class.
pub const EXAMPLE_CODE: u32 = 17;

/// Blank writes zero, zero moves right, one halts. One of the two `k = 3` rows.
pub const LONG_CODE: u32 = 21;

/// A tape cell. Blank is `None`.
pub type Cell = Option<bool>;

/// A TM0 statement on this tape. `Write(None)` writes blank and is not a census action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    Write(Cell),
    MoveLeft,
    MoveRight,
}

/// Halt is `None`.
pub type Act = Option<Stmt>;

/// Head, cells to the left (nearest first), and cells to the right (nearest first).
/// The only state is not stored: every census transition stays there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cfg {
    pub head: Cell,
    pub left: Vec<Cell>,
    pub right: Vec<Cell>,
}

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub rows: u32,
    pub initial_holds: u32,
    pub halted: u32,
    pub timeouts: u32,
    pub law_holds: u32,
    pub k_rows: [u32; 4],
    pub halted_by_budget: [u32; 4],
    pub growth_zero: u32,
    pub growth_one: u32,
    pub other_growth: u32,
}

/// `true` when `code` is one of the `125` census programs.
pub fn program_in_census(program: &[Act; 3]) -> bool {
    program.iter().all(|act| action_in_census(*act))
}

/// `true` when the word has length `0` through `2`.
pub fn word_in_census(word: &[bool]) -> bool {
    word.len() <= WORD_LEN_MAX
}

/// `true` when the budget is `0` through `3`.
pub fn budget_in_census(budget: u32) -> bool {
    budget <= BUDGET_MAX
}

/// The census program numbered `code`, or nothing when `code` is outside `0..125`.
pub fn program_from_code(code: u32) -> Option<[Act; 3]> {
    if code >= PROGRAMS {
        return None;
    }
    let mut rest = code;
    let mut program = [None; 3];
    for slot in &mut program {
        let digit = rest % ACTIONS_PER_CELL;
        rest /= ACTIONS_PER_CELL;
        *slot = digit_action(digit);
    }
    Some(program)
}

/// Every input word of length `0` through `2`.
pub fn census_words() -> Vec<Vec<bool>> {
    let mut words = vec![Vec::new()];
    for len in 1..=WORD_LEN_MAX {
        let patterns = 1u32 << len;
        for mask in 0..patterns {
            let mut word = Vec::with_capacity(len);
            for bit in 0..len {
                word.push(((mask >> bit) & 1) == 1);
            }
            words.push(word);
        }
    }
    words
}

/// Blank head before the word. This is Lean `initial`.
pub fn initial(word: &[bool]) -> Cfg {
    Cfg {
        head: None,
        left: Vec::new(),
        right: word.iter().copied().map(Some).collect(),
    }
}

/// Occupied cells in tape order. Blanks are dropped. This is Lean `output`.
pub fn output(cfg: &Cfg) -> Vec<bool> {
    let mut cells = Vec::with_capacity(cfg.left.len().saturating_add(1).saturating_add(cfg.right.len()));
    cells.extend(cfg.left.iter().rev().copied());
    cells.push(cfg.head);
    cells.extend(cfg.right.iter().copied());
    cells.into_iter().flatten().collect()
}

/// One transition, or nothing when the scanned cell halts.
/// Moving off a list reads blank, as in `List.headD default`.
pub fn step(program: &[Act; 3], cfg: &Cfg) -> Option<Cfg> {
    let act = program[cell_slot(cfg.head)]?;
    Some(match act {
        Stmt::Write(cell) => Cfg {
            head: cell,
            left: cfg.left.clone(),
            right: cfg.right.clone(),
        },
        Stmt::MoveRight => Cfg {
            head: head_or_blank(&cfg.right),
            left: cons(cfg.head, &cfg.left),
            right: tail(&cfg.right),
        },
        Stmt::MoveLeft => Cfg {
            head: head_or_blank(&cfg.left),
            left: tail(&cfg.left),
            right: cons(cfg.head, &cfg.right),
        },
    })
}

/// Lean `clock`. `Some((z, k))` means `z` has no step and `k` transitions were taken.
/// Nothing means a transition was still enabled when the budget was spent.
pub fn clock(program: &[Act; 3], budget: u32, start: &Cfg) -> Option<(Cfg, u32)> {
    let mut cfg = start.clone();
    let mut used = 0u32;
    loop {
        match step(program, &cfg) {
            None => return Some((cfg, used)),
            Some(next) => {
                if used == budget {
                    return None;
                }
                let Some(next_used) = used.checked_add(1) else {
                    return None;
                };
                cfg = next;
                used = next_used;
            }
        }
    }
}

/// The initial-output check, and the clock bounds when a configuration is returned.
pub fn row_law(program: &[Act; 3], word: &[bool], budget: u32) -> bool {
    let start = initial(word);
    if output(&start) != word {
        return false;
    }
    let Some((halted, k)) = clock(program, budget, &start) else {
        return true;
    };
    if k > budget || step(program, &halted).is_some() {
        return false;
    }
    let Some(bound) = (word.len() as u32).checked_add(k) else {
        return false;
    };
    (output(&halted).len() as u32) <= bound
}

/// One pass over the comparison class.
pub fn binary_tm_clock_census() -> Census {
    let words = census_words();
    let mut census = Census {
        rows: 0,
        initial_holds: 0,
        halted: 0,
        timeouts: 0,
        law_holds: 0,
        k_rows: [0; 4],
        halted_by_budget: [0; 4],
        growth_zero: 0,
        growth_one: 0,
        other_growth: 0,
    };
    for code in 0..PROGRAMS {
        let Some(program) = program_from_code(code) else {
            continue;
        };
        if !program_in_census(&program) {
            continue;
        }
        for word in &words {
            if !word_in_census(word) {
                continue;
            }
            for budget in 0..BUDGETS {
                if !budget_in_census(budget) {
                    continue;
                }
                census.rows = census.rows.saturating_add(1);
                let start = initial(word);
                if output(&start) == word.as_slice() {
                    census.initial_holds = census.initial_holds.saturating_add(1);
                }
                if !row_law(&program, word, budget) {
                    continue;
                }
                census.law_holds = census.law_holds.saturating_add(1);
                let Some((halted, k)) = clock(&program, budget, &start) else {
                    census.timeouts = census.timeouts.saturating_add(1);
                    continue;
                };
                census.halted = census.halted.saturating_add(1);
                if (k as usize) < census.k_rows.len() {
                    census.k_rows[k as usize] = census.k_rows[k as usize].saturating_add(1);
                }
                if (budget as usize) < census.halted_by_budget.len() {
                    census.halted_by_budget[budget as usize] =
                        census.halted_by_budget[budget as usize].saturating_add(1);
                }
                let out_len = output(&halted).len() as u32;
                let word_len = word.len() as u32;
                if out_len == word_len {
                    census.growth_zero = census.growth_zero.saturating_add(1);
                } else if out_len == word_len.saturating_add(1) {
                    census.growth_one = census.growth_one.saturating_add(1);
                } else {
                    census.other_growth = census.other_growth.saturating_add(1);
                }
            }
        }
    }
    census
}

fn action_in_census(act: Act) -> bool {
    match act {
        None | Some(Stmt::MoveLeft) | Some(Stmt::MoveRight) => true,
        Some(Stmt::Write(Some(_))) => true,
        Some(Stmt::Write(None)) => false,
    }
}

fn digit_action(digit: u32) -> Act {
    match digit {
        0 => None,
        1 => Some(Stmt::Write(Some(false))),
        2 => Some(Stmt::Write(Some(true))),
        3 => Some(Stmt::MoveLeft),
        4 => Some(Stmt::MoveRight),
        _ => None,
    }
}

fn cell_slot(cell: Cell) -> usize {
    match cell {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

fn head_or_blank(cells: &[Cell]) -> Cell {
    cells.first().copied().unwrap_or(None)
}

fn cons(head: Cell, tail: &[Cell]) -> Vec<Cell> {
    let mut out = Vec::with_capacity(tail.len().saturating_add(1));
    out.push(head);
    out.extend_from_slice(tail);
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
    fn binary_tm_clock_census_counts() {
        assert_eq!(STATE_COUNT, 1);
        assert_eq!(CELLS.len(), 3);
        assert_eq!(ACTIONS_PER_CELL.pow(3), PROGRAMS);
        let words = census_words();
        assert_eq!(words.len() as u32, WORDS);
        assert!(words.iter().all(|word| word_in_census(word)));
        let mut blank_halt = 0u32;
        for code in 0..PROGRAMS {
            let program = program_from_code(code).expect("code in range");
            assert!(program_in_census(&program));
            if program[cell_slot(None)].is_none() {
                blank_halt += 1;
            }
        }
        assert_eq!(blank_halt, 25);
        assert!(program_from_code(PROGRAMS).is_none());

        let census = binary_tm_clock_census();
        assert_eq!(census.rows, ROWS);
        assert_eq!(census.initial_holds, ROWS);
        assert_eq!(census.law_holds, ROWS);
        assert_eq!(census.halted, HALTED_ROWS);
        assert_eq!(census.timeouts, TIMEOUT_ROWS);
        assert_eq!(census.halted + census.timeouts, ROWS);
        assert_eq!(census.k_rows, K_ROWS);
        assert_eq!(census.halted_by_budget, HALTED_BY_BUDGET);
        assert_eq!(census.growth_zero, GROWTH_ZERO_ROWS);
        assert_eq!(census.growth_one, GROWTH_ONE_ROWS);
        assert_eq!(census.other_growth, 0);
        assert_eq!(
            census.growth_zero + census.growth_one,
            census.halted
        );

        let program = program_from_code(EXAMPLE_CODE).expect("example program");
        let word = [false, true];
        let start = initial(&word);
        assert_eq!(output(&start), word);
        let (halted, k) = clock(&program, 2, &start).expect("example halts");
        assert_eq!(k, 1);
        assert!(step(&program, &halted).is_none());
        assert_eq!(output(&halted), vec![true, false, true]);
        assert!(row_law(&program, &word, 2));

        let long = program_from_code(LONG_CODE).expect("long program");
        let (halted, k) = clock(&long, 3, &start).expect("long row halts");
        assert_eq!(k, 3);
        assert_eq!(output(&halted).len(), 3);
        assert!(step(&long, &halted).is_none());
    }

    /// A third input bit, a fourth budget unit, and a blank write are not rows.
    /// The clock bounds can still hold there. They are not part of the census.
    #[test]
    fn binary_tm_clock_outside_rows_are_not_counted() {
        let halt = program_from_code(0).expect("halt program");
        let long_word = [false, true, false];
        assert_eq!(long_word.len(), 3);
        assert!(!word_in_census(&long_word));
        assert_eq!(output(&initial(&long_word)), long_word);
        assert!(row_law(&halt, &long_word, 0));

        assert!(!budget_in_census(4));
        assert!(row_law(&halt, &[], 4));

        let writes_blank = [Some(Stmt::Write(None)), None, None];
        assert!(!program_in_census(&writes_blank));
        assert!(row_law(&writes_blank, &[], 1));
        assert!(clock(&writes_blank, 1, &initial(&[])).is_none());
    }
}
