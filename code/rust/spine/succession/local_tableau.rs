//! DER-16200 (`LOCALTABLEAU`).
//!
//! Finite census of `lean4/Computation/LocalTableau.lean`.
//! The Lean file is not changed. `gate_iff`, `tableau_iff`, and
//! `polynomial_tableau_size` stay there. This census does not range
//! over every machine.
//!
//! Task: count gate clauses and read their widths.
//! Comparison class: input lists of length 0, 1, and 2, and every
//! Boolean function on those lists. Cost measure: one clause per input
//! pattern, `2^n` clauses, each of width `n + 1`. The same rows are
//! checked against the gate equation. A list longer than 2 is not a row.
//! That is 74 clauses and 148 gate assignments.
//!
//! Task: compare models of one compiled CNF with accepting branch sequences.
//! Comparison class: one machine of width 2, tap length at most 1,
//! clocks 0, 1, and 2, and every start row on those two sites.
//! Cost measure: one assignment of the formula variables per start and
//! clock, 1168 assignments, and one run per branch sequence, 28 runs.
//! The clause count is checked against `w + t*w*2^(k+1) + 1` for `k = 1`
//! on this formula only. No other machine is read.

/// Least-significant bit first, as in Lean `index`.
pub fn index(bits: &[bool]) -> usize {
    let mut acc = 0usize;
    let mut place = 1usize;
    for &bit in bits {
        if bit {
            acc += place;
        }
        place = place.saturating_mul(2);
    }
    acc
}

/// `List.getD` defaulting a missing entry to false.
pub fn lookup(table: &[bool], bits: &[bool]) -> bool {
    table.get(index(bits)).copied().unwrap_or(false)
}

/// Lean `gate`. `table[index(bits)]` is the Boolean function, defaulting to false.
pub fn gate<T: Copy>(out: T, inputs: &[T], table: &[bool]) -> Vec<Vec<(T, bool)>> {
    fn rec<T: Copy>(out: T, inputs: &[T], seen: &[bool], table: &[bool]) -> Vec<Vec<(T, bool)>> {
        if inputs.is_empty() {
            return vec![vec![(out, lookup(table, seen))]];
        }
        let x = inputs[0];
        let mut seen_false = Vec::with_capacity(seen.len() + 1);
        seen_false.extend_from_slice(seen);
        seen_false.push(false);
        let mut seen_true = Vec::with_capacity(seen.len() + 1);
        seen_true.extend_from_slice(seen);
        seen_true.push(true);
        let mut left = rec(out, &inputs[1..], &seen_false, table);
        for clause in &mut left {
            clause.insert(0, (x, true));
        }
        let mut right = rec(out, &inputs[1..], &seen_true, table);
        for clause in &mut right {
            clause.insert(0, (x, false));
        }
        left.append(&mut right);
        left
    }
    rec(out, inputs, &[], table)
}

/// A clause is met when some literal agrees with the assignment.
pub fn models<T: Copy>(assign: impl Fn(T) -> bool, cnf: &[Vec<(T, bool)>]) -> bool {
    cnf.iter()
        .all(|clause| clause.iter().any(|(var, bit)| assign(*var) == *bit))
}

/// Clocked tape. `taps[i]` are the sites read by site `i`. `table[i]` is
/// addressed by `index(branch :: tap bits)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Machine {
    pub taps: Vec<Vec<u8>>,
    pub table: Vec<Vec<bool>>,
    pub accept: u8,
}

impl Machine {
    pub fn width(&self) -> u8 {
        self.table.len() as u8
    }
}

/// Width 2. Site 0 reads itself. Site 1 reads no tape cell.
/// Site 0 returns the XOR of the branch and its tap. Site 1 copies the branch.
/// The accepted cell is site 0. Tap length is at most 1.
pub fn census_machine() -> Machine {
    Machine {
        taps: vec![vec![0], vec![]],
        table: vec![vec![false, true, true, false], vec![false, true]],
        accept: 0,
    }
}

/// Row variables and the shared branch bit, as in Lean `Var`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Var {
    Cell { time: u8, site: u8 },
    Branch { time: u8 },
}

fn step(m: &Machine, branch: bool, row: &[bool]) -> Vec<bool> {
    let mut next = Vec::with_capacity(m.table.len());
    for site in 0..m.table.len() {
        let mut bits = Vec::with_capacity(1 + m.taps.get(site).map(Vec::len).unwrap_or(0));
        bits.push(branch);
        if let Some(taps) = m.taps.get(site) {
            for &tap in taps {
                bits.push(row.get(tap as usize).copied().unwrap_or(false));
            }
        }
        let table = m.table.get(site).map(Vec::as_slice).unwrap_or(&[]);
        next.push(lookup(table, &bits));
    }
    next
}

/// Lean `run` for a finite choice list. `clock` steps are taken.
pub fn run(m: &Machine, start: &[bool], choices: &[bool], clock: u8) -> Vec<bool> {
    let mut row = start.to_vec();
    for time in 0..clock {
        let branch = choices.get(time as usize).copied().unwrap_or(false);
        row = step(m, branch, &row);
    }
    row
}

fn layer(m: &Machine, time: u8) -> Vec<Vec<(Var, bool)>> {
    let mut cnf = Vec::new();
    for site in 0..m.width() {
        let mut inputs = vec![Var::Branch { time }];
        if let Some(taps) = m.taps.get(site as usize) {
            for &tap in taps {
                inputs.push(Var::Cell { time, site: tap });
            }
        }
        let table = m.table.get(site as usize).map(Vec::as_slice).unwrap_or(&[]);
        let out = Var::Cell {
            time: time.saturating_add(1),
            site,
        };
        cnf.extend(gate(out, &inputs, table));
    }
    cnf
}

/// Lean `formula`: pinned start row, one layer per step, and the accept unit.
pub fn formula(m: &Machine, start: &[bool], clock: u8) -> Vec<Vec<(Var, bool)>> {
    let mut cnf = Vec::new();
    for site in 0..m.width() {
        let bit = start.get(site as usize).copied().unwrap_or(false);
        cnf.push(vec![(Var::Cell { time: 0, site }, bit)]);
    }
    for time in 0..clock {
        cnf.extend(layer(m, time));
    }
    cnf.push(vec![(
        Var::Cell {
            time: clock,
            site: m.accept,
        },
        true,
    )]);
    cnf
}

/// `w + t*w*2^(k+1) + 1` for the stated tap bound `k`.
pub fn clause_bound(width: u32, clock: u32, k: u32) -> u32 {
    let patterns = 1u32 << (k + 1);
    width + clock * (width * patterns) + 1
}

fn cell_count(width: u8, clock: u8) -> u32 {
    (u32::from(clock) + 1) * u32::from(width) + u32::from(clock)
}

fn bit_of(mask: u32, index: u32) -> bool {
    ((mask >> index) & 1) == 1
}

fn assign_cell(mask: u32, width: u8, time: u8, site: u8) -> bool {
    bit_of(mask, u32::from(time) * u32::from(width) + u32::from(site))
}

fn assign_branch(mask: u32, width: u8, clock: u8, time: u8) -> bool {
    bit_of(
        mask,
        (u32::from(clock) + 1) * u32::from(width) + u32::from(time),
    )
}

fn choices_of(mask: u32, clock: u8) -> Vec<bool> {
    (0..clock).map(|time| bit_of(mask, u32::from(time))).collect()
}

fn accepts(m: &Machine, row: &[bool]) -> bool {
    row.get(m.accept as usize).copied().unwrap_or(false)
}

/// On this machine and clock, a model exists exactly when some branch list accepts,
/// every accepting run's row assignment models the formula, and every model
/// agrees with the run of its own branch bits. Not a claim about every machine.
pub fn model_matches_run(m: &Machine, start: &[bool], clock: u8) -> bool {
    let cnf = formula(m, start, clock);
    let width = m.width();
    let bits = cell_count(width, clock);
    if bits >= 31 {
        return false;
    }
    let mut saw_model = false;
    for mask in 0..(1u32 << bits) {
        let assign = |var: Var| match var {
            Var::Cell { time, site } => assign_cell(mask, width, time, site),
            Var::Branch { time } => assign_branch(mask, width, clock, time),
        };
        if !models(assign, &cnf) {
            continue;
        }
        saw_model = true;
        let choices: Vec<bool> = (0..clock)
            .map(|time| assign(Var::Branch { time }))
            .collect();
        for time in 0..=clock {
            let row = run(m, start, &choices, time);
            for site in 0..width {
                if assign(Var::Cell { time, site })
                    != row.get(site as usize).copied().unwrap_or(false)
                {
                    return false;
                }
            }
        }
        if !accepts(m, &run(m, start, &choices, clock)) {
            return false;
        }
    }
    let mut saw_accept = false;
    for mask in 0..(1u32 << clock) {
        let choices = choices_of(mask, clock);
        let mut rows = Vec::with_capacity(clock as usize + 1);
        rows.push(start.to_vec());
        for time in 0..clock {
            rows.push(run(m, start, &choices, time + 1));
        }
        let taken = accepts(m, rows.last().unwrap_or(&Vec::new()));
        if taken {
            saw_accept = true;
        }
        let agrees = models(
            |var: Var| match var {
                Var::Cell { time, site } => rows
                    .get(time as usize)
                    .and_then(|row| row.get(site as usize))
                    .copied()
                    .unwrap_or(false),
                Var::Branch { time } => choices.get(time as usize).copied().unwrap_or(false),
            },
            &cnf,
        );
        if agrees != taken {
            return false;
        }
    }
    saw_model == saw_accept
}

/// Longest gate clause in the layers. The start units and the accept unit are not gates.
pub fn max_gate_width(m: &Machine, clock: u8) -> usize {
    let mut width = 0usize;
    for time in 0..clock {
        for clause in layer(m, time) {
            width = width.max(clause.len());
        }
    }
    width
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_tableau_gate_count_and_width() {
        let identity = gate(1u8, &[0u8], &[false, true]);
        assert_eq!(
            identity,
            vec![vec![(0, true), (1, false)], vec![(0, false), (1, true)]]
        );
        let mut clauses = 0usize;
        let mut assignments = 0usize;
        for n in 0u32..=2 {
            let inputs: Vec<u8> = (0..u8::try_from(n).unwrap_or(0)).collect();
            let patterns = 1usize << n;
            let functions = 1u32 << patterns;
            for mask in 0..functions {
                let table: Vec<bool> = (0..patterns)
                    .map(|i| ((mask >> i) & 1) == 1)
                    .collect();
                let cnf = gate(n as u8, &inputs, &table);
                assert_eq!(cnf.len(), patterns);
                for clause in &cnf {
                    assert_eq!(clause.len(), n as usize + 1);
                }
                clauses += cnf.len();
                let rows = 1u32 << (n + 1);
                for assign_mask in 0..rows {
                    let input_bits: Vec<bool> = (0..n)
                        .map(|i| ((assign_mask >> i) & 1) == 1)
                        .collect();
                    let expected = lookup(&table, &input_bits);
                    let output = ((assign_mask >> n) & 1) == 1;
                    let holds = models(
                        |var: u8| ((assign_mask >> var) & 1) == 1,
                        &cnf,
                    );
                    assert_eq!(holds, output == expected);
                    assignments += 1;
                }
            }
        }
        assert_eq!(clauses, 74);
        assert_eq!(assignments, 148);
    }

    #[test]
    fn local_tableau_one_machine_clock_at_most_two() {
        let machine = census_machine();
        assert_eq!(machine.width(), 2);
        assert!(machine.taps.iter().all(|taps| taps.len() <= 1));
        assert_eq!(machine.accept, 0);
        assert_eq!(
            run(&machine, &[false, false], &[true], 1),
            vec![true, true]
        );
        assert_eq!(
            run(&machine, &[true, false], &[true], 1),
            vec![false, true]
        );

        let mut accepted = 0u32;
        let mut rejected = 0u32;
        let mut assignments = 0u32;
        let mut runs = 0u32;
        for start_mask in 0..4u8 {
            let start = [
                (start_mask & 1) == 1,
                ((start_mask >> 1) & 1) == 1,
            ];
            for (step, &clock) in [0u8, 1, 2].iter().enumerate() {
                let cnf = formula(&machine, &start, clock);
                let expected = [3u32, 9, 15][step];
                let bound = [3u32, 11, 19][step];
                assert_eq!(cnf.len() as u32, expected);
                assert_eq!(clause_bound(2, u32::from(clock), 1), bound);
                assert!(expected <= bound);
                assert!(max_gate_width(&machine, clock) <= 3);
                assert!(model_matches_run(&machine, &start, clock));
                let bits = cell_count(machine.width(), clock);
                assignments += 1u32 << bits;
                runs += 1u32 << clock;
                if run(&machine, &start, &choices_of(0, clock), clock)
                    .first()
                    .copied()
                    .unwrap_or(false)
                    || (0..(1u32 << clock)).any(|mask| {
                        accepts(
                            &machine,
                            &run(&machine, &start, &choices_of(mask, clock), clock),
                        )
                    })
                {
                    accepted += 1;
                } else {
                    rejected += 1;
                }
            }
        }
        assert_eq!(assignments, 1168);
        assert_eq!(runs, 28);
        assert!(accepted > 0);
        assert!(rejected > 0);
        assert_eq!(rejected, 2);
    }
}
