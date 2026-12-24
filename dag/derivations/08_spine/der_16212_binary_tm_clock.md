# DER-16212: Clocked finite-state TM0 on binary input and output

- **Statement** A successful evaluation on the blank/zero/one tape returns a halted configuration within budget, and the binary readout length grows by at most the actual transition count. The separate composition result is DER-16223. The Rust census, on one state, checks every program on the three cells none, some false, and some true, each cell either halting or writing false or writing true or moving left or right (125 programs), on each input word of length 0 through 2 (7 words) and each budget t from 0 through 3 (3500 rows): the initial output equals the word, and on each of the 1058 rows where the clock returns a configuration and a count k, k is at most t, that configuration has no step, and the output length is at most the input length plus k, while 2442 rows time out; that census does not claim every machine and does not close DER-16223.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-54 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `output_initial`, `count_cons`, `output_length`, `step_size`, `clock_sound`, or `binary_size_law`. It does not claim every machine. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a second state. obstructs: reading the census as every machine. countermodel: a word of length 3. obstructs: reading every input length as a row. countermodel: a budget of 4. obstructs: reading every budget as a row. countermodel: a program that writes blank. obstructs: reading every statement on a cell as a row. countermodel: the sequencing composition DER-16223. obstructs: reading the census as that composition.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/BinaryTMClock.lean) · [step](../../../fm/lean/Math/Computation/TuringRewriting.lean) · [Rust census](../../../code/rust/math/information_theory/succession/binary_tm_clock.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/BinaryTMClock.json)

## Census

There is one state. A cell is blank, zero, or one, written \(\mathrm{none}\), \(\mathrm{some}\,\bot\), and \(\mathrm{some}\,\top\). A census program assigns one action to each cell: halt, write \(\bot\), write \(\top\), move left, or move right. The programs are

\[
5^{3}=125.
\]

An input word is a list of bits. The words of length \(n\le 2\) are

\[
\sum_{n=0}^{2} 2^{n}=1+2+4=7.
\]

The budgets are \(t\in\{0,1,2,3\}\). The rows are

\[
125\cdot 7\cdot 4=3500.
\]

`initial` puts the only state on a blank head, with the left list empty and the word stored as occupied cells to the right, nearest bit first. `output` reverses the left list, appends the head and the right list, and drops blanks. On every row that readout equals the word. A move off the end of a list reads blank. A census write replaces the head by an occupied cell. Halt is the absence of a statement.

`clock` at budget \(0\) returns the configuration and count \(0\) when no step is enabled, and returns nothing when a step is enabled. At budget \(t+1\) it does the same when no step is enabled; otherwise it takes that step and adds one to the count returned by the remaining budget. Nothing is returned when the recursive call returns nothing.

The clock returns a configuration on \(1058\) rows and times out on \(2442\). Among the returned rows the counts are

\[
k=0,1,2,3 \quad\text{on}\quad 700,300,56,2
\]

rows. By budget, the returned rows are \(175\), \(275\), \(303\), and \(305\). The \(175\) rows at budget \(0\) are the \(25\) programs that halt on blank, once for each of the \(7\) words. Those programs return \(k=0\) at every budget, which is the \(700\) rows with that count.

On a returned row the output length equals the input length on \(806\) rows and is one more on \(252\) rows. No returned row in this class shrinks or grows by more than one: a census write does not replace an occupied head by blank, and a move keeps the occupied cells. The checked bound is still the Lean inequality

\[
|\mathrm{output}(z)|\le |w|+k,
\]

together with \(k\le t\) and no step from \(z\). The class bound of one extra cell is not that theorem.

One program inside the class: blank writes \(\top\), zero moves left, and one halts. Its code is \(2+3\cdot 5=17\). On the word \(\bot,\top\), with budget \(2\), the clock returns \(k=1\) and the output \(\top,\bot,\top\), of length \(3\le 2+1\). The two rows with \(k=3\) are budget \(3\) on \(\bot,\top\) for blank writes \(\bot\), zero moves right, and one halts, and on \(\top,\bot\) for blank writes \(\top\), zero halts, and one moves right.

A word of length \(3\) still meets `output_initial` for the program that halts on every cell, and is not a row. A budget of \(4\) is not a row. A program that writes blank is not a row. A second state is not a row. No row runs the sequencing composition DER-16223.

The receipt `BinaryTMClock.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim on every machine, and the composition, remains the Lean proof.

## Atlas summary

Source: [der_16212_binary_tm_clock.md](atlas_summaries/der_16212_binary_tm_clock.md).

The Lean module `Computation.BinaryTMClock` is unchanged. A cell is blank, zero, or one. There is one state. `initial` places that state on a blank head with the input word as occupied cells to the right. `output` drops blanks. `clock` returns a halted configuration and the number of transitions taken, or nothing when a transition is still enabled at the budget. `clock_sound` says that count is at most the budget, the result has no step, and the output length is at most the input length plus the count. `binary_size_law` is that bound on the initial word. The receipt allows only `propext` and `Quot.sound`. The separate composition result stays DER-16223. This census does not close it and does not claim every machine.

The Rust census is `code/rust/math/information_theory/succession/binary_tm_clock.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Cells are `Option<bool>`. Counts and budgets stay integers. No floating value is formed. The step is the `TuringRewriting.step` recurrence. The older symbol-`0` step is a different tape and a different start cell, so it is not reused.

- Task: check the initial readout and the clock bounds. Comparison class: one state; every program on the three cells none, some false, and some true, each cell either halting or writing false or writing true or moving left or right. That is \(5^{3}=125\) programs. Input words have length \(0\) through \(2\), so \(1+2+4=7\) words. Budgets run from \(0\) through \(3\). The class has \(125\cdot 7\cdot 4=3500\) rows. Cost: on a row that returns a configuration and a count \(k\), compare \(k\) with the budget and compare the output length with the input length plus \(k\). A word of length \(3\) is not a row. A budget of \(4\) is not a row. A program that writes blank is not a row. A second state is not a row.

On this class the initial output equals the word on every row. The clock returns a configuration on \(1058\) rows and times out on \(2442\). The returned counts are \(k=0,1,2,3\) on \(700\), \(300\), \(56\), and \(2\) rows. The output length stays the input length on \(806\) returned rows and grows by one on the other \(252\). One program inside the class, not a census of every machine: blank writes one, zero moves left, and one halts. On the word zero, one, with budget \(2\), the clock returns \(k=1\) and the output one, zero, one.

The dossier is `dag/derivations/08_spine/der_16212_binary_tm_clock.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/BinaryTMClock.json`. The claim for every machine, and the composition DER-16223, stays the Lean proof.
