# DER-16222: Rust census of one eight-state tape projection

The Lean module `Computation.TMProjection` is unchanged. It imports `Computation.BinaryTMClock` and `Computation.PolyTimeClasses`. The machine is `fstMachine`, a program with eight states. The step is `TuringRewriting.step`. The receipt allows only `propext` and `Quot.sound`. This census does not build a second machine. The cells are bits or blank, and the step count is an integer, not a float.

The Rust census is `code/rust/math/information_theory/succession/tm_projection.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: project the first component of `dec` by one fixed machine. On every word of length 0 through 6, `clock` of budget \(3|w|+1\) from the initial configuration returns a halted configuration whose output is the first component of `dec`, and the cost is at most that budget. On each of those words, budget 0 returns nothing, because state 0 moves. On every pair of words of length 0 through 3, the same clock on `tpair` returns the first word, and `dec` of `tpair` returns that pair. One tape whose cells are some true, blank, and some false has output true then false. Comparison class: the 127 words of length 0 through 6, the 225 pairs of words of length 0 through 3, and that one tape. A word of length 7 is not a row. A component of length 4 is not a row. Cost: the number of transitions \(k\) against \(3|w|+1\). That bound is the budget of this machine on these rows. It is not a minimum over machines.

On this class the clock returns, the machine is halted, and the readout is the first component. The blank cell on the checked tape is not an output bit. The census does not list every longer word. `eraseRun`, `scanRun`, and DER-16223 stay in Lean.

The dossier is `dag/derivations/08_spine/der_16222_tm_projection.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/TMProjection.json`.

## Census

A cell is blank, false, or true. State \(q\) is in \(\{0,1,2,3,4,5,6,7\}\). The enabled transitions are

\[
\begin{align*}
0,\ \text{any} &\mapsto (1,\ \text{move right}),\\
1,\ \mathsf{some}\ b &\mapsto (\text{if }b\text{ then }3\text{ else }2,\ \text{write blank}),\\
2,\ \text{any} &\mapsto (4,\ \text{move right}),\\
3,\ \text{any} &\mapsto (5,\ \text{move right}),\\
4,\ \mathsf{some}\ \mathsf{false} &\mapsto (1,\ \text{move right}),\\
5,\ \mathsf{some}\ \mathsf{true} &\mapsto (1,\ \text{move right}),\\
4,\ \mathsf{some}\ \mathsf{true} &\mapsto (6,\ \text{write blank}),\\
5,\ \mathsf{some}\ \mathsf{false} &\mapsto (6,\ \text{write blank}),\\
6,\ \text{any} &\mapsto (7,\ \text{move right}),\\
7,\ \mathsf{some}\ \_ &\mapsto (6,\ \text{write blank}).
\end{align*}
\]

Every other pair halts. The initial configuration puts state 0 on a blank head, with the word as the right list. Moving off a list reads blank. A write replaces the head. Output reverses the left list, appends the head and the right list, and drops blanks.

\[
\mathrm{dec}([])=\mathrm{dec}([b])=([],[]),
\]

\[
\mathrm{dec}(a{::}b{::}w)=\begin{cases}(a{::}\mathrm{dec}(w)_1,\ \mathrm{dec}(w)_2)& a=b,\\ ([],\ w)& a\neq b.\end{cases}
\]

\[
\mathrm{tpair}(x,y)=\mathrm{dbl}(x)\mathbin{+\mkern-6mu+}[\mathsf{true},\mathsf{false}]\mathbin{+\mkern-6mu+}y,
\]

with \(\mathrm{dbl}([])=[]\) and \(\mathrm{dbl}(b{::}x)=[b,b]\mathbin{+\mkern-6mu+}\mathrm{dbl}(x)\).

The word class has \(1+2+4+8+16+32+64=127\) rows. The pair class has \((1+2+4+8)^2=225\) rows. Budget 0 contributes 127 rows, each returning nothing. The blank-skip tape is one row. A word of length 7 contributes no row. A component of length 4 contributes no row.
