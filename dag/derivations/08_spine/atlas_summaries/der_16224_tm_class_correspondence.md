# DER-16224: Rust census of clean-output padding and one finite table

The Lean module `Computation.TMClassCorrespondence` is unchanged. It imports `Computation.TMSequencing` for the ready configuration. The receipt allows only `propext` and `Quot.sound`. This census uses the same eight-state `fstMachine` and the same `TuringRewriting.step` as DER-16222. It does not build a second machine. The cells are bits or blank, and the step count is an integer, not a float.

The Rust census is `code/rust/math/information_theory/succession/tm_class_correspondence.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: check `ready_output` on every word of length 0 through 6 and every left and right pad from 0 through 3. On every word of length 0 through 4, run `fstMachine` from the unpadded ready configuration and from every left and right pad in 0 through 2, at budget \(3|w|+1\). Each run halts, the transition count is at most that budget, and every padded run has the same output word and the same transition count as the unpadded run. On the 127 unpadded words of length 0 through 6, record whether the output equals the one-bit list true, and record that the observed count is at most \(3(|w|+1)\). Comparison class: those words and those pads of this one machine. A word of length 7 is not a row. A pad of 4 is not a row. A second machine is not a row. Cost: the transition count \(k\) against \(3|w|+1\) on the runs, and against \(3(|w|+1)\) on the recorded table. Neither bound is a minimum over machines. The table does not place a language in P or NP.

`ready q w l r` puts state \(q\) on a blank head, with \(l\) blanks nearest the head on the left and the word followed by \(r\) blanks on the right. Output reverses the left list, appends the head and the right list, and drops blanks, so the ready configuration reads back \(w\). The entry in this census is state 0. Two paddings of the same word differ only by those blanks. A finished run of this machine keeps its output word and its transition count when the blank padding changes, on the rows above. `p_iff` and `np_iff` quantify over every language. The census does not decide them. It does not search certificates. Every language, every program, and DER-16223 stay in Lean.

The dossier is `dag/derivations/08_spine/der_16224_tm_class_correspondence.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/TMClassCorrespondence.json`.

## Census

A cell is blank, false, or true. The enabled transitions are the eight-state table of DER-16222. Every other pair halts. State 0 moves right on every cell, including blank. The machine never moves left, and every write in the table is a blank.

\[
\mathrm{ready}(q,w,l,r)=\langle q,\ \mathsf{none},\ \mathsf{replicate}(l,\mathsf{none}),\ \mathsf{map}(\mathsf{some},w)\mathbin{+\mkern-6mu+}\mathsf{replicate}(r,\mathsf{none})\rangle.
\]

\[
\mathrm{output}(\mathrm{ready}(q,w,l,r))=w.
\]

The word class has \(1+2+4+8+16+32+64=127\) rows. Each ready row chooses a left pad and a right pad in \(\{0,1,2,3\}\), so there are \(4^2=16\) pads and \(127\cdot 16=2032\) ready rows. A word of length 7 contributes no row. A pad of 4 contributes no row.

The run class has \(1+2+4+8+16=31\) words. Each run row chooses a left pad and a right pad in \(\{0,1,2\}\), so there are \(3^2=9\) pads and \(31\cdot 9=279\) runs, including the unpadded corner \((0,0)\). The budget is the transition count against

\[
B(n)=3n+1.
\]

The recorded table is one row for each of the 127 unpadded words. Its bound is

\[
L(n)=3(n+1).
\]

\(B(n)\le L(n)\) holds because \(3n+1\le 3n+3\). Meeting \(L\) on these 127 rows is not membership in P. The accept bit on a row is whether the halted output equals \([\mathsf{true}]\). For this machine that bit agrees with the first component of `dec` being exactly that list: the word opens with two trues, and the next pair is absent or unequal. Those words number \(1+2+2+4+8=17\). The other 110 rows are recorded as not that list. No certificate is searched, and a second machine is not a row.
