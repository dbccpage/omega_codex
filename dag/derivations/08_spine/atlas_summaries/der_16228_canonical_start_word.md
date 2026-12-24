# DER-16228: Rust census of the canonical start word on a finite box

The Lean module `Computation.CanonicalStartWord` is unchanged. It imports `Computation.KleeneArithmetic` and `Computation.TuringRewriting`. This census does not redo the arithmetic census, does not build a Kleene code, does not quantify over every numbering or every machine, does not simulate the interpreter, and does not decide self-halting. `start_name_computable`, `closure_under_start`, and `interpreter_bundle` stay in Lean. DER-16223 stays in Lean. The receipt allows only `propext` and `Quot.sound`. Bits, names, and bounds are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/canonical_start_word.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for \(n\) from 0 through 32, check that the bit list is empty at 0 and otherwise the least bit, odd as true, followed by the bits of \(n/2\), and that reading those bits as binary recovers \(n\). The six marks are lend tag 0, rend tag 1, state tag 2, bottom tag 3, bitZero tag 4, and bitOne tag 5, with base 8. For each such \(n\), the configuration word is lend, state, bottom, the reversed bit marks, and rend, and its name equals base times render of the three-mark head plus the rend tag. Render of 0 is the head. Render of a positive \(n\) is base times render of \(n/2\) plus the digit tag of the low bit. After \(n\) updates, the remaining component is 0 and finish equals that render. Separately, for base 2 and tags 0 and 1, all 127 words of length 0 through 6 have distinct names. Comparison class: those boxes. Cost: 259 checked rows. Two different symbols that both have tag 0 are not an injective-tag row. Base 1 is not a row. A word of length 7 is not a row. An argument above 32 is not a canonical row.

\[
\mathrm{bits}(0)=[\,],\qquad
\mathrm{bits}(n)=(n \bmod 2 \neq 0)\,{::}\,\mathrm{bits}(\lfloor n/2 \rfloor)
\ (n>0).
\]

\[
\mathrm{name}(w)=\mathrm{foldl}(\lambda v\,t.\,\mathrm{base}\cdot v+t,\,1,\,\mathrm{tags}(w)).
\]

The entry state sits on the bottom mark. The left list is empty. The right list is the bit list reversed, true as bitOne and false as bitZero. The configuration word is then lend, state, bottom, those reversed marks, and rend. The three-mark head is the fold of tags 0, 2, and 3:

\[
\mathrm{head}=8\cdot(8\cdot(8\cdot 1+0)+2)+3=531.
\]

Render is the same fold on the reversed bit digits, starting from that head. The name of the word is one more place, for the rend tag:

\[
\mathrm{render}(0)=\mathrm{head},\qquad
\mathrm{render}(n)=8\cdot\mathrm{render}(\lfloor n/2 \rfloor)+\mathrm{digit}(n \bmod 2)\ (n>0),
\]

\[
\mathrm{name}(\mathrm{word}(n))=8\cdot\mathrm{render}(n)+1.
\]

`steps` starts at the shell packing of \(n\) with the packing of column 1 and suffix 0, and applies `update` \(n\) times. Each update reads one low digit of the remaining input, multiplies the column by the base, and adds column times the digit tag into the suffix. After \(n\) updates the remaining component is 0, so finish is column times the head plus the suffix, and that value equals render. The shell is only the packing of this triple. It is not a second pairing census.

The dossier is `dag/derivations/08_spine/der_16228_canonical_start_word.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/CanonicalStartWord.json`.

## Census

The comparison class is five boxes. Four of them are the same arguments \(n\) from 0 through 32.

The bit box checks the list above and reads it least-bit first as a sum of powers of two. Recovery is that same list, not a second carrier. An argument of 33 is not a row. That is 33 rows.

The canonical box checks the word shape and the name formula on those same 33 arguments. The word and its name are one row.

The render box checks the recurrence, with \(n=0\) equal to the head. That is 33 rows.

The finish box runs \(n\) updates and checks that the remaining component is 0 and that finish equals that render. Both conjuncts are one row. That is 33 rows.

The name box uses base 2 and tags 0 and 1. The words of length 0 through 6 are

\[
\sum_{k=0}^{6} 2^{k}=127,
\]

and their names are distinct. A word of length 7 is not a row. Base 1 is not a row. Two different symbols that both have tag 0 have the same one-letter name, so they are not an injective-tag row.

The cost is the checked-row count

\[
33+33+33+33+127=259.
\]

No Kleene code is built. Every numbering and every machine stay in Lean. The interpreter is not simulated. Self-halting stays in Lean. DER-16223 stays in Lean. The receipt `CanonicalStartWord.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.
