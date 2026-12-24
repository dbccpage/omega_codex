# DER-16228: A computable canonical entry word for a fixed interpreter

- **Statement** The finite positional word names are injective for injective bounded digit tags. An explicit Kleene program computes the marked bottom cell and reversed binary input at every argument. The four interpreter conditions for ordinary computable predicates follow from the remaining fixed machine simulation equality. The Rust census checks that for n from 0 through 32 the bit list is empty at 0 and otherwise the least bit, odd as true, followed by the bits of n/2, and reading those bits as binary recovers n, that the configuration word is lend, state, bottom, the reversed bit marks, and rend for the six marks with base 8 and its name equals base times render of the three-mark head plus the rend tag, that render of 0 is the head and render of a positive n is base times render of n/2 plus the digit tag of the low bit, and that after n updates the remaining component is 0 and finish equals that render, and that for base 2 and tags 0 and 1 all 127 words of length 0 through 6 have distinct names, while two different symbols that both have tag 0 are not an injective-tag row, base 1 is not a row, a word of length 7 is not a row, an argument above 32 is not a canonical row, and the census does not quantify over every numbering or every machine, does not simulate the interpreter, and does not decide self-halting.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module shows a padding-free start word and an injective positional name for injective digit tags bounded by the base. It also shows a Kleene program for that name at every argument, and the interpreter bundle once a fixed machine simulation is supplied. This note records the finite numeric census. It does not build that program. It does not quantify over every numbering or every machine. It does not simulate the interpreter. It does not decide self-halting. It does not redo the DER-16227 arithmetic census. DER-16223 stays in Lean.
- **Counterexamples / Excluded Scope** countermodel: two different symbols that both have tag 0. Their one-letter names agree. obstructs: reading `name_injective` without an injective tag. countermodel: base 1. It is not a row. obstructs: reading `name_injective` at a base below 2. countermodel: a word of length 7. It is not a row. obstructs: reading the 127 names as every finite word. countermodel: the argument 33. It is not a canonical row. obstructs: reading the bit, render, and finish checks as every natural. countermodel: every numbering, and every machine. They stay in Lean. obstructs: reading `start_name_computable`, `closure_under_start`, or `interpreter_bundle` as discharged by this census. countermodel: an interpreter run, and self-halting. Neither is decided here. obstructs: reading the finish rows as a machine simulation or as a decision of self-halting. countermodel: DER-16223. It stays in Lean. obstructs: reading this census as clean-tape sequencing.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/CanonicalStartWord.lean) · [Rust census](../../../code/rust/math/information_theory/succession/canonical_start_word.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/CanonicalStartWord.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/CanonicalStartWord.lean`. The module imports `Computation.KleeneArithmetic` and `Computation.TuringRewriting`. This census does not redo either import. The receipt allows only `propext` and `Quot.sound`. The census assumes exact integer arithmetic and the square-shell packing of the update triple. The intended result is the finite census in the statement, not a code for every input and not a run of a machine. The check is the Rust test target above. Unresolved here, and left in Lean: every numbering, every machine, the Kleene code named by `start_name_computable`, the interpreter bundle, self-halting, and DER-16223. The checked-row count is the cost on this comparison class. It is not a minimum over a larger class.

## Census

`bits(0)` is empty. For a positive `n` the list is the least bit, with odd read as true, followed by the bits of `n/2`. Reading the list least-bit first recovers `n`. That reading is the same bit row. The six marks are lend tag 0, rend tag 1, state tag 2, bottom tag 3, bitZero tag 4, and bitOne tag 5, with base 8. The configuration word is lend, state, bottom, the reversed bit marks, and rend, because the left list is empty. Its name folds `base*v+tag` from the accumulator 1, which equals base times the render of the three-mark head plus the rend tag.

`render` of 0 is that head. For a positive `n`, `render(n)` is base times `render(n/2)` plus the digit tag of the low bit. `steps` starts at `pair(n, pair(1, 0))` and applies `update` `n` times. `update` consumes one low digit. After those updates the remaining component is 0 and `finish` equals that render. The shell packing is the unique inverse of `pair` on the triples this loop builds. It is not a second pairing census.

Separately, base 2 and tags 0 and 1 give 127 words of length 0 through 6, and those names are distinct. Two different symbols that both have tag 0 are not an injective-tag row: their one-letter names agree. Base 1 is not a row. A word of length 7 is not a row. An argument above 32 is not a canonical row.

The comparison class is the 33 arguments from 0 through 32, four checks each, and the 127 short words. The cost is 259 checked rows.

\[
\mathrm{bits}(0)=[\,],\qquad
\mathrm{bits}(n)=(n \bmod 2 \neq 0)\,{::}\,\mathrm{bits}(\lfloor n/2 \rfloor)
\ (n>0).
\]

\[
\mathrm{head}=\mathrm{write}(8,1,[0,2,3])=531.
\qquad
\mathrm{render}(0)=\mathrm{head}.
\qquad
\mathrm{render}(n)=8\cdot\mathrm{render}(\lfloor n/2 \rfloor)+\mathrm{digit}(n \bmod 2)
\ (n>0).
\]

\[
\sum_{k=0}^{6} 2^{k}=127.
\qquad
33+33+33+33+127=259.
\]

The receipt `CanonicalStartWord.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16228_canonical_start_word.md](atlas_summaries/der_16228_canonical_start_word.md).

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

### Census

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
