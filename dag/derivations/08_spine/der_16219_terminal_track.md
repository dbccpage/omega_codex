# DER-16219: Binary output decoding on the terminal main track

- **Statement** In the projected marked track every finite representative of a terminal singleton output, including any padding and the empty binary numeral for zero, decodes to its natural value. The pinned compiler relations in the derivation transfer this representation to the terminal tape of the fixed machine M0. The Rust census checks decode of the reversed word mapped to some, followed by each padding k from 0 through 8, on none and on one positive for each of 1 through 255 (2304 rows), together with markedPrefix on those marks, the interior track some bit1 then none then some cons, decodeStack of each digits-plus-cons stack, the encodable construction on 0 through 255, and the four stacks empty, lone bit0, lone consList, and bit0 followed by consList, while leaving every natural, every padding, every track, and the machine M0 transfer in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the decoder on every source and every padding. This note records the finite census. It does not replace `decode_terminal` or `encodable`. It does not discharge the transfer sentence, and it does not define or simulate machine M0.
- **Counterexamples / Excluded Scope** countermodel: the positive for 256, built as `bit0` of the positive for 128. Its digit length is 9 and its value is 256. obstructs: reading a digit length of 9 as a census row, or reading the census as every natural. countermodel: a padding length 9. obstructs: reading every padding as a checked row. countermodel: the track `some bit1`, then `none`, then `some cons`. The marked prefix is `bit1` only. `decode` is `none`. `decodeStack` of `bit1` then `cons` is 1. obstructs: reading an interior blank as a `decode_terminal` row, or reading that track as the longer word. countermodel: the empty stack, a lone `bit0`, a lone `consList`, and `bit0` followed by `consList`. Each `decodeStack` is `none`. `cons` alone is 0, and `consList` is not that shape. obstructs: reading every stack as a natural value. countermodel: machine M0, which `TerminalTrack.lean` does not define. obstructs: reading the census as a simulation of M0, or as a discharge of the compiler transfer.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/TerminalTrack.lean) · [Rust census](../../../code/rust/math/information_theory/succession/terminal_track.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/TerminalTrack.json) · [compiler note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/TerminalTrack.lean`. The receipt allows only `propext` and `Quot.sound`. `encodable` depends on both. `digits_right`, `markedPrefix_padding`, and `decode_terminal` depend on `propext`. The census assumes the integer operations written in that file. The intended result is the finite census in the statement, not a second proof of the decoder and not a run of M0. The check is the Rust test target above. Unresolved here, and left in Lean: `decode_terminal` and `encodable` for every natural and every padding, and the pinned compiler transfer to the terminal tape of M0.

## Census

A positive is `one`, or `bit0` or `bit1` of a positive. Its value and digits are

\[
v(\mathrm{one})=1,\qquad v(\mathrm{bit0}\,p)=2v(p),\qquad v(\mathrm{bit1}\,p)=2v(p)+1,
\]

with digits least-significant first, ending at `one` written as `bit1`. The number of `none` is \(0\), and the number of `some p` is \(v(p)\). The word appends one `cons`. `markedPrefix` copies leading `some` marks and stops at the first `none`. Then

\[
\mathrm{decode}(t)=\mathrm{decodeStack}(\mathrm{reverse}(\mathrm{markedPrefix}(t))).
\]

On a stack, `cons` alone is \(0\), a leading `bit0` doubles the tail, a leading `bit1` doubles the tail and adds \(1\), and every other shape is `none`.

`decode_terminal` says the reversed word, each mark wrapped in `some`, plus any number of trailing `none`s, decodes to the number. The census checks that identity, and the matching `markedPrefix` identity, only for the 256 sources of values 0 through 255 and only for paddings \(k=0,\ldots,8\). That is \(256\cdot 9=2304\) decode rows and 2304 prefix rows. The words carry 1793 digit marks plus one `cons` each, so 2049 word marks. The nine paddings add \(0+\cdots+8=36\) blanks on each source, and \(9\cdot 2049+256\cdot 36=27657\) track cells.

The 255 positives have digit lengths 1 through 8. Length \(d\) occurs \(2^{d-1}\) times, from 1 at length 1 through 128 at length 8. `decodeStack` of digits plus `cons` equals the value on each of them: 255 stacks and 2048 marks. The `encodable` construction is `none` at 0, `one` at 1, and `bit0` or `bit1` of the source of \(n/2\) according to the parity of \(n\). Its number equals \(n\) on each source. The sum of those numbers is \(255\cdot 256/2=32640\).

The positive for 256 is `bit0` of the positive for 128. Its digit length is 9. It is not a row, and neither is padding 9. The track `some bit1`, `none`, `some cons` has prefix `bit1` only, so it is not a `decode_terminal` row. Its decode is `none`, not the value 1 of the longer stack `bit1` then `cons`. The empty stack, a lone `bit0`, a lone `consList`, and `bit0` followed by `consList` decode to `none`.

The receipt `TerminalTrack.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. Every natural, every padding, every track, and the machine M0 transfer remain outside the census.

## Atlas summary

Source: [der_16219_terminal_track.md](atlas_summaries/der_16219_terminal_track.md).

The Lean module `Computation.TerminalTrack` is unchanged. It does not define machine M0, and this census does not simulate M0. The transfer sentence stays undischarged. The receipt allows only `propext` and `Quot.sound`. Marks, values, and paddings stay integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/terminal_track.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: on `none` and on one positive for each value from 1 through 255, and for each padding `k` from 0 through 8, check `decode` of the reversed word mapped to `some`, followed by `k` `none`s, equals `some` of the number; check `markedPrefix` of those marks plus the padding equals the marks; check that `some bit1`, then `none`, then `some cons`, has prefix `bit1` only and does not decode as the longer stack `bit1` then `cons`; check `decodeStack` of digits plus `cons` equals the value; check the `encodable` construction on 0 through 255 and that its number equals `n`; check that the empty stack, a lone `bit0`, a lone `consList`, and `bit0` followed by `consList` decode to `none`. Comparison class: digit lengths 1 through 8, together with the zero source, and paddings 0 through 8. A digit length of 9 is not a row. An interior blank is not a `decode_terminal` row. Cost: 256 sources, 9 paddings, 2304 decode rows, 2304 prefix rows, 27657 track cells, 1793 digit marks, 255 digits-plus-cons stacks, 256 encodable rows, 4 rejected stacks, and 1 interior blank.

A mark is `bit0`, `bit1`, `cons`, or `consList`. A positive is `one`, or `bit0` or `bit1` of a positive. The value is \(1\) at `one`, \(2v\) at `bit0`, and \(2v+1\) at `bit1`. Digits list those bits least-significant first and end at `one` as `bit1`. The number of `none` is \(0\). The word appends `cons`. `markedPrefix` keeps leading `some` marks and stops at the first `none`. `decode` reverses that prefix and reads the stack: `cons` alone is \(0\), `bit0` doubles, `bit1` doubles and adds \(1\), and every other shape is `none`.

On this class the 2304 padded reverses decode to the source number, and each prefix equals the reversed word. The positive for 256 is `bit0` of the positive for 128. Its digit length is 9, and it is not a row. The interior track does not decode as \(1\), which is the value of the longer stack `bit1` then `cons`. The four rejected stacks stay `none`. The census does not list every natural, every padding, or every track.

The dossier is `dag/derivations/08_spine/der_16219_terminal_track.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/TerminalTrack.json`. `decode_terminal` and `encodable` for every natural and every padding stay the Lean proof. The compiler transfer to the terminal tape of M0 stays outside this census.
