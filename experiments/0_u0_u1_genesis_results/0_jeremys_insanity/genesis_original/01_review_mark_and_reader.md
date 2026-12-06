# Review 01 — Mark and reader

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `01_mark-and-reader` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, and the three receipts). No separate lane transcript is attached.

## Review

Packet OWE-05 at snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` recorded an open obligation on `pg_r_gap_diamond_to_root_terms`. The question is what the inscription `<>` gives a reader. Astra’s table keeps four rows distinct: the bytes `3c 3e`, a grammar-relative parse, a two-place comparison, and an occurrence. With no grammar, the parse stays open. With the S(n) ground grammar, both bytes are one opaque token. With the MSS-N starts, `raw_glyphs` accepts the sequence and `word` rejects the full input. Fugu’s audit reaches the same split and adds the oriented witness `D2 = (0,1,0,0)`: irreflexive and inhabited, and not symmetric. Nemotron’s worked case agrees that a supplied grammar can parse and that the mark does not name an act.

The positive finite comparison the answers do keep is the free orbit on `{0,1}`: verdicts `0,1,1,0` in input order `00,01,10,11`, stable under exchange and under the swap. That comparison is an extra supplied term. It is not read off the two bytes.

## Development

The chain starts at the same comparison shape the prose in `jeremys_insanity.md` lines 35–39 writes as `Sameness` and `NoSameness`. `compare_bits` computes `Z(D(x,y))` on `{0,1}` with `D = 0` exactly when the host values agree. `inequality_from_no_sameness` then applies diagonal zero at `0` and `NoSameness(0,1)` and returns the host inequality. Those two steps are the development of the mark-and-reader demand into the executable chain. They do not parse `<>`, and they do not claim an occurrence.

## Opposition

The inference from the received bytes to “I witness you, and you witness me” is blocked by a concrete pair of histories that share the report and disagree on the act.

- Live history: reciprocal performances occur and the received report is `3c 3e`.
- Replay history: the stored bytes are delivered and the received report is `3c 3e`.

A decoder of the byte report would need two answers on one report. Fugu records the same obstruction as `q(h_live) = q(h_replay)` and `A(h_live) ≠ A(h_replay)`. Astra’s one-edge failure blocks a second inference: `R(F,T)` without `R(T,F)` is a witnessed cut, and it is not an exchange. The chain’s own `diag_zero_failure` blocks a third inference inside the comparison itself: on `Unit`, `NoSameness((), ())` holds while `() = ()`, so diagonal zero is a required term before apartness yields inequality.

## Arbitration

- Kept, and matched in the chain: diagonal-zero sameness on `{0,1}` forces inequality of the apart pair (`Sameness`, `NoSameness`, `ne_of_noSameness`).
- Kept, and matched as the obstruction: without diagonal zero, no-sameness does not force inequality (`diag_zero_failure_countermodel`).
- Rejected: the two bytes, a ground parse, or an MSS-N `raw_glyphs` accept identify an actor, an occasion, or a reciprocal performance.
- Resolved on the supplied terms: a named occasion and both directed performances, in `owe05_occurrence.md`. The byte-only reading stays blocked. The free-orbit verdicts are computed and are not a reading of the mark.
