# Review 03 — Glyph growth

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `03_glyph-growth` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, and the three receipts). No separate lane transcript is attached.

## Review

The prompt asks what would force one more glyph, then asks for two ledgers on the actual S(2) to S(3) separation: admitted response items, and fresh glyph types. DER-07, on the packet’s terms, is a cost-2 uniqueness result for a unary separator when the arity weight charges a unary item at least 1 and charges longer items more. It is not a glyph-type count. TFQ-0514 is the dossier that would have to connect those items to a spelling.

Fugu’s two controls match the prose fence. Fixed-length one-glyph reports of three distinguishable outcomes, starting from `{a}`, need two further types. The words `a`, `aa`, `aaa` with a length reader and a completion event use zero fresh types. The item ledger for the separated endpoints is two admissions, `newForm 1` and `newInst 0 [0]`. The glyph ledger for that same encoding is the type set `{a}`. Nemotron records the same split and leaves a positive glyph increment unproved once other encodings are allowed. Astra’s ledgers agree.

## Development

`fixed_length_glyph_floor` calls `capacity_lower_bound(3)`. Under the extra term that expression capacity equals glyph count, the returned lower bound is 3 codes, the start is 1 glyph, and the added-glyph count is their difference. The same function builds the words `a`, `aa`, `aaa` and counts fresh types by set difference from `{a}`. That is the development of the prompt’s two controls into the chain. The Lean names are `HasCapacity` and `capacity_lower_bound_of_resolves`. They bound codes, not an unrestricted glyph-type increment.

## Opposition

The inference “the item-cost minimum 2 forces at least one new glyph type” is blocked by Fugu’s second ledger: two admitted items, zero fresh types, once a completion event, a length reader, and a fixed length-to-item decoder are supplied. Without record boundaries the concatenation `aaa` makes that particular spelling ambiguous. That blocks this spelling under an unframed stream. It does not exclude every other old-alphabet encoding.

A second obstruction sits inside the chain. `quotient_blocked` shows that reflexive and symmetric sameness does not yield labels. A glyph tally that assumes a quotient of the comparison is using a transitivity term the comparison has not supplied.

Task for the matched floor: separate three demands. Comparison class: maps into `Fin(cap)` under `cap(g) = g`, starting from one glyph. Cost measure: added glyphs. The computed floor is 2. Task for the word witness: the same three reports as complete words. Comparison class: words on `{a}` with a length reader. Cost measure: fresh glyph types. The computed cost is 0. The spelling bridge between the item ledger and either cost remains unproved.

## Arbitration

- Kept, and matched: under `cap(g) = g`, three demands from one glyph require two added glyphs (`capacity_lower_bound_of_resolves`).
- Kept, as a computed witness inside that same step: `a`, `aa`, `aaa` add no fresh glyph type. This witness shows the term `cap(g) = g` is load-bearing. It is not a theorem that every encoding adds zero glyphs.
- Rejected: reading DER-07’s two items, or TFQ-0514’s cost-2 unary mark, as a proved positive glyph increment.
- Still open: the spelling map from the four-item response grammar to glyph types, including which boundary and reader operations are priced.
