# Review 04 — Read and update

AuthorityEffect: None.

Phases. Review, development, opposition, and arbitration below were carried out in this session on `04_read-and-update` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, and the three receipts). No separate lane transcript is attached.

## Review

Packet DER-11 says a finite history factors through its report exactly when the state is constant on report fibers, by a first-match lookup. TFQ-0519 asks whether a new language can both read the old answer and update it. The constructive test in the prompt is `r(u(x)) = x` on the old image, a new state `z` with `NON_DESCENT`, and a withdrawal that must commute.

Fugu’s conclusion is three sentences. The old answer can be read, including after stance-bit erasure. An update from the next id plus stance bits cannot: the two filing orders are a fiber collision (`stance_bits_lose_citation`). An update from the next id plus every current keep id can, when `retain_advance` supplies the transition. At `z`, the reader returns `NON_DESCENT`, and the withdrawal is underdetermined: two transitions can agree on the old image and send `z` to `z` or to `u(x)`, so the post-withdrawal answers can be `NON_DESCENT` and `true`. Astra’s hand replay is the same read with two different withdrawals. Nemotron’s breaking traces match that off-image split.

## Development

`lawful_zero_cost_reallocation` builds a section: retract after embed returns the old expression, added glyphs stay 0, and a prior separation would remain a separation. `retract_off_image` then sends an expression outside that image to `none`. Those two steps are the development of “read the old answer, and refuse a fake old value at `z`” into the chain. The Lean names are `LawfulLift.sectionLaw`, `LawfulLift.preservesPrior`, and `LawfulLift.retract_off_image_none`. They do not choose `S(z)`.

## Opposition

The inference “a retraction on the old image determines the update at `z`” is blocked by Fugu’s pair of transitions. Both satisfy `S(u(a)) = u(T(a))`. They differ at `z`: one stays at `z`, the other returns `u(x)`. The chain computes the same shape. `retract_off_image` returns the old code `0` and returns `none` for `"z"`. That `none` is the refusal to invent an old value. It is not a commuting withdrawal.

A second block is already in the static step. Equal reports with unequal needs have no decoder. Stance bits that erase the citation are that obstruction: the joint answer after Liv’s next keep depends on whether Tom’s keep still stands, and the joint “no” does not say which sheet is in hand.

## Arbitration

- Kept, and matched: old expressions round-trip through embed and retract, and an off-image expression returns none (`LawfulLift.sectionLaw`, `LawfulLift.retract_off_image_none`).
- Kept, and matched: prior separations survive the forget map (`LawfulLift.preservesPrior`).
- Rejected: `r(u(x)) = x` as a rule for the withdrawal at `z`.
- Still open: a permission-checked transition for `z` and for future target operations, and a current execution receipt for the DER-11 Rust check named by the answers.
