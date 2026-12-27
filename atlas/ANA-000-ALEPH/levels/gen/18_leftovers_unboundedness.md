---
documentation_contract: education-documentation/v1
title: "Level 18: leftover feedback, `Reach16.unbounded`"
kind: grammar-reference
audience:
  - researchers
  - engineers
  - coding-agents
status: active
maturity: draft
claim_status: verified
authority_effect: "None"
source_pin: "dbccpage/H3V7N5QF@5d9488324ce976817987bd83a28d901371cfc073"
source_paths:
  - atlas/finite_obstruction_calculus/genesis_ongoing/paper/tenth/paper.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/paper/sixteenth/paper.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/research/sixteenth/reading_the_seed.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/lean4/Sixteenth/Reach.lean
last_verified: 2026-10-08
---

# Level 18: leftover feedback, `Reach16.unbounded`

**AuthorityEffect:** None.

**Pin:** `dbccpage/H3V7N5QF` at `5d9488324ce976817987bd83a28d901371cfc073`.

**Package:** `genesis_ongoing` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree).

![Level 18: leftover feedback, `Reach16.unbounded`](../../images/gen/genesis_ongoing_18_leftovers_unboundedness.svg)

The drawing `genesis_ongoing_18_leftovers_unboundedness.svg` is an education schematic in this documentation tree. The sentences below are taken from the pinned package.

Derivation 10 records a leftover on each change and keeps the ninth state model. Derivation 16 admits the leftover back into the state. The manuscript is `paper/sixteenth/paper.md`.

`lean4/Sixteenth/Reach.lean` (historical path, retired/not in current tree) states `Reach16.unbounded`: if `Reach16 s t n` from a well-formed state with a term, then `Reach16 s t (2 * k + n)` for every `k`. The comment says the lengths are unbounded because the feedback does not terminate.

`admit_remove_unbounded` says `ara` reaches itself in `2 * k` changes by removing and admitting, for every `k`.

## Research Working Notes (`research/`)

The working notes for the sixteenth derivation (`research/sixteenth/reading_the_seed.md`) detail the dynamical feedback transition:

- **From passive record to active carrier:** Derivation 10 treated leftovers as terminal records in a side ledger. Derivation 16 admits leftovers back into the active state, closing a feedback loop.
- **Unbounded path generation:** Because admitted leftovers can be removed and subsequently re-admitted, reachability between states is no longer uniquely length-determined; recurrent cycles emerge and paths expand indefinitely (`Reach16.unbounded`).

## Files

- `paper/tenth/paper.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `paper/sixteenth/paper.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `research/sixteenth/reading_the_seed.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `lean4/Sixteenth/Reach.lean` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
