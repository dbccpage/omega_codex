---
documentation_contract: education-documentation/v1
title: "Level 05: counted assertions do not decrease"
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
  - atlas/finite_obstruction_calculus/genesis_ongoing/paper/fourth/paper.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/research/fourth/reading_the_seed.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/research/fifth/reading_the_seed.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/lean4/Fourth/Contain.lean
  - atlas/finite_obstruction_calculus/genesis_ongoing/lean4/Fourth/Axioms.lean
last_verified: 2026-10-08
---

# Level 05: counted assertions do not decrease

**AuthorityEffect:** None.

**Pin:** `dbccpage/H3V7N5QF` at `5d9488324ce976817987bd83a28d901371cfc073`.

**Package:** `genesis_ongoing` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree).

![Level 05: counted assertions do not decrease](../../images/gen/genesis_ongoing_05_monotone_mass_growth.svg)

The drawing `genesis_ongoing_05_monotone_mass_growth.svg` is an education schematic in this documentation tree. The sentences below are taken from the pinned package.

Derivation 4 counts assertions. `lean4/Fourth/Contain.lean` (historical path, retired/not in current tree) states `theorem Reach4.mult_le`: along `Reach4 s t n`, `s.M p ≤ t.M p` for every pair `p`. The file header says multiplicity does not decrease.

`Reach4.arb_mult_le` is the same fact at the pair that writes `arb`. The axiom print is in `lean4/Fourth/Axioms.lean` (historical path, retired/not in current tree).

The manuscript is `paper/fourth/paper.md`.

## Research Working Notes (`research/`)

The working notes for derivations 4 and 5 examine assertion arithmetic:

- **Multiplicity representation (`research/fourth/reading_the_seed.md`):** States track non-negative integer multiplicities $M(x, y)$ for each pair. An assertion is asserted when $M(x, y) > 0$.
- **Support vs. Indicator functors:** Connects counted states to uncounted states via the *support map* (keeping pairs with positive count) and the *indicator map* (setting every asserted pair count to 1).
- **Monotone mass growth:** Under Derivation 4 (where only term and assertion additions exist), multiplicities never decrease (`Reach4.mult_le`). Derivation 5 (`research/fifth/reading_the_seed.md`) restores removals and identifications, studying total mass conservation.

## Files

- `paper/fourth/paper.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `research/fourth/reading_the_seed.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `research/fifth/reading_the_seed.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `lean4/Fourth/Contain.lean` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `lean4/Fourth/Axioms.lean` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
