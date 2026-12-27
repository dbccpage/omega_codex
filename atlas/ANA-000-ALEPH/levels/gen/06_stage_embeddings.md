---
documentation_contract: education-documentation/v1
title: "Level 06: `Step2.toStep3`"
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
  - atlas/finite_obstruction_calculus/genesis_ongoing/paper/second/paper.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/paper/third/paper.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/research/second/reading_the_seed.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/research/third/reading_the_seed.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/lean4/Third/Step.lean
  - atlas/finite_obstruction_calculus/genesis_ongoing/meta/review/derivation_review.md
last_verified: 2026-10-08
---

# Level 06: `Step2.toStep3`

**AuthorityEffect:** None.

**Pin:** `dbccpage/H3V7N5QF` at `5d9488324ce976817987bd83a28d901371cfc073`.

**Package:** `genesis_ongoing` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree).

![Level 06: `Step2.toStep3`](../../images/gen/genesis_ongoing_06_stage_embeddings.svg)

The drawing `genesis_ongoing_06_stage_embeddings.svg` is an education schematic in this documentation tree. The sentences below are taken from the pinned package.

Derivation 2 keeps three kinds of change. Derivation 3 keeps two. `lean4/Third/Step.lean` (historical path, retired/not in current tree) states `theorem Step2.toStep3`: a `Step2` between states is a `Step3`. `Step2.toStep` sends that step on into a `Step` of the base.

The review row for the third derivation calls `Step2.toStep3` an exact size increase on the checked finite sequences, and it says the map is a restriction.

The manuscripts are `paper/second/paper.md` and `paper/third/paper.md`.

## Research Working Notes (`research/`)

The working notes trace the progression through the contraction family:

- **Carrying map (`research/second/reading_the_seed.md`):** Under Derivation 2, removal is eliminated. Along any sequence of changes, composite identifications and additions define a term map $q$ preserving all assertions: $q(x) r q(y)$ holds whenever $xry$ held.
- **Poset containment (`research/third/reading_the_seed.md`):** Derivation 3 strikes identification, specializing $q$ to the identity map. The starting state is strictly contained in the ending state. Reachability becomes an antisymmetric partial order without cycles, and each change increases total size by exactly one.

## Files

- `paper/second/paper.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `paper/third/paper.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `research/second/reading_the_seed.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `research/third/reading_the_seed.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `lean4/Third/Step.lean` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `meta/review/derivation_review.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
