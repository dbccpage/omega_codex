---
documentation_contract: education-documentation/v1
title: "Level 12: the OEWAS gates in `ci/`"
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
  - atlas/finite_obstruction_calculus/genesis_ongoing/ci/OEWAS_GATES.md
  - atlas/finite_obstruction_calculus/genesis_ongoing/tests/test_oewas_gates.py
last_verified: 2026-10-08
---

# Level 12: the OEWAS gates in `ci/`

**AuthorityEffect:** None.

**Pin:** `dbccpage/H3V7N5QF` at `5d9488324ce976817987bd83a28d901371cfc073`.

**Package:** `genesis_ongoing` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree).

![Level 12: the OEWAS gates in `ci/`](../../images/gen/genesis_ongoing_12_meta_layer_apparatus.svg)

The drawing `genesis_ongoing_12_meta_layer_apparatus.svg` is an education schematic in this documentation tree. The sentences below are taken from the pinned package.

`ci/OEWAS_GATES.md` names four gates: vacuous self-comparison (`check_vacuous_checks.py`), definitional citation (`check_definitional_citations.py`), mutation must bite (`check_mutation_bite.py`), and cited Lean name in the derivation's own report (`check_axiom_citations.py`).

The vacuous-comparison gate flags an equality whose two operands canonicalize to the same expression. The definitional-citation gate flags a ledger row marked derived that rests on a Lean theorem that does not prove the row.

The file says each gate is shown by a bite: it fails on the defect, names it, and passes again when the defect is removed. The tests are `tests/test_oewas_gates.py`.

## Files

- `ci/OEWAS_GATES.md` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
- `tests/test_oewas_gates.py` (`../../../../atlas/papers/000_genesis/docs/refuted_and_open_register.md`, historical path, not in current tree)
