# WD2 standalone evidence edition (archived in ANA-004-WDP)

AuthorityEffect: None. `certified_implies_authorized: false`.

This folder is the standalone WD2 package — *Finite Distinction Carriers
and History Escape* — preserved as the evidence edition that
`atlas/ANA-004-WDP/README.md`, `docs/README.md`, and
`docs/01_substantiated/README.md` have pointed at as Quadrant 3
(`03_deletion_and_archive/source_archive/wd2_standalone/`). That target
path did not exist in the tree before this move; the package itself lived
at `experiments/wd2_standalone/`.

## Move record

- Moved byte-identical (git rename, no content edits) from
  `experiments/wd2_standalone/` in Phase 1 of the ANA-004 consolidation
  commission. The source tree at the commission's pinned commit
  `7b4c95f8fff2d0a0525b587f1d5224dee40ad1fa` is blob-identical to the
  tree on `main` at the move base `dcf97bc1703a846237c51de9a7107deaf392af33`
  (11 files, verified blob by blob before the move).
- This README is the only new file; every other file here is the moved
  package, unmodified.

## Contents

- `wd2_finite_distinction_carriers.md` — the WD2 companion manuscript
  (finite-state refinement and minimal behavioral quotients).
- `wd2_claim_ledger.md` and
  `wd2_finite_distinction_carriers_and_history_escape_claim_ledger.md` —
  claim ledgers. Claim IDs `WD2-L1`, `WD2-T1`–`WD2-T6` are preserved
  unrenumbered; they are also preserved in `atlas/ANA-000-ALEPH/paper.md`
  Part X and its claim ledger (PR #1584 correspondence).
- `witnessed_reasoning_calculus.md`, `witnessed_reasoning_execution.md` —
  the witnessed reasoning companion notes.
- `FiniteDistinction.lean`, `Census.lean` — the package's Lean edition
  (Init-only, no imports beyond `FiniteDistinction` itself).
- `code/finite_distinction.py`, `code/tests/test_proved_rows.py` — the
  finite checker and its tests; `code/deposit_paths.py` is the shared
  deposit-path template utility used across atlas packages.
- `wd2_change_log.md` — the package's own change log, including its
  scope fences (for example: WD2-T2's general bound and WD2-T6 are
  non-claims of this package; the finite profiles stay in the ledger).

## Lean custody note

`FiniteDistinction.lean` here is the standalone edition, not the
canonical owner. Declaration census at the move base: all 10
declarations of this file (`related`, `related_refl`, `related_symm`,
`related_trans`, `related_mono`, `list_all_congr`, `related_stable`,
`sharpUpdate`, `sharpObserve`, `sharp_m5_bound`) occur in the canonical
owner `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` (55
declarations), and the declarations present in both files were checked
at statement level and match. (The further `Wd2.*` names the ledger
cites — for example `word_kernel_agreement`,
`stabilization_horizon_le_card_sub_b0`, `shortest_separating_word` —
live in that canonical superset; per this package's own change log they
are not Lean theorems of this standalone package.) Canonical Wd2 ownership stays with
that module and `fm/lean/Aleph/1.1.0.0.204.BehavioralQuotient.lean`;
this edition is retained as provenance and as the package's own
evidence record, per the Quadrant 3 archive role.

## Checks

- Python: `code/tests/test_proved_rows.py` against
  `code/finite_distinction.py` (run with `code/` on `PYTHONPATH`).
- Lean: `FiniteDistinction.lean` and `Census.lean` elaborate standalone
  under `leanprover/lean4:v4.35.0`; `Census.lean` prints the axiom
  footprint of the six principal results.
