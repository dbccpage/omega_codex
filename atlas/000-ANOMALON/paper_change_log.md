# Anomalon change log

**AuthorityEffect:** None.

## 1.0 (2026-12-30)

**Moved.** `experiments/.0_project_anomalon_codename_woland` became
`atlas/000-ANOMALON` with `git mv`. The old folder is gone.

**Deleted.** `aleph_slow_walk/` (44 files), on request. It held a review driver,
its prompt and tests, `inventory.csv`, and copies of Aleph modules.
`AnomalonHypothesis.lean` and `AnomalonTrees.lean` had identical copies in
`foundations/to_review/`. Everything remains in Git history before this change.
The test of `build_aleph_tree.py` no longer loads the deleted `review.py`.

**Added.** [paper.md](paper.md), [paper_claim_ledger.md](paper_claim_ledger.md)
with 110 claims, and this log. Claim numbers up to ANM-048 are kept from v000.

**Folders.** Added `code/`, `code/tests/`, `docs/` and `lean4/`, each with a
short README. No Lean file has moved into `lean4/` yet.

**Path repairs.** `check_phase2.py` reads pinned sources at their old paths in
history. Two tests and `atlas/llms.txt` point at the new folder. Census pins and
receipts that record old paths are left as written.

**Checked on this move (Lean 4.35.0).**

| Check | Result |
|---|---|
| `lake build` in `anomalon_v000/lean` and its axiom audit | Pass |
| `AnomalonTransfer`, `AnomalonHypothesis`, `AnomalonTrees` | Pass |
| `check_phase2.py`, `check_coverage.sh` | Pass |
| 18 files importing Mathlib, against Mathlib v4.35.0 | All fail |
| `OnlineMemory.lean` | Fails |

**Not done.** No Lean source was repaired. No DAG node, status or atlas
documentation file was changed. Links from claims to DAG nodes were matched by
reading statements. The essays and merged dumps were not audited. The draft
note cites `SeparatorBoundary.lean`, which is not in the repository.
