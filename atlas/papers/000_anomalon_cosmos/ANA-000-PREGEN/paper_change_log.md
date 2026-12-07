# ANA-000-PREGEN Change Log

**AuthorityEffect:** None.

---

## 2026-12-07 — Initial Folder Skeleton

- Created `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/` with `lean4/`, `code/`, `code/test/`, and `docs/` placeholders.
- Added skeleton [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), and `paper_change_log.md`.
- Kept `ANA-000` scoped to Pre-Genesis; `S(n)` and `MSS-N` capacity material lives in [`../ANA-001-SN/`](../ANA-001-SN/paper.md) pending downstream split/integration review with [`../ANA-002-MSSN/`](../ANA-002-MSSN/paper.md).

## 2026-12-07 — Relocate `education/001_pregenesis/` to `ANA-000-PREGEN/education/`

- **Moved educational Pre-Genesis strand (`22` files) via `git mv`:** `education/001_pregenesis/` -> [`education/`](education/README.md).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - [`education/code/check_pre_genesis.py`](education/code/check_pre_genesis.py) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
- **Updated active navigation links:** [`../README.md`](../README.md), [`paper.md`](paper.md), and [`../../../../education/README.md`](../../../../education/README.md), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_pre_genesis.py` and `education/code/tests/` (`pytest -q`).

