# ANA-002-MSSN Change Log

**AuthorityEffect:** None.

---

## 2026-12-11 — Aleph ownership

- `D = 0` stays. `MSS-2` stays distinct from `S(2)`.
- The three-edge cycle theorems are the Aleph obstruction named here. `SameReportTree`, `MSS-8`, and `MSS-18` stay unported.
- A passing grammar parse is not a decoder.



## 2026-12-07 — Initial Folder Skeleton

- Created `atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/` with `lean4/`, `code/`, `code/test/`, and `docs/` placeholders.
- Added skeleton [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), and `paper_change_log.md`.
- Documented boundary relative to [`../ANA-001-SN/`](../ANA-001-SN/paper.md), which currently carries the packaged `Framework.lean`, `TowerPolicies.lean`, and optional `PacketContracts.lean` modules.

## 2026-12-07 — Relocate `education/003_mssn/` to `ANA-002-MSSN/education/`

- **Moved educational `MSS-N` strand (`346` files) via `git mv`:** `education/003_mssn/` -> [`education/`](education/README.md).
- **Updated depth-sensitive Python repo-root lookup and links after moving from depth 2 to depth 5:**
  - [`education/code/check_mssn.py`](education/code/check_mssn.py) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
  - [`education/code/README.md`](education/code/README.md) — updated cross-reference to `../../../ANA-001-SN/education/code/README.md` and CLI examples to `atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/code/...`.
- **Updated active navigation links:** [`../README.md`](../README.md), [`paper.md`](paper.md), and [`../../../../education/README.md`](../../../../education/README.md), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_mssn.py` and `education/code/tests/` (`pytest -q`).

