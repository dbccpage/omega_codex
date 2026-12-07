# ANA-002: MSS-N — Grammars, Horizon Stabilization, and Endogenous Limits

- **Level ID:** `ANA-002`
- **Status:** `SKELETON / PENDING INTAKE` (`lean4/`, `code/`, `code/test/`, `docs/` initialized; content migration pending)
- **Depends On:** [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md), [`ANA-001-SN`](../ANA-001-SN/paper.md)
- **Holds On (Terms):** Explicitly bounded finite horizons, grammar/reader classes, and licensed-lift restrictions
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/003_mssn/`, `346` files)*
- **AuthorityEffect:** None.

---

## 1. Core Question & Relationship to `ANA-001-SN`

[`ANA-001-SN`](../ANA-001-SN/paper.md) already houses the core `S(n)` development together with the `MSS-N` capacity and minimum-extension framework (`Framework.lean`, `TowerPolicies.lean`, and optional `PacketContracts.lean`).

`ANA-002-MSSN` is scoped for the multi-stage grammar, dynamic horizon, and endogenous revision layers that sit beyond single-step stage bounds:

1. Explicit `MSS-2 != S(2)` separation ([`education/`](education/README.md), relocated from `education/003_mssn/`) and inert-import isolation (`snImport`/`mssnImport` depth `D = 0`).
2. Dynamic horizon stabilization (`Ch04_HorizonAndEndogenous.lean`: `SameReportTree <-> obsTrajectory`), finite-depth lookahead decoder obstructions, and one-copy disturbance (`disturb_no_xor_recovery`).
3. Endogenous self-revision separating build/calibrate moves from structural obstructions surviving all legal internal moves.
4. Explicit grammar/reader policy formalizations (`sn.ebnf`, `mssn.ebnf`, competing encoder classes) closing `TFQ-0514` (`Item`-cost `(2, 1)` to glyph-count $g(m)$) and `ANA-001` Question 4 if settled cleanly.

---

## 2. Compression Intake Targets (Pending)

| Source Estate | Planned Target Path | Disposition Status |
| --- | --- | --- |
| [`ANA-003-GEN/`](../ANA-003-GEN/README.md) *(relocated from `atlas/papers/000_genesis/`)* (`Ch04_HorizonAndEndogenous.lean`, `code/grammar/check_grammars.py`) | `lean4/`, `code/`, `paper.md` | `PENDING` |
| [`dag/derivations/05_mssn_sn/`](../../../../dag/derivations/05_mssn_sn/README.md) (`TFQ-0333..0342`, `TFQ-0510..0535`) | `paper_claim_ledger.md` | `PENDING` |
| [`education/`](education/README.md) *(relocated from `education/003_mssn/`)* & [`code/rust/`](../../../../code/rust/ARCHITECTURE.md) (`licensed_lift_gate.rs`) | `code/`, `paper_claim_ledger.md` | `RELOCATED / PENDING` |
| [`ANA-001-SN`](../ANA-001-SN/paper.md) Questions 3–4 (multi-stage assembly & rival grammar/reader bounds) | `lean4/`, `paper.md` | `PENDING` |

---

## 3. Claim-Hygiene Summary

1. **What it supports:** Folder scaffold (`lean4/`, `code/`, `code/test/`, `docs/`), scoped intake targets for `ANA-002` `MSS-N`, and relocation of the educational `MSS-N` strand (`346` files) from `education/003_mssn/` into [`education/`](education/README.md).
2. **What it does not support:** Any compiled Lean theorems, closed `TFQ-0514` spelling bridge, or executed Python/Rust tests under `ANA-002-MSSN/code/` (`0` compressed core Lean/code files populated outside [`education/`](education/README.md)).
3. **Narrowest defensible claim:** Establishes the target `ANA-002-MSSN` document skeleton and houses the relocated [`education/`](education/README.md) `MSS-N` strand inside `atlas/papers/000_anomalon_cosmos/` without duplicating material already housed in [`ANA-001-SN`](../ANA-001-SN/paper.md).
4. **Next test needed:** Coordinate what moves from `000_genesis/Ch04` and `05_mssn_sn/` vs. what remains in `ANA-001-SN`, populate `lean4/` and `code/`, and verify under Lean `4.33.0` (`-DwarningAsError=true`).

