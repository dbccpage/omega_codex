# ANA-002-MSSN Claim Ledger

- **Level ID:** `ANA-002`
- **Status:** `SKELETON / PENDING INTAKE`
- **AuthorityEffect:** None.

---

## 1. Planned Claim Bands (To Populate on Intake)

| Band ID | Concept / Source | Expected Owner (`lean4/` / `code/`) | Intake Disposition | Notes / Open Boundaries |
| --- | --- | --- | --- | --- |
| `ANA002-GRAM` | `MSS-N` grammar conformance & `MSS-2 != S(2)` | `TBD` | `PENDING` | Preserves inert-import firewall (`D = 0`) and EBNF reader classes. |
| `ANA002-HOR` | Finite-horizon tree/Moore stabilization (`Ch04_HorizonAndEndogenous.lean`) | `TBD` | `PENDING` | `SameReportTree <-> obsTrajectory` and finite lookahead limits. |
| `ANA002-ENDO` | One-copy disturbance & endogenous self-revision limits | `TBD` | `PENDING` | Separates build/calibrate upgrades from invariant bounds. |
| `ANA002-BRIDGE` | `TFQ-0514` (`Item`-cost to glyph-count spelling) & multi-stage assembly | `TBD` | `OPEN` | Tracks `ANA-001-SN` Questions 3–4 until resolved cleanly. |

