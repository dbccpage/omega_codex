# ANA-053-SYMBOLGAME Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-15` | Initialized `ANA-053-SYMBOLGAME` layout (`code/`, `code/tests/`, `docs/`, `lean/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Jeremy H. Carroll |

## 2026-12-30 — v0.1.0

- Added the executable game (§4–§9), claim rows SG-01..SG-07 and SG-T1..T12.
- Removed the statement that no mathematical claims were authored.
- Lean: proved the balance bridge and host optimality; `Graph` namespace now compiles.
- Adversarial pass, same day. Proved certificate existence (SG-06 was open) and a model
  of the five moves (SG-03, SG-08). Corrected two false statements in §3.2: the Lean
  `Gate` type does name the 13 characters, and the specifications are in `rewriting/`,
  not `lean/rewriting/`. Added the limits of T4, T5, T6, T9 and T10. The whole of
  `DiscreteCochainRetractionAndInvolutions.lean` now compiles.

## 2026-12-31 — v0.2.0

- The engine now finds certificates (§7, SG-09), recovered from `ANA-012-LGGR`.
- The Lean host model can be run and is compared with the Rust host on whole games (§9).
  New theorems: `Host.stepE_eq_step`, `Host.status_sound`, `Host.refused_move_is_inert`,
  `Host.run_append`. SG-04 is now proved for the model.
- Refuted while testing: that the recovered search is fast on small problems.
