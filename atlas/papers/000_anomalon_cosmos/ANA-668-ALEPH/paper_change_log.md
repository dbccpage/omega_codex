# ANA-668-ALEPH Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-668-ALEPH` layout (`code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |
| `2026-12-13` | Moved the on-disk contents of `_ow/aleph` into `docs/`. Began `paper.md` at `v0.0.0.2` from a source reading of `fm/lean/Aleph` at `42607a7a8c6c53acd568642aa23d3c509e53c6df`: address tree, filename census, and twelve claims (`ALEPH-C01`–`ALEPH-C12`). No `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.3` at parent `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. Regenerated the address tree and `aleph_dag.json`. Stated the definitional, propositional, and separating descent relations. Added `ALEPH-C13`. Did not run `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.4`. Moved the two named statements into `TransformationDescent` and `CyclePeriod` and deleted `DescentRelation.lean`. Corrected the `Factors` boundary, the `Stable` conjunction, the census against the parent node list, and the family pass. Item 14.3 stays incomplete. The DAG content gate exits 1 while Mathlib and unresolved imports remain. Did not run `lake build`. | Jeremy H. Carroll / Grok |
| `2026-12-14` | `v0.0.0.5`. `factors_empty_report_empty_demand` is the case where a total decoder exists. The separation is `fiberConstant_not_factors_empty_demand`. `adequate_iff_quotient` stays an endomorphism of `Image p`. The FiberWidth boundary is unchanged. | Jeremy H. Carroll / Grok |

