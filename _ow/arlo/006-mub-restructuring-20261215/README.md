# 006_mub larger restructuring package (2026-12-15)

`AuthorityEffect: None`

This directory stages the approved execution package for reorganizing
`atlas/papers/006_quantum_mechanics_and_gravity/006_mub` without losing
provenance or credit to the men who helped Jeremy Carroll and whom he helped
with its construction. It is a staging package only: **the real tree has not
been executed or moved**, and nothing here changes `006_mub` itself.

## Status

APPROVED FOR EXECUTION in Jeremy's own checkout, following
`RUNBOOK_006_mub_restructuring.md`. Execution, branch, PR, and merge of the
restructuring itself are Jeremy's.

## Counts (pinned base)

At pinned main `bc514db1`, the inventory accounts for 1,936 files exactly
once: **1,841 pure `git mv` moves + 27 approved duplicate removals + 68
retained**. New-tree count gate: 1,936 − 27 + 2 provenance files = 1,911.

Jeremy approved the duplicate removals on 2026-12-15 and explicitly **kept**
the Cárdenes Wuttig–Tindall LICENSE duplicate
(`documentation/mub6_classification/evidence/b2312/LICENSE`, target
`classification/evidence/b2312/LICENSE`): 27 removals only, and all three
Cárdenes Wuttig–Tindall MIT copies survive. No credit, license, attribution,
citation, or notice file is among the 27 removals.

## Credit preserved

Verbatim-sourced in the plan from `attribution_and_licenses.md` and other
credit-bearing files: **Noah Erlwein**, **Mateo Cárdenes Wuttig**,
**Joseph Tindall**, **Manvir Jaswal**, **Markus Grassl**, plus OpenAI
attribution and the literature registers. The migration enforces a
seven-name credit gate (Erlwein, Carroll, Cárdenes Wuttig, Tindall, Jaswal,
Grassl, OpenAI) after execution.

## Contents

- `006_mub_larger_restructuring_plan.md` — target layout, phases, gates.
- `RUNBOOK_006_mub_restructuring.md` — copy-paste execution steps.
- `approved_duplicates.txt` — the 27 approved removals, with retained
  byte-identical partners and blob SHAs, and the recorded LICENSE keep.
- `migrate_006_mub.py` — migration script, dry-run by default; refuses
  dirty tree, wrong base, and unapproved collisions.
- `extract_provenance.py` — provenance extraction and credit-name gate.
- `PATH_MAP_proposed.tsv` — 1,936 rows + header, every file exactly once.
- `inventory.json` — recursive inventory at `bc514db1` (path/size/blob SHA).
- `STATUS_429_FENCE.md` — record of the earlier GitHub 429 hard stop and
  the bounded recommendation that preceded Jeremy's larger-restructuring
  choice; retained as provenance of this package, superseded as a plan.

## Fences

- Real tree not executed; scripts tested on synthetic miniatures only.
- **Phase 0 re-pin required before running**: main already moved
  `bc514db1` → `513f4a2b` (or later). Re-inventory, regenerate counts and
  `PATH_MAP`, and re-verify the 27 duplicate pairs and the kept LICENSE if
  `006_mub` changed between bases.
- Counts above are pinned-base counts, not current-main counts.
- Merge and execution remain Jeremy's; this package grants no authority.
