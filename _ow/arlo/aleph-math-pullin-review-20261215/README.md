# Aleph/Math pull-in review + ANA-668 / ANA-666 / ANA-110 (bounded advance)

Date: 2026-12-15. AuthorityEffect: None. Placed under `_ow/arlo/` at Jeremy's
direction as a staged review package — **not** integrated into
`fm/lean/Aleph/`, and no paper/DAG status is changed by this package.

## Contents
- `PullInReview20261215.md` — review, improvements/extensions for
  `fm/lean/Aleph`, prioritized S0–S5 roadmap for pulling Lean material in
  from `fm/lean/Math`, and ANA-668-ALEPH / ANA-666-ONE / ANA-110 status.
- `DiagonalFlip.lean` — general fixed-point-free-flip diagonal migrated from
  `Math/WitnessedDifference/DiagonalFlip.lean`, with sharpness cases.
  Intended eventual home: `fm/lean/Aleph/Discovery/DiagonalFlip.lean`
  (imports assume that placement; it does not build in place here).
- `CodaPrimitiveAxiomatics.lean` — pointed-relation terminal = subsingleton
  carrier, IsApart three-field independence countermodels (ANA-110 residue).
  Intended eventual home: `fm/lean/Aleph/Discovery/CodaPrimitiveAxiomatics.lean`.
- `checks/diagonal_flip_control.py` — exact exhaustive control
  (20,294 families across five sizes (19,683 in the largest case), positive detection).
- `notes/` — slice evidence: A_inventory (Aleph/Math census, duplicate
  owners), B_lean_residue, C_coda_owners (ANA-110 owner map).

## Fences (read first)
- Review pinned main at `d97c65934daf290738ae4ddc93dacef330dae540`;
  GitHub returned HTTP 429 during that run, so the ANA-668/666/110
  manuscripts/ledgers and current-main `fm/lean/Math` contents were NOT
  fetched. Statement-level analysis is on a local 2026-12-13 aggregate,
  a subset of current main. Nothing here attributes claims to the three
  papers; ANA-668/666 are not completed and ANA-110 is not updated in
  place by this package.
- Verification: joint 14-module assembled closure of the two Lean modules
  plus transitive Aleph deps compiles under Lean v4.33.0 (pinned) and
  v4.35.0; axiom audits reconciled (DiagonalFlip 18/18, 9 axiom-free, no
  Classical.choice/sorryAx). Assembled closure, not exact current-main
  tree; full aggregate build not run.
- Local Math was Mathlib-free in the audited aggregate; current main has
  `Math/AlephMathlibBridge/` (name only, unfetched). Aleph must never
  import Mathlib directly or transitively — re-checking that classification
  is slice S0.

## Next step (S0)
Fetch current-main Math import classification + the three papers
ledger-first and sequentially; atomize ANA-668/666 open claims and
owner-diff each; update ANA-110 in place preserving provenance/credits;
recompile the staged Lean on the exact tree; then land slices per the
roadmap in `PullInReview20261215.md`.

## Review clarification
The staged files are not a Lake target here; direct Lean invocation may be possible with the exact dependency closure on `LEAN_PATH`. No exact-tree replay is asserted. The fixed-point-free endomap need not be bijective (the `Fin` example is not for c > 2). Sharpness concerns the general implication, not necessity for every particular family. The older local Math inventory is not a verified subset of main by blob identity. The revised Python controls exercise the shared diagonal function in the identity and empty cases; the historical compile claims are unchanged, and the revised script has not been replayed. No owner migration or paper status promotion follows.
