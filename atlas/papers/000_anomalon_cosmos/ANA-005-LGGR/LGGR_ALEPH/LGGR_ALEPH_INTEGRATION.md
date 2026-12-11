# LGGR → Aleph integration (MUSE-001)

**AuthorityEffect:** None. Base commit `409c0936f06b174e10f0f8d6d0060e7fbccbe924`.

## Placement reasoning

Records live here, as an ANA-005 sidecar (`LGGR_ALEPH/`), because the
crosswalk's source side is ANA-005 and Aleph's own registers
(LEDGER.tsv, DeclarationOwners) are demonstrably stale for LGGR — writing
ownership claims into them before statement-level verification would
repeat the locally-green/globally-red failure. The Lean slice lives in
Aleph flat convention at `fm/lean/Aleph/1.2.0.0.54.LggrCore.lean`
(address verified free; 1.2.0.0.* is the existing LGGR rung bucket).
Aggregate import proposed, not applied: add
`import Aleph.«1.2.0.0.54.LggrCore»` to `fm/lean/Aleph.lean` after
review; 301 of 709 files are currently not aggregate-imported, so this
matches existing practice either way.

## What was already present (by name/listing; bodies unfetched — 429)

All 11 briefed declarations exist and are aggregate-imported, plus a
19-module LggrI block (1.1.0.0.94–112). QuotientDistance is 873 B
(`phi_eq_two` only). LEDGER.tsv still marks LGGR I–VIII PENDING.

## What this slice absorbs

The set-level + integer core: obstruction/factorization laws,
postprocessing/refinement/restriction/joint-observer behavior, defect
trichotomy with joint-rejection distinction, signed cancellation vs
mass criterion — as one Init-only module, axiom footprint ≤ [propext],
plus 40 exact Python adversarial controls and a 105-row claim crosswalk
(Vol I–V + chords claim-level; VI–VIII OPEN placeholders, not invented).

## What it does not absorb

Vol IV completion/descent, Vol V analytic layer, Vol VI–VIII entirely,
statement-level equivalence with existing Aleph owners. See obstruction
register. Strongest complete slice submitted per assignment §12 fallback,
because the 429 hard stop made full absorption unverifiable in this run.

## MUSE-002 correction (PR #1264 review)

LggrCore is **not** to be integrated as a new canonical owner: its
declarations duplicate statement-verified Aleph owners (Obstruction,
Refinement, JointReports, LggrVIII, LggrI signed-balance/zero-gate).
Joint refinement is least distinguishing (`joint_least`), not maximal.
Nonzero defect does not imply nonfactorization (singleton
counterexample). See `LGGR_RECONCILIATION_MUSE002.md`. Aggregate import
proposal withdrawn pending residue decision.
