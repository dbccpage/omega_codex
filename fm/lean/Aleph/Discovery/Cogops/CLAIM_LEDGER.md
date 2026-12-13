# Claim ledger — how to read it (pieces 1–2)

`CLAIM_LEDGER.tsv` (146 rows) accounts for every entry in
`ANA-006-COGOPS/` at base `cf80c893`: 50 numbered dirs, 8 unnumbered
dirs, 9 top-level files (67 sources), plus 2 built-slice rows
(COG-145 priced refinement, COG-146 operational classification).
Columns: id, source path, inventory depth, claim, class,
**proposed Aleph relationship**, **verification status** (separate
field), evidence class, owner-or-residue, notes/fences.

## Inventory depth (per row, honest)

- `full` (46 rows): 010, 050, 060, 070, 100, 110, top-level docs
  (piece 1).
- `partial` (45 rows): 020, 030, 040, 080, 090 principal texts
  (piece 1).
- `full (paper+ledger fetched piece2)` (26 rows): 221–246.
- `partial (principal text fetched piece2)` (20 rows): 120–150,
  160–220, 247, unnumbered — principal text fetched, subdirs /
  sources / receipts unfetched; 160/180/247 single-file depth.
- 248 rows: manuscript fetched via GitHub piece 2, blob
  `d46a210e605e1e8624573a7164555e3840cc614e` (local copy hashes to
  it); `finite_witness.py` blob `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`.
- 1 listing-only row remains (`verify_papers_009_010.py`).

Fetch-repair was serialized and throttled (listing, then claim
ledger + principal paper per dir, ~4 s spacing); no 429 occurred.
Corrections vs piece-1 headline rows are marked `CORRECTION:` in
notes (225 direction n−M, 160/180 fetched-object identity, 097/099);
other upgrades add exact values/scope without contradicting piece 1.
Superseded headline text is not retained verbatim — correction
notes state what changed.

## Counts (piece 2)

By relationship: discovery-local 51, joins-owner 24,
owned-duplicate 19, index-only 13, not-ported-institutional 12,
extends-owner 11, not-ported-analytic-term 7, unverified-lead 4,
not-ported-empirical 4, refuted-framing 1. (Piece 1:
unverified-lead 48, discovery-local 38, joins-owner 15,
owned-duplicate 12.)

By verification: supplied-manuscript 140, kernel-checked /
recomputed rows 5 (COG-039, 132, 133, 145, 146),
unchecked-unfetched 1. `supplied-via-index` 41 → 0. Checking
arithmetic around a supplied value was not treated as recomputing
it; manuscript estates were not rerun.

## Cross-cutting findings

1. **One theorem, many owners.** Decoder-exists ⟺ demand constant
   on report fibres (010/020/030/040/050/070/080/090/100/243/126)
   is owned in Aleph; rows are owned-duplicate / joins-owner.
2. **Least distinguishing ≠ cheapest** (piece 2, kernel-checked
   counterexample + monotone-price bridge): price is a Term with a
   cost functional and comparison class, never read off separation
   order. 225's price is n−M (M exempt), direction checked.
3. **Adequacy ≠ transition ≠ retention ≠ price ≠ admission**
   (review remediation): dichotomy is disjunctive adequacy;
   operational classification, retention, pricing, and admission
   are separate layers with separate owners/Terms.
4. **G4 is not unowned**: `AuthIncompleteness`,
   `CriterionRetention`, `ContactHandoff`, `LocalContactWarrant`,
   `ReciprocalHandoff` fetched statement-level; COGOPS priced
   comparisons are extensions to diff against them.
5. Evidence-tag collisions (090 vs 100/110 A0–A5), stale internal
   paths, and the 080 refuted-framing row carry over from piece 1.
