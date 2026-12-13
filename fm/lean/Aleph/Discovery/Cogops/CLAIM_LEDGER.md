# Claim ledger — how to read it

`CLAIM_LEDGER.tsv` (144 rows) accounts for every entry in
`ANA-006-COGOPS/` at base `cf80c893`: 50 numbered dirs, 8 unnumbered
dirs, 9 top-level files (67 distinct sources). Columns: id, source
path, inventory depth, claim, class, **proposed Aleph relationship**,
**verification status** (separate field — an exact-looking
relationship stays unverified until checked), evidence class,
owner-or-residue, notes/fences.

## Inventory depth (per row, honest)

- `full` (52 rows): principal text fetched and read statement-level
  (010, 050, 060, 070, 100, 110, top-level docs; 248 via local
  size-matched copy, fenced in-row).
- `partial` (45 rows): full text fetched, inventoried via abstract +
  theorem/claim statements + ledgers + headings (020, 030, 040,
  080, 090).
- `README-summary` (26 rows): 221–246 claims as summarized in the
  COGOPS README (fetched full); bodies unfetched (429). Values are
  supplied-via-index, never recomputed.
- `index-only` (12), `listing-only` (4), `name-only` (5): 120–220,
  247, unnumbered dirs. No claim reconstructed from a title.

Subdirectories inside 010–110 (code/lean/receipts/sources) were
listing-only throughout; manuscript Lean/Python estates were not
rerun in piece 1.

## Counts

By proposed relationship: discovery-local 38, unverified-lead 48,
joins-owner 15, owned-duplicate 12, index-only 8,
not-ported-institutional 8, not-ported-analytic-term 6,
not-ported-empirical 4, extends-owner 4, refuted-framing 1.

By verification status: supplied-manuscript 95, supplied-via-index
41, unchecked-unfetched 6, recomputed-piece1 1,
kernel-checked-piece1 1. Checking arithmetic around a supplied
value was not treated as recomputing it.

## Cross-cutting findings

1. **One theorem, many owners.** Decoder-exists ⟺ demand constant on
   report fibres appears in 010 Thm 2, 020, 030 Prop. 2, 040
   BELL-05, 050 §2, 070 ACT-03, 080 Claim B, 090 §16.3, 100 §1,
   243 — and is already owned in Aleph (`Obstruction` realized-fibre
   iff, `QuotientDescent`, finite variants). All such rows are
   `owned-duplicate`; placement picks the Aleph owner and crosswalks.
2. **Evidence-tag collision:** A0–A5 means different things in 090
   vs 100/110; ledger namespaces by paper in-row.
3. **Stale internal paths:** manuscript cross-links use pre-archive
   numbering; reliable only as paper numbers (dir = (paper+1)×10
   for papers 000–014).
4. **Direction discipline:** `joint_least` is least *distinguishing*
   (coarsest adequate), not least cost; future equivalence is the
   *greatest* stable relation; obstruction ⇒ ¬Factors is one
   direction (naive converse false, empty answer type).
5. One `refuted-framing` row (080 candidate 11 image-level transport)
   is recorded so it is not ported later by accident.
