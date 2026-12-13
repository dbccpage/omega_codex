# Discovery/Cogops — piece 1

Piece-by-piece expansion of `fm/lean/Aleph/Discovery/` from
`atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/`, staged entirely
under `Discovery/Cogops/` (sibling expansions own the Discovery root
and `Discovery/Pfp/`). Additive only; manuscripts untouched.
**AuthorityEffect: None.** Review/merge stay Jeremy's.

Base: `main` = `cf80c893245e0de65906f4d519d406d766444569`
(re-verified at start; Discovery had exactly its 3 files).
Correction to the commissioning note: the COGOPS listing at this base
has **58 directories (50 numbered 010–248 + 8 unnumbered) + 9 top-level
files**, not 56 dirs — 247/248 are newer than the note.

## What piece 1 delivers

- `CLAIM_LEDGER.tsv` — 144 claim rows covering all 58 dirs + 9 top
  files. Proposed Aleph relationship and verification status are
  separate columns. `CLAIM_LEDGER.md` explains depth/evidence labels
  and gives counts.
- `OWNER_RECOVERY.md` — statement-level canonical owners recovered
  before building (blob-SHA-matched to main). Headline: the
  two-reports obstruction core is **already owned**
  (`Aleph.Obstruction.O/Factors`, `Aleph.Refinement.Joint/joint_least`,
  post-processing impossibility), so it was not rebuilt.
- `RefineOrCreate.lean` — the uncovered foundational residue:
  manuscript 248's "exactly two moves, no third" as an exhaustive
  dichotomy (same carrier and carrier-change forms), forced-move
  price corollaries, constructions, degenerate boundaries, and the
  248/241 parity witness. 19 theorems + 5 definitions, Init-only,
  no Mathlib, no `sorry`/`admit`. Restates owner shapes instead of
  importing them so it checks standalone — a fence, not a new owner
  (promotion replaces restatements with imports; see placement map).
- `controls_refine_or_create.py` — exact Python controls, classified
  by evidence class: 5,794 finite-exhaustive + 9 witness + 3 sanity
  = 5,806 checks, all passing. Exact int/Fraction only.
- `PLACEMENT_MAP.md` — per-stratum placement (joins owner / extends /
  Discovery-local pending review / not ported + reason) and the
  ordered queue for pieces 2..N.
- `VERIFICATION.md` — receipt: what ran, versions, what did not run,
  what is owed.

## How to verify

```sh
lean --version   # Lean 4.35.0 (toolchain used here; label retained)
lean RefineOrCreate.lean        # exit 0; #print axioms audit at file end
python3 controls_refine_or_create.py   # Python 3.12.3; ALL CHECKS PASSED
```

Expected axioms audit: 16 declarations depend on no axioms;
3 (`separation_at_pair_not_adequate`, `postprocess_cannot_resolve`,
`witness_postprocess_fails`) depend on `propext` only. No
`Classical.choice` (decidability is priced as an explicit
`DecidableEq` hypothesis where the disjunction needs it).

## Fences (read before citing)

- **GitHub 429 throttling** cut inventory: dirs 010–110 + top-level
  docs inventoried at statement level (full/partial); 120–247 and the
  8 unnumbered dirs are index/README-summary/listing/name-level only,
  each row fenced in the ledger. No unfetched body was reconstructed
  from its title. Manuscript 248 was read from a local copy whose
  byte sizes (8,669 B + 2,385 B) match the main listing exactly; its
  body was not fetched via GitHub in this piece.
- Every manuscript number not recomputed here is labelled supplied.
  Only the 248 witness arithmetic and the dichotomy controls were
  recomputed; only `RefineOrCreate.lean` was kernel-checked here.
  Manuscript Lean estates (010–110 etc.) were not rerun; vendored
  Mathlib for 020/040 is in Git LFS archives absent from the repo.
- `lake build` / import-boundary against the Aleph estate were not
  run (standalone Init-only check instead). CriterionLE/InfCriterion
  presence on current main is unverified (local copies only).
- Bounded claim for the slice: the dichotomy holds for arbitrary
  types with `DecidableEq` on the new report type; it does not
  establish that either move is available, admissible, authorized,
  or affordable — price/admissibility are per-instance Terms
  (248 §1, §6), priced in the queue, not discharged here.

## Queue summary

Piece 2: fetch-repair 120–248 + unnumbered to statement level
(serialized, throttled), fetch `DeclarationOwners.tsv` + warrant/
handoff owner leads. Then priced refinement (030 side-bit bound,
221–233 finite comparisons), warrant/mandate (230/242, 100/120/150),
stopping/disclosure (223/233, 110), Bell/LP residue (020/040) —
full order and dependencies in `PLACEMENT_MAP.md`.
