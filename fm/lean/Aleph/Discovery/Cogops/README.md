# Discovery/Cogops — pieces 1–3 + review remediation

Piece-by-piece expansion of `fm/lean/Aleph/Discovery/` from
`atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/`, staged entirely
under `Discovery/Cogops/` (sibling expansions own the Discovery root
and `Discovery/Pfp/`). Additive only; manuscripts untouched.
**AuthorityEffect: None.** Review/merge stay Jeremy's.

Base: `main` = `cf80c893245e0de65906f4d519d406d766444569`
(re-verified piece 3; branch head before this update `f3e28ea2`).
COGOPS at base: **58 directories (50 numbered 010–248 + 8
unnumbered) + 9 top-level files**.

## Architecture layers (organizing frame, review remediation)

| Layer | Status |
|---|---|
| Primitive Difference | owned elsewhere / assumed as data; not built here |
| Obstruction | **closed**: owned `Aleph.Obstruction.O/Factors`; crosswalk only |
| Adequacy | **closed**: owned fibre iff; `adequacy_dichotomy` is disjunctive adequacy, not an operational calculus |
| Transition | **built, Discovery-local**: operational classification separation-only / identification-only / both / neither, carrier-map erasure vs injective embedding (`RefineOrCreate.lean`) |
| Retention | **built, Discovery-local** (piece 3): summary state/width counting, retry D+f, panel distance, chain attribution, capacity exchange, teaching desk (`HandoffRetention.lean`) diffed against recovered owners, which own only the qualitative kernel; atomicity/durability still open |
| Price | **built, Discovery-local**: `PricedRefinement.lean` + piece-3 handoff prices under explicit cost functionals + comparison classes; 221/222/226/228/229/232 numbers recomputed in controls |
| Admission | **open**: mandate/admissibility/authorization; owner lead `AuthIncompleteness` (authorization requires adequacy), no mandate calculus recovered; `AuthorityEffect: None` throughout |

Nothing here identifies with a canonical two-rule calculus or an
S^n promotion. Standalone restatements stay fenced Discovery-local
pending statement-level diff against owners and Jeremy's review.

## What pieces 1–3 deliver

- `CLAIM_LEDGER.tsv` — 147 rows, all 58 dirs + 9 top files + 3 built
  slices. Relationship and verification are separate columns.
  Fetch-repair (piece 2) fetched listings + principal text/ledger
  for all 47 dirs 120–248 + unnumbered, serialized throttled, no
  429; `supplied-via-index` rows went 41 → 0, `unverified-lead`
  48 → 4. Depth per row is fenced (subdirs/sources often unfetched).
- `OWNER_RECOVERY.md` — owners recovered before building, updated
  piece 2: `DeclarationOwners.tsv` fetched, `CriterionLE` located
  outside Aleph proper, G4 warrant/handoff/retention owners fetched
  statement-level.
- `RefineOrCreate.lean` — adequacy dichotomy + operational
  transition classification + retention + carrier-map erasure /
  injective embedding + witness. 27 theorems, Init-only,
  kernel-checked Lean 4.35.0 (22 axiom-free, 5 propext-only).
- `PricedRefinement.lean` — piece 2: 030 side-information bound
  (necessity general finite form + sufficiency construction),
  cheapest-adequate existence/non-uniqueness/nonattainment,
  least-distinguishing ≠ cheapest counterexample + monotone-price
  bridge, budget monotonicity, near-misses. 17 theorems,
  kernel-checked Lean 4.35.0 (10 axiom-free, 5 propext-only, 2 with
  standard `Classical.choice`/`Quot.sound` via core counting lemma,
  disclosed). Cost functionals + comparison classes explicit in
  the header; no quantitative claim without both.
- `HandoffRetention.lean` — piece 3: summary separation + state/
  width counting (221/226/232-K as priced-bound instances), retry
  D+f with D=0 boundary, fixed-panel distance criterion both
  directions, separating-family lemma, chain majority +
  indistinguishability (222), capacity exchange + masked receipts
  (229), teaching-desk separation (228). 24 theorems, Init-only,
  kernel-checked Lean 4.35.0 (12 axiom-free, 4 propext-only,
  5 propext+Quot, 3 standard Classical trio via core counting).
- Controls (exact, evidence-classed): `controls_refine_or_create.py`
  6,492 checks; `controls_priced_refinement.py` 146,643 checks;
  `controls_handoff_retention.py` 15,259 checks (15,244
  finite-exhaustive, 12 witness, 3 sanity) recomputing
  221/222/226/228/229/232 constructions and numbers.
- `PLACEMENT_MAP.md`, `VERIFICATION.md` — placement, queue, receipt
  incl. review remediation item-by-item and CI inheritance evidence.

## How to verify

```sh
elan run leanprover/lean4:v4.35.0 lean RefineOrCreate.lean
elan run leanprover/lean4:v4.35.0 lean PricedRefinement.lean
elan run leanprover/lean4:v4.35.0 lean HandoffRetention.lean
python3 controls_refine_or_create.py     # Python 3.12.3
python3 controls_priced_refinement.py
python3 controls_handoff_retention.py
```

## Fences (read before citing)

- Manuscript numbers are supplied unless a row says recomputed /
  kernel-checked. Manuscript Lean/Python/Rust estates were not
  rerun; subdirectories (`code/`, `lean4/`, `sources/`, receipts)
  are listing-only unless a row says fetched. Partial-depth rows:
  120–150, 160–220, unnumbered principal texts; 247 plan only;
  160/180 one release/example each.
- 248 provenance is blob-SHA verified, not size-matched: manuscript
  `d46a210e605e1e8624573a7164555e3840cc614e`, `finite_witness.py`
  `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`, both at base
  `cf80c893`; local copy hashes to the manuscript blob and the
  manuscript was fetched via GitHub in piece 2.
- `lake build` / import-boundary against the Aleph estate not run
  (standalone Init-only checks; restated shapes fenced).
  `LggrVIII` statements names-only. Criterion order lives outside
  Aleph proper (ANA-005 `Muse003Criterion.lean`), placement open.
- Bounded claims: adequacy dichotomy does not establish either
  move available/admissible/affordable; priced results are relative
  to admitted cost functionals + comparison classes; price,
  admissibility, codebook, mandate are per-instance Terms.
- CI: import boundary PASS, Vercel PASS; fast gate/web/dev CI FAIL
  on missing/moved paths already absent at base `cf80c893`
  (evidence in `VERIFICATION.md`). Repo-wide CI not fixed here.

## Queue summary

Next: warrant/mandate (230/242 + 150) vs `AuthIncompleteness`;
stopping/disclosure (223/233); darkening comparison classes;
LP/Bell recompute; carrier/transport; depth repair incl.
`TeachingInterface`; promotion pass (Jeremy's call). Full order
in `PLACEMENT_MAP.md`.
