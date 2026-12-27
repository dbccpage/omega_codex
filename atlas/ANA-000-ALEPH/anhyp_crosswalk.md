# Anhypostatic Calculus ↔ ANA-000 Crosswalk (2026-12-25)

Source: `experiments/006_below_above_outside_lean/anhypostatic_calculus/` at main
`795509558df07db8b6c81b45d4a8e40039e436e1`. Target: `atlas/ANA-000-ALEPH/`.
Method: full census of both trees; claim-by-claim comparison of the seven
anhypostatic transcripts against `paper.md` §17, `paper_claim_ledger.md`
Part XII (`ANHYP-01/02`), `foundational_dag.md`, and
`operads_and_antibodies.md` (`AC-AB01..10` crosswalk). No claim below is
promoted beyond the evidence class its source states. No Lean was changed,
so no compilation was required; every Round 5/6 result is prose-checked
only and is fenced as such in the ledger.

## Census

| Tree | Files | Content |
|---|---|---|
| `anhypostatic_calculus/` | 7 files, 336,346 B, all Markdown | `v000` Round 1 (88,717 B), `v001` Round 2 (93,797 B), `v002` Round 3 (41,178 B), `v003` Round 4 (18,534 B), `v004` Round 5a (34,510 B), `v005` Round 5b (21,574 B), `v006` Round 6 (38,036 B). Each file = prompt + one model response (DeepSeek Flash / Fugu Max V2). No Lean, no code. |
| `ANA-000-ALEPH/` | 597 files at 2026-12-25 snapshot (pre-M4) | 206 md, 155 py, 88 svg, 56 lean (1,419,741 B), 29 json, 24 rs, 14 sql, misc. Historical subtrees at that snapshot: `levels/` 209, `docs/` 152, `code/` 92 (retired 2026-12-27; consolidated into `src/aleph` & `src/alephir`), `images/` 88, `lean4/` 43 (retired 2026-12-27; consolidated into `fm/lean/Aleph/Core/`), top-level 9, `archive_historical/` 4. |

## What ANA-000 already had (Rounds 1–4)

- `paper.md` §17 summarized Rounds 1–4 with per-round verdicts; the finite
  alignment obstruction (`n!` / `B_min = ⌈log₂(n!)⌉`) and the compiled
  `030_HostCommitmentsAndBoundary` controls.
- Ledger `ANHYP-01` (compiled controls) and `ANHYP-02` (alignment
  obstruction, prose application of `O`).
- Antibodies `AC-AB01..AC-AB10` deduplicated against `FAB-01..FAB-17`.

## What the anhypostatic tree has that ANA-000 lacked (now incorporated)

| Source | Content | Disposition |
|---|---|---|
| `v004` §2 | Full 12-pair `AC-0..AC-3` dependency audit with scoped sub-terms (`0a/0b/0c`, `1a/1b`, `2c/2v`, `3`); linear hierarchy refuted | `paper.md` §17 + ledger `ANHYP-03` |
| `v004` §1.3/§4 | Round 4 invariance question answered: invariant binary verdict under full independent renaming is constant; validates no endpoint-specific bridge | `paper.md` §17, §19.1 replaced + ledger `ANHYP-04` |
| `v005` §§1–5 | Convention-relativity of localized alteration; recoding survival exactly under injective position-preserving bridges; glyph identity eliminable, comparison not | `paper.md` §17 + ledger `ANHYP-05` |
| `v005` §9 | Classification theorem: invariant Boolean consequences = functions constant on `~C` chain-closure classes; collapse-rich vs all-injective extremes | `paper.md` §17 + ledger `ANHYP-06` |
| `v006` §§00–04 | Bridge-indexed complementarity (CM1), all-bridge collapse, compatibility ↛ complementarity, recoverability ≠ establishment, CM3 equal-`G` refutation, CM4 shared-variable consumption, target D inexpressible | `paper.md` §17 + ledger `ANHYP-07` |
| `v005` §8, `v006` §05 | 6 candidate antibodies, 5 candidate operations | Recorded as undeduplicated candidates in `operads_and_antibodies.md`; no `FAB`/`FOP` numbers assigned |

## What ANA-000 states stronger than the anhypostatic tree

- The compiled controls (`ANHYP-01`): ANA-000 refuted Round 1's
  2-inscription necessity claim by a Lean theorem
  (`single_use_unit_warrant_unique`); the transcripts retain the original
  claim in their Round 1 record. ANA-000 is authoritative here.
- `ANHYP-02` grounds the alignment bound in the existing kernel `O`;
  the transcripts state it as a standalone capacity condition (`v004`
  explicitly keeps it at that scope). No conflict; ANA-000's grounding
  is the stronger statement and is retained.

## Contradictions and defects found (reported, not smoothed)

1. **Stale frontier status (fixed by this update).** `paper.md` §17/§19.1,
   `foundational_dag.md`, and the ledger described Rounds 1–4 as the
   complete investigation and Round 5 as a future question. Rounds 5 and
   6 already existed in the source tree. §17/§19/DAG updated; the Round 5
   question is recorded as answered, and Round 6's frontier question
   replaces it.
2. **"Round 5" names two different investigations.** `v004.md` (DeepSeek:
   `AC-0..AC-3` dependency audit, no parser in prompt) and `v005.md`
   (Fugu: "The Tyranny of Representation", inscription experiments) carry
   different prompts and non-overlapping results. ANA-000 §19.1's former
   "Round 5" question matches `v004`'s prompt only. This update cites
   them as Round 5a (`v004`) and Round 5b (`v005`); the source files are
   not renamed.
3. **Scope caveat on `v006`'s all-bridge collapse.** The ledger in
   `v006` states the iff for the "finite 3-role, two-valued total-report
   model" without repeating that the countermodel direction needs the
   second report to be non-injective (true in CM1). If `r₂` were
   injective, all-bridge recovery could exceed `r₁`-factorization.
   `ANHYP-07` carries the caveat.
4. **No contradiction on the naming verdict.** Both trees agree:
   `NAME FIXED BUT CALCULUS NOT EARNED`. Round 6 re-derives it
   (`REFUTED` that Round 6 yields an internal calculus).

## Canonical-manuscript fence

The Projection Obstruction canonical manuscript is a different paper and
was not touched. Within ANA-000, all pre-existing §17 text is preserved;
this update extends the section, adds ledger rows `ANHYP-03..07` after
`ANHYP-02`, updates the DAG frontier node label, and adds the candidate
note in `operads_and_antibodies.md`. No established claim was edited,
weakened, or deleted.

## Residuals

- No Round 5/6 result is Lean-compiled; formalizing `ANHYP-04`, `ANHYP-06`,
  or the all-bridge collapse in `AlephCore/030` is the natural next slice and
  was not attempted here.
- The 6 candidate antibodies / 5 candidate operations await a dedup pass
  against `FAB`/`FOP` before any register promotion.
- `v002` (Round 3) remains research motivation only, as before; nothing
  in Rounds 5–6 promotes it.
