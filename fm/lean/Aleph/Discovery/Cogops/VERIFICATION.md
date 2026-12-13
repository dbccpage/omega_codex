# Verification receipt — pieces 1–2 + review remediation

Base: `main` `cf80c893245e0de65906f4d519d406d766444569`
(re-verified piece 2; branch head before update
`4f982ce5d4178732f9a0f5242c4b2a37cb81e010`). Additive under
`fm/lean/Aleph/Discovery/Cogops/` only. AuthorityEffect: None.

## Run and passed (piece 2 + remediation, current staged head)

- Lean 4.35.0 (`elan run leanprover/lean4:v4.35.0 lean <file>`,
  exit 0, no warnings):
  - `RefineOrCreate.lean`: 27 theorems + 7 defs/inductive,
    Init-only, no Mathlib/sorry/admit. Axioms: 22 axiom-free,
    5 propext-only, no Classical.choice.
  - `PricedRefinement.lean`: 17 theorems + 5 defs, Init-only.
    Axioms: 10 axiom-free, 5 propext-only, 2
    (`side_bits_lower_bound`, `three_bit_sum_needs_two_bits`)
    depend on standard `propext, Classical.choice, Quot.sound`
    via core `List.Nodup.length_le_of_subset` — disclosed, not
    hidden; no sorry/admit/unauthorized axioms.
  Evidence class: kernel-checked theorems.
- Python 3.12.3, exit 0 both:
  - `controls_refine_or_create.py`: 6,492 exact checks
    (6,466 finite-exhaustive, 24 witness, 2 sanity). Piece-1
    count 5,806 superseded: Fraction sanity removed (−1),
    carrier-map erasure + collapsing witness + constant-report
    bound added.
  - `controls_priced_refinement.py`: 146,643 exact checks
    (146,626 finite-exhaustive, 15 witness, 2 sanity), incl.
    brute-force 030 construction over 216 (X=3) + 256 (X=4)
    report/demand pairs. Scope: pairwise monotone-price checks
    dominate the exhaustive count; stated in-file.
- Fetch-repair: serialized throttled GitHub reads (listing +
  ledger/principal text per dir, ~4 s spacing), all 47 dirs
  120–248 + unnumbered, plus 239/246 main papers,
  `DeclarationOwners.tsv`, 5 G4 owner files. No 429. Ledger
  144 → 146 rows; supplied-via-index 41 → 0; unverified-lead
  48 → 4; corrections marked in-row (225, 160, 180, 097, 099).
- 248 provenance: manuscript blob
  `d46a210e605e1e8624573a7164555e3840cc614e` and
  `finite_witness.py` blob `3a7cbd227823adcddcc5e0772c84fdd626d3a4de`
  at base; `git hash-object` of local manuscript copy =
  `d46a210e…` (byte identity, not size match); manuscript also
  fetched via GitHub piece 2 with same SHA.

## Review remediation (REQUEST CHANGES on head 4f982ce5)

Verified each finding against staged code; all P1/P2 legitimate,
none refuted:

- **P1a dichotomy vs operational rules — fixed.** Renamed
  `dichotomy` → `adequacy_dichotomy` (+ carrier-map variant),
  docs state obstruction hypothesis unused / disjunctive adequacy.
  Added operational layer: `ResponseClass`/`classify`,
  `adequate_response_classification` (neither excluded, genuine
  change vs original), `neither_is_persistence`, retention
  corollaries. Ledger COG-132/133, README, placement updated;
  no canonical two-rule / S^n identification.
- **P1b carrier erasure — fixed.** `e` renamed carrier map;
  `carrier_map_erasure` (collapse forces identification, retention
  impossible), `adequacy_dichotomy_carrier_embedding` (injective
  hypothesis earns "embedding"). Controls: collapsing-map
  exhaustive + witness positive detection.
- **P1c price claims — fixed.** Price corollaries renamed
  structural necessities; "exactly one bit" → one Boolean
  coordinate suffices + constant-report lower-bound class;
  "exactly those distinctions"/half claims removed. Piece 2
  defines cost functionals + comparison classes explicitly.
- **P2 Fraction sanity — fixed.** Removed
  `Fraction(1,2)+Fraction(1,2)==1` and price-split reading;
  controls recounted (above). Same tautology removed from
  piece-2 controls.
- **P2 248 provenance — fixed.** Blob-SHA verification above.
- **P2 CI receipt — fixed, inheritance evidenced below.**
- **P2 owner declarations — fixed.** G4 owners +
  `DeclarationOwners.tsv` fetched statement-level
  (`OWNER_RECOVERY.md`); restatements fenced Discovery-local,
  no promotion language.
- **Architecture layers — adopted** in README/PLACEMENT_MAP
  with closed/partial/open status per layer.

## CI (Actions run 49075873735, reviewer-supplied; check-runs API
## returned 403 to this connector, so run detail is supplied)

Import boundary PASS, Vercel PASS. Fast gate / web / dev CI FAIL
on missing manifest/modules. Inheritance evidence at base
`cf80c893` (this PR is additive under `Discovery/Cogops/` only
and cannot delete/move these paths):
- `omega_engine/crates_rs/Cargo.toml`: absent on main
  (get_file_contents: path does not exist).
- `lib/workbench/zip.ts`: absent at that path on main; only
  match `anomalon/omega_engine_applications/anomalon_web/lib/workbench/zip.ts`.
- `openrouter_key_check` / `context_outcome.rs`: code search on
  main shows references to moved paths
  (`omega_engine_woland/infrastructure/providers/openrouter_key_check`,
  `code/rust/core/types/context_outcome.rs` vs
  `omega_types/src/context_outcome.rs` in the Moscow tree).
Verdict: failures inherited from base (missing/moved paths at
`cf80c893`), not introduced by this PR. Repo-wide CI not fixed
here (outside `Discovery/Cogops/` scope).

## Not run / owed

- `lake build`, Aleph import-boundary, compilation against estate:
  not run (standalone Init-only; restated shapes).
- Manuscript Lean/Python/Rust estates: not rerun; numbers supplied
  unless row says recomputed/kernel-checked. Vendored Mathlib
  (020/040) LFS absent.
- Subdirs/sources/receipts for partial rows unfetched (120–150,
  160–220, 247 applied papers, unnumbered audit dirs, 221–246
  code/lean4). `LggrVIII` statements names-only. Criterion order
  outside Aleph proper; placement owed.
- No merge; review/merge Jeremy's.
