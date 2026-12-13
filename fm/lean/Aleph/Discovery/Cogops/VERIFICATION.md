# Verification receipt — pieces 1–3 + review remediation

Base: `main` `cf80c893245e0de65906f4d519d406d766444569`
(re-verified piece 3, branch head before update
`f3e28ea2626cd86bca9e131513dd8d9495616e12`, main unmoved).
Additive under `fm/lean/Aleph/Discovery/Cogops/` only.
AuthorityEffect: None.

## Run and passed (piece 3, current staged head)

- Owner diff: 221/222/226/228/229/232 vs ContactHandoff /
  ReciprocalHandoff / CriterionRetention / LocalContactWarrant /
  AuthIncompleteness from piece-2 fetched digests (no refetch, no
  429). Verdict: no family duplicates an owner as stated; owners
  hold qualitative kernel only (no Nat count/width/distance/
  retry/chain/rank/inspection). See OWNER_RECOVERY.md piece-3
  update. TeachingInterface unchecked (fence).
- Lean 4.35.0 (`elan run leanprover/lean4:v4.35.0 lean
  HandoffRetention.lean`, exit 0, no warnings): 24 theorems +
  4 defs, Init-only, no Mathlib/sorry/admit. Axioms: 12
  axiom-free, 4 propext-only, 5 propext+Quot.sound, 3
  (`summary_states_lower_bound`, `summary_width_lower_bound`,
  `panel_distance_survives`) standard propext/Classical.choice/
  Quot.sound via core `List.Nodup.length_le_of_subset` /
  byContradiction — disclosed. Evidence: kernel-checked.
- Python 3.12.3 `controls_handoff_retention.py`: 15,259 exact
  checks (15,244 finite-exhaustive, 12 witness, 3 sanity), exit 0.
  Recomputes: 221 reachable widths 1,2,3,3 / 1,3,5,6, profile
  counts over 64 registers, common-license 4 vs mixed 5;
  226 C(n,k) + window sums n≤8, 15/4, 4/2, 11/4; 232 retry D+f
  adversary + all patterns D≤6,f≤4, D=0 boundary, six-word fixed
  panel 10 vs retry 6, k-cover formula vs brute force, panel
  distance criterion exhaustive, separating families ≤2 fail /
  3 singleton tests suffice; 222 all assignments/flips, majority
  locates desk, entry twins, fixed panels, two-flip/two-desk
  boundaries; 228 GF2 span iff determines (all panels ≤3, all
  targets), rank differences, erasure panels 2/4, adaptive 3;
  229 balanced capacity + exchange, seven-desk 7/4/3, strategy
  worst-case recursion, masked suffix counts.
- Paper-extraction check: 229 suffix formula corrected to
  max(0,k-j) (healthy j=k+1 needs 0; manuscript k-j assumes
  stopped j≤k); 221 common-license 4 assumes common summary
  before license known to encoder. Both marked in ledger.
- Ledger 146 → 147 rows (COG-147 built slice); COG-104/105/109/
  111/112/115 discovery-local → extends-owner, verification
  supplied → kernel-checked/recomputed-piece3. Relationship:
  discovery-local 45, extends-owner 18 (rest unchanged).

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
