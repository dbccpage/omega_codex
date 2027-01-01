# Change log for *What a Repair Must Preserve*

**Companion files:** [paper.md](paper.md), [paper_claim_ledger.md](paper_claim_ledger.md), [dag/derivations.json](dag/derivations.json)

## 1 January 2027 — Two Ships D1 integration

### Paper

- D1 row updated: the declared leg-split class case is recorded as closed on its stated finite terms (TRC-S09); the general D1 separation remains open and is kept distinct from the finite case. The preferred-next-result paragraph now lists TRC-S09 among the finite witnesses already supplied.

### Claim ledger

- Added TRC-S09: D1 finite case on the declared leg-split class, CLOSED ON FINITE WITNESS (declared class only). TRC-S08 amended to scope the still-open general D1 separation beyond the TRC-S09 finite case. OP-07 / OP-10 rows unchanged; TS-C-05 / TS-C-07 unchanged and kept distinct.

### Code and layout

- The D1-specific content of `experiments/sg0/two_ships_d1/D1Separation.lean` (PR #1981) is integrated into `fm/lean/Aleph/TwoRulesConsolidation.lean` over the canonical predicates: the experiment's local `Obstructed` / `FactorsThrough` are subsumed by `Aleph.Obstruction.ExistsPair` / `Factors` and are not restated; the no-factorization step is the owner's `Aleph.Obstruction.O_blocks_factors`. The experiment directory is unchanged and remains the evidence record. No new Aleph module was created and `fm/lean/Aleph.lean` is unchanged (the consolidation module was already imported in the header block).

### Verification

- Targeted only: `TwoRulesConsolidation.lean` and its direct import closure compiled module-by-module with Lean 4.35.0, exit 0. Axiom audit: `d1_obstructed`, `d1_no_factorization`, `d1_refined_descent`, `d1_sign_separates_pair`, `d1_positive_bit_separates_pair`, `d1_sign_does_not_determine`, `d1_no_one_bit_factorization` depend on no axioms; `d1_equal_split_determines` depends on [propext, Quot.sound] — identical to the experiment receipt's profile. `python3 check_d1.py` re-run against the experiment record: exit 0, 12/12 checks PASS (99 splits at totals (10,8); δ1 attains every integer in [−8,10]). No repository-wide build was run.

## 1 January 2027

### Paper

- Added §13, a bounded addendum: DAG Regge/GR import pass, Regge Walk review disposition, and the two_ships_walk scaffold. No P01–P29 claim changed.

### Claim ledger

- Added §15: P30–P35 IMPORTED (DAG derivations copied into `lean4/`), P36–P38 located-not-copied fences, P39–P45 REPORTED (Regge Walk results not in P01–P29; model-reported, host-unverified, not recomputed).

### Code and layout

- Copied six Lean files from their `fm/lean` owners into `lean4/WitnessedDifference/` (DiscreteGaussBonnet, CornerHolonomy) and `lean4/Reasoning/` (ReggeBianchi, CurvedDerivation, CurvatureCochain, EncounterClocks), each with a provenance block carrying the source sha256; two files had local import lines rewritten to the atlas copies. Both folders are glob-built by the Monograph lib.
- The planning file `experiments/weekend_cleanup/two_ships.md` that commissioned this pass is deleted by the same PR.

### Not replayed

- In the first pass no `lake build` was run; the copies' verification status was their DAG status at source, stated per row in ledger §15. **Follow-up pass (same day):** `lake build` in a fresh clone of PR #1972's branch at head `9ee0388d`, Lean 4.35.0 — completed successfully, 75 jobs, Monograph library with the six copies included. `lake build GrQmDagImports` in ANA-300 likewise completed successfully (4 jobs; only pre-existing `dif_pos`/`dif_neg` deprecation warnings in the DER-16579 source). See ledger §15.5.

## 31 December 2026

### Paper

- The section "Two ships and the limits of reconstruction" now points to the Two Ships text in [papers and derivations](docs/papers_and_derivations.md), to ledger §14, and to the current Lean and Rust files.
- Added one paragraph that reads the video reunion and the clock reunion side by side. It states what each leaves open. It adds no claim.
- Links were repointed: moved files to their new paths, and files that left the tree to the commit in git history that last held them.

### Claim ledger

- Added §14 with the Two Ships rows (A-01 to A-30, OP-3.5, OP-06 to OP-10, S6-01 to S6-05, CR, RN, TS-V, TS-C), moved from `docs/two_ships/paper_claim_ledger.md`.
- The check columns for A, OP and S6 rows named a crate and a Lean module that were not in the repository. They now name `code/rust/tests/ship_claims.rs` and `fm/lean/Aleph/TwoShipsClaims.lean`.
- Repointed Lean line anchors and code paths.
- No claim status changed.

### Code and layout

- All Rust is one crate at `code/rust`. The former `linear_algebra` and `null_cone_replay` crates and the `two_ships` and `two_ships_videos` crates are modules in `code/rust/src`.
- Removed `code/higgs_pure_linear_certificate.json`, `code/latest_ddc_trace.json`, and the Python comparison and mutation scripts of the former replay crate.
- Restored `pyproject.toml` so that `code/python` imports as `gr_l1`.
- Added `dag/derivations.json`.
- `lake build` in `lean4` now succeeds, Monograph included. `TwoShips.lean` moved to its own package `lean4/two_ships`, because the Aleph modules it needs carry the same names as local `WitnessedDifference` modules.
- Repointed tests to moved files and sorted Python imports.
- Removed 61 tests that needed documents or scripts no longer in the tree. One test keeps its source scan and drops its check of a removed document.

### Not replayed

- The standalone runner `scripts/verify_monograph.py` is no longer in the tree, so ledger §6.3 cannot be run as written.
- Two end-to-end tests still fail: a type check that cannot resolve `gr_l1`, and a missing phrase in the null-cone review documents.


## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): appended Two Ships D0–D6 research-demand status table to `paper.md`; TRC rows to `paper_claim_ledger.md`. Negative controls TS-V-10, TS-C-05/07/10 retained; no GR/QM derivation claimed. No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): corrected the D0–D6 table in `paper.md` — D2 now records OP-07 as the established finite bearing-separation witness (was wrongly stated OPEN with no witness); D1 records the OP-10 finite joint transport-and-phase separation and stays open only in general; D3 keeps additive periods and oriented holonomy distinct; D4 keeps the general derivation open while retaining the bounded metric/transport results; D6 separates the rivals (TS-C-05 classical feedback reaches only `√2`; TS-C-07 entangling circuit reproduces the tested states and the `2√2` scores). Ledger: TRC-S03 rewritten (OP-07 established), TRC-S06 corrected, TRC-S08 added for the remaining general separation. Merged onto current main, preserving the concurrent §15.5 build-verification record.
