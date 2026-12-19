# Change Log — ANA-003-GEN

`atlas/papers/000_genesis/` is the historical name of this directory.

## 2026-12-11 — Aleph ownership

- The 255 theorems and 48 claim rows stay historical. They are not automatic Aleph owners.
- Chapters 1-3 remain the historical active core. Chapters 4-8 remain deferred.
- The WDP frontier stays open. Refutations were not withdrawn.

---

# Earlier log (`atlas/papers/000_genesis/`)

**AuthorityEffect:** None.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`lean-toolchain`).

---

## Cutover PR — 2026-12-06 (Legacy Subtree Retirement, Steady-State Layout & External Caller Retargets)

- **Branch:** `genesis-cosmos-atlas-cutover` off `origin/main` (`d0dd225b6e`).
- **Authorized Cutover Summary:**
  1. Preserved shared EBNF recognizer [code/grammar/check_grammars.py](code/grammar/check_grammars.py), retargeted [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py) & [code/tests/test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) to `experiments/0_u0_u1_genesis_results/u0_decision_memory/`, and made `experiments/0_u0_u1_genesis_results/u0_decision_memory/replay.py` self-contained.
  2. Retired legacy subtrees (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, legacy `code/`/`lean4/`/`docs/` files, and `.gitkeep`), promoted steady-state [README.md](README.md) (`34` total files under `atlas/papers/000_genesis/`), and updated [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) Phase B for post-cutover steady-state enforcement.
  3. Retargeted live external callers across `.gitattributes`, Rust checks (`checks_g02`, `checks_g03`, `checks_g07`), `dag/derivations/integration/tfqm/mssn/lakefile.toml`, `education/` scripts & YAMLs, and `554` editable Markdown links across `163` files while keeping all `34` `frozen_or_hash_locked` paths and `2` excluded `education/9_*` paths untouched; left `dag/taxonomy/` untouched because `operations/dag/taxonomy/catalogue.py check --revision origin/main` exits `1` upstream (`ValueError: Compared statement changed for OWE-18: DER-14801`).

## Chunk 6 — 2026-12-06 (Worked Examples Appendix, Cutover Runbook & Final Full `--check-callers` Audit)

- **Branch:** `genesis-cosmos-atlas-chunk-6` stacked on Chunk 5 (`44092a54f9`).
- **Changeset (`2` new Chunk 6 files added, `3` Chunk 0–5 files updated, `0` baseline legacy files modified or deleted):**
  1. [docs/worked_examples_appendix.md](docs/worked_examples_appendix.md) — Worked finite-model and exact numerical control table across Chapters 1–8 linking `code/controls/` and `lean4/GenesisAtlas/Ch01..Ch08`.
  2. [docs/cutover_runbook.md](docs/cutover_runbook.md) — Ordered post-PR steady-state cutover checklist covering `354` `editable_active` external paths, non-mutation fences for `34` `frozen_or_hash_locked` paths and `2` excluded `education/9_*` paths, removal sequencing for the `2,537` legacy files once approved, and disposition of legacy `test_witness_tower.py`.
  3. [paper.md](paper.md) (updated status banner, `Appendices & Cutover Custody` links, and closing summary) & [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `32` Chunk 0–6 files).

## Chunk 5 — 2026-12-06 (Cross-Artifact Binding Verifier, Mutation Controls & Permanent Lean CI Runner)

- **Branch:** `genesis-cosmos-atlas-chunk-5` stacked on Chunk 4 (`fd47c4d4c9`).
- **Changeset (`3` new Chunk 5 files added, `2` Chunk 0–4 files updated, `0` baseline legacy files modified or deleted):**
  1. [code/verify_atlas_bindings.py](code/verify_atlas_bindings.py) — Deterministic cross-artifact binding verifier checking `48/48` claim ID bijection across [paper.md](paper.md) and [claim_ledger.md](claim_ledger.md), `251/251` public Lean theorems (`Ch01`–`Ch08`) paired 1-to-1 with `#print axioms` directives in [Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) and zero `sorry` / `axiom` / `opaque` declarations, bidirectional theorem citations, `16/16` cited `test_chunk*.py` unit tests, and preservation of all `13` mandatory boundary tokens in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md).
  2. [code/tests/test_atlas_bindings.py](code/tests/test_atlas_bindings.py) — `2` unittest methods covering the live `48`/`251`/`16`/`13` repository binding summary plus `6` fail-closed mutation scenarios (tampered claim ID, dropped `#print axioms` line, phantom theorem citation, injected `sorry`, missing test reference, altered `PGM-031`).
  3. [code/verify_lean4_atlas.py](code/verify_lean4_atlas.py) — Self-contained Lean 4 compiler & `#print axioms` gate building `Ch01`–`Ch08` + `Audit_AllAxioms.lean` into a temporary `.olean` directory (leaving zero artifacts inside `atlas/papers/000_genesis/`) with `-DwarningAsError=true` on pinned `leanprover/lean4:v4.33.0` (`0 Classical.choice`, `0 sorryAx`) and optional `--also-v435` transparent check.
  4. [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `30` Chunk 0–5 files).

## Chunk 4 — 2026-12-06 (Chapters 7–8 Lean, `Audit_AllAxioms`, Auth/OpenTerms/WDP Controls, `paper.md` Ch. 7–8)

- **Branch:** `genesis-cosmos-atlas-chunk-4` stacked on Chunk 3 (`e528ed253b`).
- **Changeset (`5` new Chunk 4 files added, `4` Chunk 0–3 files updated, `0` baseline legacy files modified or deleted):**
  1. [lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean](lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) (`46` public theorems under pinned `v4.33.0`: `18` `[none]`, `17` `[propext]`, `11` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [lean4/GenesisAtlas/Ch08_WdpInterface.lean](lean4/GenesisAtlas/Ch08_WdpInterface.lean) (`22` public theorems under pinned `v4.33.0`: `14` `[none]`, `2` `[propext]`, `6` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; exports all `13` `FrontierId` obligations typed `.openObligation`).
  3. [lean4/GenesisAtlas/Audit_AllAxioms.lean](lean4/GenesisAtlas/Audit_AllAxioms.lean) (imports `Ch01`–`Ch08` and emits `#print axioms` across all `251` public theorems: `0` `Classical.choice`, `0` `sorryAx`, `0` custom `axiom`s on pinned `v4.33.0`; `11/251` theorems pick up `Classical.choice` transitively through `v4.35.0` `Init` internals while compilation `-DwarningAsError=true` succeeds on both).
  4. [code/controls/chunk4_auth_wdp_controls.py](code/controls/chunk4_auth_wdp_controls.py) & [code/tests/test_chunk4_auth_wdp.py](code/tests/test_chunk4_auth_wdp.py) (`3` mutation-sensitive unit tests covering the `16`-cell agent capability grid `(3, True, 2, 1)` & `0` replay wins, `inspectBounded(3)` vs `4`, `coupled_solution_count=0`, `gen_wdp_73_count=29771`, `TFQ-0581` branches, `TFQ-0555` antisymmetry/broken loop, and `13` open frontier items).
  5. [paper.md](paper.md) (Chapters 7–8 `GCA-C7-01..06` and `GCA-C8-01..06`), [claim_ledger.md](claim_ledger.md) (`48/48` canonical claims populated), and [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `27` Chunk 0–4 files).

## Chunk 3 — 2026-12-06 (Chapters 5–6 Lean, FOC Gluing/Monodromy & Signed Bell Controls, `paper.md` Ch. 5–6)

- **Branch:** `genesis-cosmos-atlas-chunk-3` stacked on Chunk 2 (`0677155560`).
- **Changeset (`4` new Chunk 3 files added, `4` Chunk 0–2 files updated, `0` baseline legacy files modified or deleted):**
  1. [lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean](lean4/GenesisAtlas/Ch05_ObstructionAndGluing.lean) (`36` public theorems: `15` `[none]`, `11` `[propext]`, `10` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [lean4/GenesisAtlas/Ch06_SignedBell.lean](lean4/GenesisAtlas/Ch06_SignedBell.lean) (`15` public theorems: `7` `[none]`, `8` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; separates five `14/5` CHSH objects with Tsirelson attainment kept `OPEN`).
  3. [code/controls/chunk3_foc_bell_controls.py](code/controls/chunk3_foc_bell_controls.py) & [code/tests/test_chunk3_foc_bell.py](code/tests/test_chunk3_foc_bell.py) (`2` mutation-sensitive unit tests covering `0` twisted vs. `2` flat sections, `0/8` 2-tag sender-view colorings, open-path `0` vs. `C₃` `ℓ¹ = 6` on `(2, 2, 2)`, `codexSignedPR` `W=16, N=8`, and `4` distinct exact `Fraction(14, 5)` correlator tuples with `16` positive Q2 cells).
  4. [paper.md](paper.md) (Chapters 5–6 `GCA-C5-01..06` and `GCA-C6-01..06`), [claim_ledger.md](claim_ledger.md) (`GCA-C5..C6` populated), and [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `22` Chunk 0–3 files).

## Chunk 2 — 2026-12-06 (Chapters 3–4 Lean, `S(n)`/Capacity/Endogenous Controls & `paper.md` Ch. 3–4)

- **Branch:** `genesis-cosmos-atlas-chunk-2` off merged Chunk 1 `origin/main` (`2908430856`, PR `#1031`).
- **Pre-Check:** Ran `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` on `2908430856` (`exit 0`, all `2,537` crosswalk rows and `419` caller rows verified).
- **Changeset (`4` new Chunk 2 files added, `4` Chunk 0–1 files updated, `0` baseline legacy files modified or deleted):**
  1. [lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean](lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`49` public theorems: `20` `[none]`, `9` `[propext]`, `20` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`; replaced `List.erase` with pure monomorphic `eraseNat` and `Classical.choice` in `unequal_finite_alphabets_not_iso` with constructive `fin_pigeonhole`).
  2. [lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean](lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean) (`17` public theorems: `7` `[none]`, `8` `[propext]`, `1` `[Quot.sound]`, `1` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  3. [code/controls/chunk2_sn_endogenous_controls.py](code/controls/chunk2_sn_endogenous_controls.py) & [code/tests/test_chunk2_sn_endogenous.py](code/tests/test_chunk2_sn_endogenous.py) (`4` mutation-sensitive unit tests covering Sense a/b/tower separation, `0/200` `carrierCard` vs. `1 + g + 3*g^2` matches at stages `0` and `2`, finite pigeonhole & `2^n - n` debt table, strict horizon separation `T = 0..4`, `0/128` depth-2 `disturbSys` XOR solvers under erasure, and `ambientSys` / `MirrorState` controls).
  4. [paper.md](paper.md) (Chapters 3–4 `GCA-C3-01..06` and `GCA-C4-01..06`), [claim_ledger.md](claim_ledger.md) (populated `GCA-C3..C4` rows), and [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `18` Chunk 0–2 files).

## Chunk 1 — 2026-12-06 (Chapters 1–2 Lean, Rungs 0–1 Controls & `paper.md` Ch. 1–2)

- **Branch:** `genesis-cosmos-atlas-chunk-1` off merged Chunk 0/0.1 `origin/main` (`4936560c97`).
- **Pre-Check:** Ran `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` on `4936560c97` (`exit 0`, all `2,537` crosswalk rows and `419` caller rows verified).
- **Changeset (`5` new Chunk 1 files added, `3` Chunk 0/custody files updated, `0` baseline legacy files modified or deleted):**
  1. [lean4/GenesisAtlas/Ch01_GroundAndDiff.lean](lean4/GenesisAtlas/Ch01_GroundAndDiff.lean) (`32` public theorems: `19` `[none]`, `13` `[propext]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under both `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  2. [lean4/GenesisAtlas/Ch02_FibersAndU1.lean](lean4/GenesisAtlas/Ch02_FibersAndU1.lean) (`34` public theorems: `17` `[none]`, `9` `[propext]`, `1` `[Quot.sound]`, `7` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorry`, `0` custom `axiom` declarations; compiled cleanly under both `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).
  3. [code/controls/chunk1_rungs01_controls.py](code/controls/chunk1_rungs01_controls.py) & [code/tests/test_chunk1_rungs01.py](code/tests/test_chunk1_rungs01.py) (`7` mutation-sensitive unit tests covering `<>` 4-state split, `G3`/`nearCm` `0/27` quotient block, Q12/L6 `6/27` bijective maps on `g=(0,2,1)`, real U0 decision-memory JSON census `16`/`13`/`4`/`36`, constructive `Fin n` factorization vs. `first_lost`, `R2L` cost-1 insufficiency & `(2,1)`/`(2,2)`/`(3,2)` & `newRuleAll 0` erasure, and `BypassContact` 4-defeat controls).
  4. [paper.md](paper.md) (Abstract, 8-chapter Executive Map with Chapters 3–8 `[PLANNED]`, Chapters 1–2 `GCA-C1-01..06` and `GCA-C2-01..06` with 5-field headers and explicit `(task, comparison class, cost measure)` triples), [claim_ledger.md](claim_ledger.md) (populated `GCA-C1..C2` rows), and [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) (`EXPECTED_ADDITIVE_FILES` updated to `14` Chunk 0–1 files).

- **Review replay.** On Lean 4.33.0 both chapters compiled with warnings treated as errors. The dependency census covered all 66 public theorems. The Python controls now evaluate each plugged context against the full instance set, use the diagonal binary fixture, and implement the seven-field contact predicate. All seven tests passed. A separate comparison with Lean agreed on 384 contact-predicate results and 40 finite regimes.

## Chunk 0.1 — 2026-12-06 (Review Corrections, Per-File Caller TSV, Custody Verifier & Recoverable Rejection Records)

- **Branch:** `genesis-cosmos-atlas-chunk-0-corrections` off merged Chunk 0 `origin/main` (`786d6cfd1f`).
- **Changeset (`3` verbatim rejection records committed, `1` Python verifier + `1` caller TSV added, `5` Chunk 0 `.md` files updated; `0` baseline legacy files modified or deleted):**
  1. **Three wording/preservation corrections:**
     - Split `PGM-031` out of the blanket withdrawal row in [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) into `WITHDRAWN; FINITE DIFFUSION RETAINED` matching `paper/paper_claim_ledger.md` line 144 (SHA-1 pinned in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv)).
     - Clarified in Table B that $\neg Z(D(x, y)) \Rightarrow x \neq y$ (`noSameness_ne`) is the contrapositive of diagonal zero ($x = y \Rightarrow Z(D(x, y))$), not of $Z(D(x, y)) \Rightarrow x = y$.
     - Updated [docs/architecture_blueprint.md](docs/architecture_blueprint.md) line 19 from `0 custom declarations` to `0` custom `axiom` declarations.
  2. **Regenerated caller census & per-file TSV:** Re-ran the pinned `10f3346a48` census adding the `"000_genesis"` pattern, emitted [docs/caller_impact_audit.tsv](docs/caller_impact_audit.tsv) (`419` rows), and reconciled [docs/caller_impact_audit.md](docs/caller_impact_audit.md) with zero area truncation (`354` `editable_active` files across all `28` areas summing to `419` total).
  3. **Committed baseline vs. current-tree custody verifier:** Added [code/verify_chunk0_custody.py](code/verify_chunk0_custody.py) separating Phase A (`10f3346a48` baseline parity) from Phase B (current-tree `2,537`-file preservation and Markdown hygiene checks).
  4. **Mandatory rejection records tracked in Git:** Added verbatim `documentation/grok_passes/` files (`grok_passes_0-4_results.md`, `grok_passes_5_plus_results.md`, `slice_1_tfq_0581_covering_bound.md`) and linked them directly from [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) and [docs/architecture_blueprint.md](docs/architecture_blueprint.md).

## Chunk 0 — 2026-12-06 (Corpus Census, Architecture Blueprint, Crosswalk, Open Register & Caller Audit)

- **Baseline:** Branched cleanly as `genesis-cosmos-atlas-chunk-0` from `origin/main` at `10f3346a481c132021f9f1745357cba772fbfb43` (`Record why the GRH error budget is paid once (#1025)`).
- **Changeset (`7` new files added under `atlas/papers/000_genesis/`, `0` files modified, `0` files deleted):**
  1. [docs/architecture_blueprint.md](docs/architecture_blueprint.md) — 10-root authorized source corpus table (excluding `education/9_omega_engine_documentation/`), 8-chapter unified `paper.md` outline (`U0` -> WDP), target `lean4/` module DAG (`Ch01`–`Ch08` + `Audit`), target `code/` layout, and 6-chunk stop-and-PR schedule.
  2. [docs/provenance_crosswalk.md](docs/provenance_crosswalk.md) — Subtree custody summary (`2,537` files, `17,572,063` bytes across `11` top-level entries under `atlas/papers/000_genesis/`) and Chunk 5 cutover checklist.
  3. [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv) — Deterministic 1-to-1 per-file manifest (`2,537` data rows + header) recording path, legacy subtree, `git_blob_sha1`, byte size, Chunk 5 disposition, target chunk, and rationale.
  4. [docs/refuted_and_open_register.md](docs/refuted_and_open_register.md) — Anti-inflation firewall consolidating withdrawn proposals, witnessed refutations (`G3`, `TFQ-0520`, `SnCarrier`, `TFQ-0581`, `TFQ-0570`, five `14/5` CHSH objects, `TFQ-0555`, off-line zeta `s = 3/4`, Gate E), open obligations (`OWE-05`, `02_genesis_original_open`, `S(2)->S(3)`, `15` partial pin `e38945d` seeds, `GEN-WDP-O01..O05`, `OWE-4264`, `OWE-350`, `R7`/`IMG-10`), and `Classical.choice` dependency boundaries.
  5. [docs/caller_impact_audit.md](docs/caller_impact_audit.md) — Full-repo reference census (`395` matching files classified into `347` `editable_active`, `26` `frozen_or_hash_locked`, `18` `internal_000_genesis_other`, `2` `generated_inventory_or_manifest`, `2` `excluded_education_9_out_of_scope`, `1` `internal_000_genesis_tests`), flagging the `16` high-priority Rust/Python/Lean/script callers to update before Chunk 5 cutover.
  6. [claim_ledger.md](claim_ledger.md) — Canonical 5-field claim record schema and reserved `GCA-C1-*`..`GCA-C8-*` bands (`0` premature `DERIVED` claims).
  7. `change_log.md` — This Chunk 0 log.
- **Note on Legacy Subtrees:** All pre-existing files under `atlas/papers/000_genesis/` (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, `code/`, `docs/`, `lean4/`, `README.md`, `.gitkeep`) were preserved unmodified in Chunks 0–6 and retired cleanly in the Cutover PR (`10f3346a48` blobs indexed in [docs/provenance_crosswalk.tsv](docs/provenance_crosswalk.tsv)).
- **Next Gate:** Review and merge Chunk 0 PR #1 to `main`, then branch `genesis-cosmos-atlas-chunk-1` off updated `origin/main` to begin Chunk 1 (`Ch01`–`Ch02` Lean + finite controls + Chapters 1–2 of `paper.md`).

---

## Claim Hygiene Summary

1. **What it supports:** Post-cutover steady-state package (`34` tracked files under `atlas/papers/000_genesis/`), `251` Lean 4 theorems (`0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`s on pinned `v4.33.0`), `48/48` 1-to-1 claim bindings, `18/18` Atlas unit tests, and retargeted external Rust/Lake/Python/Markdown callers.
2. **What it does not support:** Modifying any `34` `frozen_or_hash_locked` files, `education/9_*` paths, `dag/taxonomy/` (blocked upstream on `origin/main` by `OWE-18: DER-14801`), or discharging any `13` typed `.openObligation` frontier items.
3. **Narrowest defensible claim:** Cutover replaces legacy subtrees under `atlas/papers/000_genesis/` with the `34`-file steady-state package while preserving every legacy SHA-1 at `10f3346a48` and updating active callers.
4. **Next test needed:** Run `verify_lean4_atlas.py --also-v435`, `verify_atlas_bindings.py`, `unittest`, `verify_chunk0_custody.py --check-callers`, `education/` grammar checks, targeted `cargo test`/`build` + `check_grade_two_receiver`, and safety intersection checks before committing.
