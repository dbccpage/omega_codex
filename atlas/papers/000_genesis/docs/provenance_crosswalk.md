# Legacy Provenance Crosswalk — `atlas/papers/000_genesis/`

**AuthorityEffect:** None.
**Status:** Chunk 0 Custody Crosswalk (`0` files modified, `0` files deleted).
**Baseline Revision:** `origin/main` at `10f3346a48` (`10f3346a481c132021f9f1745357cba772fbfb43`).
**Pre-Move Historical Reference:** [`8fde2d2793a6e77f1d27480f93fa16d904efc966`](https://github.com/dbccpage/omega_codex/tree/8fde2d2793a6e77f1d27480f93fa16d904efc966/atlas/archive) (pre-PR-#1019 `atlas/archive/000_genesis/` snapshot referenced by legacy [README.md](../README.md)).

---

## 1. Custody Rule Across Chunks 0–5

- **Chunks 0–4:** All `2,537` existing tracked files under `atlas/papers/000_genesis/` stay intact in place so every source theorem, finite check, receipt, and historical prompt remains inspectable alongside the new unified artifacts (`paper.md`, `claim_ledger.md`, `lean4/`, `code/`).
- **Chunk 5 (Authorized Cutover Only):** After Chunks 0–4 are individually reviewed and merged to `main`, legacy subtrees (`000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, old `paper/`, superseded legacy `docs/` and `code/` files, and `.gitkeep`) are retired in one dedicated PR after retargeting editable active callers identified in [caller_impact_audit.md](caller_impact_audit.md). Every removed file remains cryptographically pinned by Git blob SHA-1 in [provenance_crosswalk.tsv](provenance_crosswalk.tsv) and reachable in Git history at commit `10f3346a48`.

---

## 2. Subtree-by-Subtree Disposition Summary (`2,537` Files)

| Legacy Subtree | File Count | Total Bytes | Disposition | Target Chunk | Target Home in Recomposed Atlas | Key Content & Preservation Notes |
| --- | ---: | ---: | --- | --- | --- | --- |
| `000_u0_eschaton/` | `156` | `1,150,906` | `RECOMPOSE_AND_RETIRE_CHUNK_5` | `Chunk 1` | `lean4/` + `code/` + `paper.md` Ch. 1 | Original prompts `1..33`, rehearsal protocols, `carrot/`, `decision_memory/`, `genesis/`, `participation/`, `upper_paleolithic_transition/`, `reviews/`. Note quiet `"I am"` stays unformalized prose context (`AuthorityEffect: None`). |
| `001_pregenesis_mssn/` | `71` | `785,204` | `RECOMPOSE_AND_RETIRE_CHUNK_5` | `Chunk 1-2` | `lean4/` + `code/` + `paper.md` Ch. 1-3 | Report fibers (`Paper.lean`), homology retraction/erasure, language non-isomorphism, `WordRecovery`, `axiom_report.txt` (`Classical.choice` explicitly audited). |
| `002_sn_mssn/` | `12` | `142,272` | `RECOMPOSE_AND_RETIRE_CHUNK_5` | `Chunk 2` | `lean4/` + `code/` + `paper.md` Ch. 3 | Stage presentations (`BasePresentation`, `old_image_base`, `.nonDescent`), demand accounting, typed recovery, `MSS-2 ≠ S(2)` distinction. |
| `003_u1_genesis/` | `255` | `3,106,498` | `RECOMPOSE_AND_RETIRE_CHUNK_5` | `Chunk 1-2` | `lean4/` + `code/` + `paper.md` Ch. 2-3 | `Derivation/Basic.lean` `(D, F, I, U, Q)` 5-field regime, cost-2 unary mark `(2,1)` minimum (`mu2_unique`), closure traps, `axiom_report.txt`. |
| `004_genesis_ongoing/` | `2,022` | `12,110,967` | `RECORD_SEED_DISPOSITION_AND_RETIRE_CHUNK_5` | `Chunk 2-3` | [refuted_and_open_register.md](refuted_and_open_register.md) + `paper.md` Ch. 3-5 | Repository copy of `H3V7N5QF` at pin `e38945d`: `1,779` archive-match rows, `123` pin-delta rows, `10` fully accounted seeds (`11–15`, `17–21`) and `15` partial seeds (`1–10`, `16`, `22–25`, `OWE-5000..5022` open). |
| `paper/` | `3` | `97,108` | `SUPERSEDE_AND_RETIRE_CHUNK_5` | `Chunk 5` | Top-level `paper.md`, `claim_ledger.md`, `change_log.md` | Existing `paper/paper.md`, `paper/paper_claim_ledger.md`, `paper/paper_change_log.md`; superseded on cutover while historical claim IDs `E-01..08`, `WDP-P000-*`, `WDP-P001-*`, `PGM-*`, `SN-*` remain mapped. |
| `code/` | `5` | `20,903` | `ABSORB_OR_REPLACE_IN_CODE` | `Chunk 1-5` | `code/` unified suite | Existing `code/replay.py` and `code/tests/` (`test_axiom_reports.py`, `test_eschaton.py`, `test_release_retirement.py`, `test_witness_tower.py`); legacy release-refusal test retired with legacy subtrees in Chunk 5. |
| `lean4/` | `4` | `3,713` | `RECOMPOSE_IN_LEAN4` | `Chunk 1-2` | `lean4/` unified spine | Existing `FiniteGenesis.lean`, `History.lean`, `ObservedPair.lean`, `Presentation.lean`; recomposed into unified `Ch01`–`Ch08` modules without broken `OmegaCodexEschaton` dead paths. |
| `docs/` | `7` | `150,765` | `AUDIT_ABSORB_OR_RETIRE_CHUNK_5` | `Chunk 5` | `docs/` consolidated appendices | Existing `corpus_integration_prompts.md`, `evidence_crosswalk.md`, `portable_keys.md`, `replay.md`, `sn_mssn_witness_tower.md`, `source_coverage.md`, `sources.md`; audited and consolidated in Chunk 5 (`sn_mssn_witness_tower.md` cross-domain GRH/MUB analogies explicitly scoped). |
| `README.md` | `1` | `3,727` | `REPLACE_CHUNK_5` | `Chunk 5` | Top-level `README.md` | Replaced on Chunk 5 cutover after legacy subtrees are retired. |
| `.gitkeep` | `1` | `0` | `RETIRE_CHUNK_5` | `Chunk 5` | Removed on cutover | Placeholder removed when steady-state files land. |
| **Total** | **`2,537`** | **`17,572,063`** | — | **Chunks 1–5** | `atlas/papers/000_genesis/` | Full per-file SHA-1 manifest in [provenance_crosswalk.tsv](provenance_crosswalk.tsv) (`2,537` data rows + header). |

---

## 3. Existing Top-Level Package Assets Inside `atlas/papers/000_genesis/`

The exact pre-Chunk-0 package files already under `code/`, `docs/`, `lean4/`, and `paper/` on `origin/main` (`10f3346a48`) are:

- **`code/` (`5` files):** `code/replay.py`, `code/tests/test_axiom_reports.py`, `code/tests/test_eschaton.py`, `code/tests/test_release_retirement.py`, `code/tests/test_witness_tower.py`.
- **`docs/` (`7` files):** `docs/corpus_integration_prompts.md`, `docs/evidence_crosswalk.md`, `docs/portable_keys.md`, `docs/replay.md`, `docs/sn_mssn_witness_tower.md`, `docs/source_coverage.md`, `docs/sources.md`.
- **`lean4/` (`4` files):** `lean4/FiniteGenesis.lean`, `lean4/History.lean`, `lean4/ObservedPair.lean`, `lean4/Presentation.lean`.
- **`paper/` (`3` files):** `paper/paper.md`, `paper/paper_change_log.md`, `paper/paper_claim_ledger.md`.

---

## 4. Baseline Verification vs. Current-Tree Preservation

Baseline accuracy and current-tree integrity are checked in two separate phases by [verify_chunk0_custody.py](../code/verify_chunk0_custody.py):

1. **Phase A — Pinned Baseline Verification (`10f3346a48`):** Compares [provenance_crosswalk.tsv](provenance_crosswalk.tsv) 1-to-1 against `git ls-tree -r -l 10f3346a48 -- atlas/papers/000_genesis/` (`2,537` rows) and compares [caller_impact_audit.tsv](caller_impact_audit.tsv) against `10f3346a48` `git grep` (`419` rows when `--check-callers` is passed).
2. **Phase B — Current-Tree Preservation (`HEAD` / working tree):** Verifies that all `2,537` baseline files still exist in the current working tree with identical Git blob SHA-1s (`0` baseline modifications, `0` deletions), that additive files under `atlas/papers/000_genesis/` match the declared Chunk 0/0.1 list, and that all Markdown deliverables pass hygiene/link/4-point checks.

## 5. Chunk 5 Cutover Checklist

1. Confirm PRs for Chunks 0, 1, 2, 3, and 4 are merged to `main` and every claim in `paper.md` traces 1-to-1 to [claim_ledger.md](../claim_ledger.md), `lean4/`, and `code/`.
2. Confirm [provenance_crosswalk.tsv](provenance_crosswalk.tsv) matches the final pre-cutover `git ls-tree -r -l` snapshot.
3. Update all editable active external callers listed in [caller_impact_audit.md](caller_impact_audit.md) (keeping frozen manifests, batch prompt receipts, and pinned snapshots untouched).
4. Delete `000_u0_eschaton/`, `001_pregenesis_mssn/`, `002_sn_mssn/`, `003_u1_genesis/`, `004_genesis_ongoing/`, `paper/`, `.gitkeep`, and superseded legacy `docs/`/`code/` files via explicit `git rm`.
5. Run the complete post-cutover Lean build (`leanprover/lean4:v4.33.0`, `-DwarningAsError=true`), 100% `#print axioms` scan, `code/` tests, `check_slices.py`, `test_verify.py`, and broken-link check.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Complete deterministic accounting of all `2,537` tracked files (`17,572,063` bytes across `11` top-level entries) currently under `atlas/papers/000_genesis/` on `origin/main` (`10f3346a48`), with each path mapped to its target recomposition chunk and SHA-1 blob in [provenance_crosswalk.tsv](provenance_crosswalk.tsv).
2. **What it does not support:** Retirement or deletion of any file in Chunk 0, semantic verification of individual `004_genesis_ongoing/` seeds, or active caller updates outside `atlas/papers/000_genesis/`.
3. **Narrowest defensible claim:** The crosswalk establishes a zero-loss, byte-pinned (`git_blob_sha1`) disposition ledger for every existing file in `atlas/papers/000_genesis/` prior to Chunks 1–5 recomposition.
4. **Next test needed:** Run `python -B atlas/papers/000_genesis/code/verify_chunk0_custody.py --check-callers` to verify `provenance_crosswalk.tsv` (`2,537` rows) against pinned `10f3346a48` and confirm zero baseline mutations on the current working tree until Chunk 5.
