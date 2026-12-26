# Aleph IR consolidation — census and verdicts (2026-12-25)

AuthorityEffect: None. Bounded first pass under Jeremy's 2026-12-25
commission (census every file in `omega_engine_one_aleph_ir/`, build
its main claims into Lean + Python + `paper.md` inside
`atlas/ANA-000-ONE-ALEPH`, move salvageable docs to
`ANA-000-ONE-ALEPH/docs`, delete the rest and the folder once
consolidated). Merge is Jeremy's; this PR does not merge.

## Base and collision state

- Base: main `72cce7d4` (live at pass start; folder tree verified
  byte-identical to the working copy by blob hash on
  `CLAIM_LEDGER.md`, `README.md`, `paper.md`, `paper_claim_ledger.md`).
- Open PRs at pass start: #1640 (ANA-000 `paper.md` — merged to main
  as `979253b4` during this pass; this section appends after its text
  and touches disjoint lines), #1642 (archive `.oe_legacy` deletions,
  no overlap), #1643 (`dag/documentation`, no overlap).
- The AlephIR silo chat's cleanup (#1638, merged) already renamed
  `src/aleph/ir` -> `src/alephir`, confirmed `fm/lean/AlephIR/` as the
  canonical Lean home (18 files, no Mathlib), and inventoried this
  folder in `CLEANUP_LEDGER_2026-12-25.md` (moved below). This pass
  builds on that state; no competing owner is created. Aleph stays
  independent of Mathlib; the canonical Projection Obstruction
  manuscript is untouched.

## Census (reconciled)

166 files: root 10, `aleph_ir/` 36, `bridge/` 1, `distinctions/` 27,
`docs/` 11, `llr/` 20, `pilot/` 8, `receipts/` 12, `tests/` 41.
By type: 93 `.py`, 34 `.md`, 23 `.json`, 9 `.txt`, 3 `.jsonl`,
3 `.tsv`, 1 `.gitattributes`. No LICENSE or credit/attribution file
exists in the folder (checked by name census); nothing was held on
that rule. (The silo ledger's count of 183 was taken at an earlier
base and included its own added ledger file and differing directory
accounting; the `git ls-files` census at this base is 166 and every
file appears exactly once in the table below.)

## Verdict summary

- DOC-MOVE x73: every non-Python file, moved byte-identically to
  `docs/aleph_ir_source/<relative path>` and deleted from the source
  folder in this PR. These are the folder's documents, claim and
  cleanup ledgers, decisions/test-plan/remediation records, research
  docs, LLR and pilot evidence, ball-demo receipts, CP fixtures and
  test fixtures data.
- RETAIN-PYTHON (residual Q1) x93: every `.py` file. The
  Python package is the executable evidence for the source claim
  ledger's IR-01..IR-19 claims; its internal references name the old
  folder, so it moves only with rewiring + full suite re-run (Q1).
  The source folder is therefore NOT deleted in this pass; deleting
  it now would break retained claims' evidence. This is the bounded
  landing the commission allows, with the residual queue below.
- DELETE-SLOP x0, DELETE-DUPLICATE x0: no file in the folder was
  found to be slop or a duplicate of a named canonical owner in this
  pass. The generated research merges in `docs/` are historical
  record (bannered as such by the silo pass) and move as documents,
  not as claim owners.

## Claims built in this pass

- AIR-X01 (paper.md): distinctions characterization — coarsest marked
  stable partition = no-word-distinguishes partition, quotient sound.
  Lean owner already canonical: `fm/lean/AlephIR/MarkedPartition.lean`
  (recompiled standalone, Lean 4.35.0, axioms subset of
  {propext, Quot.sound}). New Python exact check:
  `code/aleph_ir_distinctions_check.py`, 113,540 systems exhaustive.
  Ledger row AIR-C10.
- AIR-X02 (paper.md): refinement strict-pass bound |X| - b0, asserted
  across the same exhaustive run. Ledger row AIR-C11.
- IR-01..IR-19: dispositioned in paper.md as SOURCE_REPORTED (not
  promoted), with partial suite re-verification below. IR-16 remains
  supplied. None found refuted in this pass.

## Verification receipts (2026-12-25, working tree = main folder tree)

| Check | Result |
|---|---|
| `lean fm/lean/AlephIR/MarkedPartition.lean` (Lean 4.35.0, standalone) | exit 0; `#print axioms` for 7 theorems subset of {propext, Quot.sound}; no sorry/admit/axiom in source |
| `python3 code/aleph_ir_distinctions_check.py` | 113,540 systems, all assertions passed |
| `tests.test_verify_obstruction_refine` | 36 tests OK (138.8s) |
| `tests.test_aleph_ir_005` | 45 tests OK |
| core batch: llr combined/integration, finite_lift_obstruction, lift_forget, one, distinction_contract, component_boundary | 34 tests OK |
| `distinctions/cp3` `test_marked` | 20 tests OK |
| `distinctions/cp4` `test_adapter` | 4 tests OK |
| `distinctions/cp2` `test_cp2.py` (script) | 7,425 assertions, ALL_TESTS_PASSED, 654 systems |
| Moved-file integrity | destinations pushed byte-identical from the working tree whose folder blobs match main (spot-verified by blob hash; full set carried by the snapshot manifest) |

NOT_RUN (fenced): aggregate `lake build AlephIR`; the full 196-test
suite; strict pilot regression `run_regression.py --strict` (Q2);
corpus-scale inventory. CI is not claimed.

## Residual queue (precise)

- Q1: move the 93 retained `.py` files to
  `atlas/ANA-000-ONE-ALEPH/code/aleph_ir/` (package, `llr/`,
  `distinctions/`, `bridge/`, `tests/`, `ballc.py`), rewire internal
  path references from `omega_engine_one_aleph_ir` to the new home,
  re-run the full test suite + CP2/CP3/CP4 replays at the new paths,
  then delete `omega_engine_one_aleph_ir/` (which will then be
  empty). Folder deletion is authorized by Jeremy's commission once
  consolidation completes; it does not complete in this pass.
- Q2: strict pilot regression against the moved evidence TSVs now at
  `docs/aleph_ir_source/pilot/evidence/`.
- Q3: aggregate `lake build AlephIR aleph-demand-check` receipt.
- Note: retained Python modules reference evidence/receipt paths
  inside the old folder; the DOC-MOVE in this pass changes those
  paths, so Q1's rewiring must update data-path references to
  `docs/aleph_ir_source/` as well. Until Q1, run the suite from a
  checkout that also has this PR's moved docs restored, or accept
  the path breakage — recorded here, not hidden.

## Per-file verdict table

| Source file | Verdict | Destination |
|---|---|---|
| `omega_engine_one_aleph_ir/BENCHMARKS.jsonl` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/BENCHMARKS.jsonl` |
| `omega_engine_one_aleph_ir/CLAIM_LEDGER.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/CLAIM_LEDGER.md` |
| `omega_engine_one_aleph_ir/CLEANUP_LEDGER_2026-12-25.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/CLEANUP_LEDGER_2026-12-25.md` |
| `omega_engine_one_aleph_ir/DECISIONS.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/DECISIONS.md` |
| `omega_engine_one_aleph_ir/PR1274_EVALUATION.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/PR1274_EVALUATION.md` |
| `omega_engine_one_aleph_ir/README.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/README.md` |
| `omega_engine_one_aleph_ir/README_TRANSPORT_IR.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/README_TRANSPORT_IR.md` |
| `omega_engine_one_aleph_ir/REMEDIATION_LOG.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/REMEDIATION_LOG.md` |
| `omega_engine_one_aleph_ir/TEST_PLAN.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/TEST_PLAN.md` |
| `omega_engine_one_aleph_ir/aleph_ir/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/ball.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/compression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/conditions.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/converge.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/corpus.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/corpus_pipeline.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/declaration_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/declaration_search.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/detect.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/distinction_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/engine_client.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/evaluate.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/experiments.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/export_receipt.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/generalize.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/inventory.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/lift_forget.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/llr.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/omega_compress.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/one.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/one_build.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/one_codec.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/pg_dag_bridge.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/production.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/reconstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/refine.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/retrieval_eval.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/schemas.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/transport_ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/verify.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/aleph_ir/worker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/ballc.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/bridge/finite_lift_obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/CHECKPOINTS.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/CHECKPOINTS.md` |
| `omega_engine_one_aleph_ir/distinctions/CP1_REPORT.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/CP1_REPORT.md` |
| `omega_engine_one_aleph_ir/distinctions/README.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/README.md` |
| `omega_engine_one_aleph_ir/distinctions/counterexample.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp2/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/REPORT.md` |
| `omega_engine_one_aleph_ir/distinctions/cp2/SPEC.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/SPEC.md` |
| `omega_engine_one_aleph_ir/distinctions/cp2/checker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp2/fixtures/dts_len2.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/dts_len2.json` |
| `omega_engine_one_aleph_ir/distinctions/cp2/fixtures/dts_len2.receipt.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/dts_len2.receipt.json` |
| `omega_engine_one_aleph_ir/distinctions/cp2/fixtures/redundant.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/redundant.json` |
| `omega_engine_one_aleph_ir/distinctions/cp2/fixtures/redundant.receipt.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/redundant.receipt.json` |
| `omega_engine_one_aleph_ir/distinctions/cp2/quotient.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp2/schema_v1.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp2/schema_v1.json` |
| `omega_engine_one_aleph_ir/distinctions/cp2/test_cp2.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp3/HELDOUT.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp3/HELDOUT.md` |
| `omega_engine_one_aleph_ir/distinctions/cp3/PROOF.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp3/PROOF.md` |
| `omega_engine_one_aleph_ir/distinctions/cp3/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp3/REPORT.md` |
| `omega_engine_one_aleph_ir/distinctions/cp3/marked.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp3/regression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp3/test_marked.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp4/ONE_PAGE.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp4/ONE_PAGE.md` |
| `omega_engine_one_aleph_ir/distinctions/cp4/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/distinctions/cp4/REPORT.md` |
| `omega_engine_one_aleph_ir/distinctions/cp4/attacks.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp4/core.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp4/run.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp4/test_adapter.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/distinctions/cp4/transfer.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/docs/aleph_ir_004_compression_experiments.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/aleph_ir_004_compression_experiments.md` |
| `omega_engine_one_aleph_ir/docs/convergence.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/convergence.md` |
| `omega_engine_one_aleph_ir/docs/declaration_audit.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/declaration_audit.md` |
| `omega_engine_one_aleph_ir/docs/dual_vertical_implementation_plan.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/dual_vertical_implementation_plan.md` |
| `omega_engine_one_aleph_ir/docs/implementation_status.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/implementation_status.md` |
| `omega_engine_one_aleph_ir/docs/one.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/one.md` |
| `omega_engine_one_aleph_ir/docs/research_aleph_ir_006_mergedjson.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedjson.json` |
| `omega_engine_one_aleph_ir/docs/research_aleph_ir_006_mergedmarkdown.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedmarkdown.md` |
| `omega_engine_one_aleph_ir/docs/research_aleph_ir_006_mergedtext.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedtext.txt` |
| `omega_engine_one_aleph_ir/docs/research_aleph_ir_006_reconstruction_experiment_001.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_reconstruction_experiment_001.md` |
| `omega_engine_one_aleph_ir/docs/roadmap.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/docs/roadmap.md` |
| `omega_engine_one_aleph_ir/llr/CODEX_FOLLOWUP.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/CODEX_FOLLOWUP.md` |
| `omega_engine_one_aleph_ir/llr/README.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/README.md` |
| `omega_engine_one_aleph_ir/llr/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/llr/canonical_check.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/llr/canonical_counterexamples.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/canonical_counterexamples.json` |
| `omega_engine_one_aleph_ir/llr/compiler_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/llr/differential_check.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/llr/evidence/followup-differential.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/followup-differential.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/followup-import-audit.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/followup-import-audit.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/followup-lake-build.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/followup-lake-build.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/import-audit.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/import-audit.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/lake-build.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/lake-build.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/receipt.v1.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/receipt.v1.json` |
| `omega_engine_one_aleph_ir/llr/evidence/receipt.v2.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/receipt.v2.json` |
| `omega_engine_one_aleph_ir/llr/evidence/reference-sweep.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/reference-sweep.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/reproduced-draft-build.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/reproduced-draft-build.txt` |
| `omega_engine_one_aleph_ir/llr/evidence/superseded/README.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/superseded/README.md` |
| `omega_engine_one_aleph_ir/llr/evidence/superseded/llr-laws2-contains-sorryAx.txt` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/llr/evidence/superseded/llr-laws2-contains-sorryAx.txt` |
| `omega_engine_one_aleph_ir/llr/import_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/llr/reference_sweep.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/pilot/Aleph_IR_NF.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/Aleph_IR_NF.md` |
| `omega_engine_one_aleph_ir/pilot/CUSTODY.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/CUSTODY.md` |
| `omega_engine_one_aleph_ir/pilot/README.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/README.md` |
| `omega_engine_one_aleph_ir/pilot/evidence/.gitattributes` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/evidence/.gitattributes` |
| `omega_engine_one_aleph_ir/pilot/evidence/adjudicated.tsv` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/evidence/adjudicated.tsv` |
| `omega_engine_one_aleph_ir/pilot/evidence/laws.tsv` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/evidence/laws.tsv` |
| `omega_engine_one_aleph_ir/pilot/evidence/results.tsv` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/evidence/results.tsv` |
| `omega_engine_one_aleph_ir/pilot/sources.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/pilot/sources.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/00-workload.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/00-workload.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/01-candidates.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/01-candidates.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/02-generator.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/02-generator.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/03-substitutions.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/03-substitutions.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/04-cost.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/04-cost.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/ana_absorption_inventory.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/ana_absorption_inventory.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/checkpoint.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/checkpoint.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/convergence_v1.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/convergence_v1.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/cross_corpus_structural_compression.md` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/cross_corpus_structural_compression.md` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/experiments.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/experiments.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/fugu_ultra_exchange.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/fugu_ultra_exchange.json` |
| `omega_engine_one_aleph_ir/receipts/ball-demo/result.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/receipts/ball-demo/result.json` |
| `omega_engine_one_aleph_ir/tests/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/fixtures/dag_parity_sample.jsonl` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/tests/fixtures/dag_parity_sample.jsonl` |
| `omega_engine_one_aleph_ir/tests/fixtures/retrieval_query_set_v1.jsonl` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/tests/fixtures/retrieval_query_set_v1.jsonl` |
| `omega_engine_one_aleph_ir/tests/fixtures/toolchain_mismatch.record.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/tests/fixtures/toolchain_mismatch.record.json` |
| `omega_engine_one_aleph_ir/tests/pr1274_corpus_eval.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/reproduction_manifest.json` | DOC-MOVE | `atlas/ANA-000-ONE-ALEPH/docs/aleph_ir_source/tests/reproduction_manifest.json` |
| `omega_engine_one_aleph_ir/tests/run_regression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_aleph_ir_005.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_aleph_ir_006_custody.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_aleph_ir_v0.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_audit_recovery.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_ball_production.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_component_boundary.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_corpus.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_declaration_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_detect.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_distinction_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_dual_vertical_v1.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_evaluate_adversarial.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_finite_lift_obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_generalize_nested_binders.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_inventory_ir_index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_ir003_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_ir003_index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_ir003_inventory.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_lift_forget.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_llr_combined.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_llr_integration.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_one.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_production_defects.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_reconstruction_review.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_remediation_slice_a.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_remediation_slice_b.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_rust_engine_parity.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_schemas_e2e.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_slice_c_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_step1_defects.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_store_compat_and_recovery.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_transport_ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_verify_obstruction_refine.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine_one_aleph_ir/tests/test_worker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
