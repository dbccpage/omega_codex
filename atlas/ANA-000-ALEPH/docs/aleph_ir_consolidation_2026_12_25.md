# Aleph IR consolidation — census and verdicts (2026-12-25)

AuthorityEffect: None. Bounded first pass under Jeremy's 2026-12-25
commission (census every file in `omega_engine/alephir/`, build
its main claims into Lean + Python + `paper.md` inside
`atlas/ANA-000-ALEPH`, move salvageable docs to
`ANA-000-ALEPH/docs`, delete the rest and the folder once
consolidated). Merge is Jeremy's; this PR does not merge.

## Base and collision state

- Base: main `72cce7d4` (live at pass start; folder tree verified
  byte-identical to the working copy by blob hash on
  `claim_ledger.md`, `README.md`, `paper.md`, `paper_claim_ledger.md`).
- Open PRs at pass start: #1640 (ANA-000 `paper.md` — merged to main
  as `979253b4` during this pass; this section appends after its text
  and touches disjoint lines), #1642 (archive `.oe_legacy` deletions,
  no overlap), #1643 (`dag/documentation`, no overlap).
- The AlephIR silo chat's cleanup (#1638, merged) already renamed
  `src/aleph/ir` -> `src/alephir`, confirmed `fm/lean/AlephIR/` as the
  canonical Lean home (18 files, no Mathlib), and inventoried this
  folder in `cleanup_ledger_2026_12_25.md` (moved below). This pass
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
  `code/aleph_ir_distinctions_check.py` (historical path, retired/not in current tree), 113,540 systems exhaustive.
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
| `python3 code/aleph_ir_distinctions_check.py` | 113,540 systems, all assertions passed *(historical path, retired/not in current tree)* |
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

- Q1 (historical 2026-12-25 proposal, superseded 2026-12-27): proposed moving the 93 retained `.py` files to
  `atlas/ANA-000-ALEPH/code/aleph_ir/` (historical proposed path, retired 2026-12-27; `omega_engine/alephir/` remains the active Python package and production Rust ports live in `src/alephir/`).
- Q2: strict pilot regression against the moved evidence TSVs now at
  `docs/aleph_ir_source/pilot/evidence/`.
- Q3 (discharged 2026-12-27): `lake --dir fm/lean build AlephCore aleph-lean-check AlephIR` exits `0` (`122` jobs).
- Note: retained Python modules reference evidence/receipt paths
  inside the old folder; the DOC-MOVE in this pass changes those
  paths, so Q1's rewiring must update data-path references to
  `docs/aleph_ir_source/` as well. Until Q1, run the suite from a
  checkout that also has this PR's moved docs restored, or accept
  the path breakage — recorded here, not hidden.

## Per-file verdict table

| Source file | Verdict | Destination |
|---|---|---|
| `omega_engine/alephir/benchmarks.jsonl` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/benchmarks.jsonl` |
| `omega_engine/alephir/claim_ledger.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/claim_ledger.md` |
| `omega_engine/alephir/cleanup_ledger_2026_12_25.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/cleanup_ledger_2026_12_25.md` |
| `omega_engine/alephir/decisions.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/decisions.md` |
| `omega_engine/alephir/pr1274_evaluation.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pr1274_evaluation.md` |
| `omega_engine/alephir/README.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/README.md` |
| `omega_engine/alephir/readme_transport_ir.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/readme_transport_ir.md` |
| `omega_engine/alephir/remediation_log.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/remediation_log.md` |
| `omega_engine/alephir/test_plan.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/test_plan.md` |
| `omega_engine/alephir/aleph_ir/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/ball.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/component_boundary.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/compression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/conditions.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/converge.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/corpus.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/corpus_pipeline.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/declaration_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/declaration_search.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/detect.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/distinction_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/engine_client.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/evaluate.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/experiments.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/export_receipt.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/generalize.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/inventory.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/lift_forget.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/llr.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/omega_compress.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/one.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/one_build.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/one_codec.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/pg_dag_bridge.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/production.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/reconstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/refine.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/retrieval_eval.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/schemas.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/transport_ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/verify.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/aleph_ir/worker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/ballc.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/bridge/finite_lift_obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/checkpoints.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/checkpoints.md` |
| `omega_engine/alephir/distinctions/cp1_report.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp1_report.md` |
| `omega_engine/alephir/distinctions/README.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/README.md` |
| `omega_engine/alephir/distinctions/counterexample.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp2/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/REPORT.md` |
| `omega_engine/alephir/distinctions/cp2/spec.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/spec.md` |
| `omega_engine/alephir/distinctions/cp2/checker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp2/fixtures/dts_len2.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/dts_len2.json` |
| `omega_engine/alephir/distinctions/cp2/fixtures/dts_len2.receipt.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/dts_len2.receipt.json` |
| `omega_engine/alephir/distinctions/cp2/fixtures/redundant.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/redundant.json` |
| `omega_engine/alephir/distinctions/cp2/fixtures/redundant.receipt.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/fixtures/redundant.receipt.json` |
| `omega_engine/alephir/distinctions/cp2/quotient.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp2/schema_v1.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp2/schema_v1.json` |
| `omega_engine/alephir/distinctions/cp2/test_cp2.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp3/heldout.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp3/heldout.md` |
| `omega_engine/alephir/distinctions/cp3/proof.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp3/proof.md` |
| `omega_engine/alephir/distinctions/cp3/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp3/REPORT.md` |
| `omega_engine/alephir/distinctions/cp3/marked.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp3/regression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp3/test_marked.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp4/SUMMARY_PAGE.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp4/SUMMARY_PAGE.md` |
| `omega_engine/alephir/distinctions/cp4/REPORT.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/distinctions/cp4/REPORT.md` |
| `omega_engine/alephir/distinctions/cp4/attacks.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp4/core.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp4/run.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp4/test_adapter.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/distinctions/cp4/transfer.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/docs/aleph_ir_004_compression_experiments.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/aleph_ir_004_compression_experiments.md` |
| `omega_engine/alephir/docs/convergence.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/convergence.md` |
| `omega_engine/alephir/docs/declaration_audit.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/declaration_audit.md` |
| `omega_engine/alephir/docs/dual_vertical_implementation_plan.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/dual_vertical_implementation_plan.md` |
| `omega_engine/alephir/docs/implementation_status.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/implementation_status.md` |
| `omega_engine/alephir/docs/expr_dag.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/expr_dag.md` |
| `omega_engine/alephir/docs/research_aleph_ir_006_mergedjson.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedjson.json` |
| `omega_engine/alephir/docs/research_aleph_ir_006_mergedmarkdown.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedmarkdown.md` |
| `omega_engine/alephir/docs/research_aleph_ir_006_mergedtext.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_mergedtext.txt` |
| `omega_engine/alephir/docs/research_aleph_ir_006_reconstruction_experiment_001.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/research_aleph_ir_006_reconstruction_experiment_001.md` |
| `omega_engine/alephir/docs/roadmap.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/docs/roadmap.md` |
| `omega_engine/alephir/llr/codex_followup.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/codex_followup.md` |
| `omega_engine/alephir/llr/README.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/README.md` |
| `omega_engine/alephir/llr/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/llr/canonical_check.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/llr/canonical_counterexamples.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/canonical_counterexamples.json` |
| `omega_engine/alephir/llr/compiler_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/llr/differential_check.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/llr/evidence/followup_differential.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/followup_differential.txt` |
| `omega_engine/alephir/llr/evidence/followup_import_audit.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/followup_import_audit.txt` |
| `omega_engine/alephir/llr/evidence/followup_lake_build.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/followup_lake_build.txt` |
| `omega_engine/alephir/llr/evidence/import_audit.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/import_audit.txt` |
| `omega_engine/alephir/llr/evidence/lake_build.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/lake_build.txt` |
| `omega_engine/alephir/llr/evidence/receipt.v1.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/receipt.v1.json` |
| `omega_engine/alephir/llr/evidence/receipt.v2.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/receipt.v2.json` |
| `omega_engine/alephir/llr/evidence/reference_sweep.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/reference_sweep.txt` |
| `omega_engine/alephir/llr/evidence/reproduced_draft_build.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/reproduced_draft_build.txt` |
| `omega_engine/alephir/llr/evidence/superseded/README.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/superseded/README.md` |
| `omega_engine/alephir/llr/evidence/superseded/llr_laws2_contains_sorry_ax.txt` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/llr/evidence/superseded/llr_laws2_contains_sorry_ax.txt` |
| `omega_engine/alephir/llr/import_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/llr/reference_sweep.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/pilot/Aleph_IR_NF.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/Aleph_IR_NF.md` |
| `omega_engine/alephir/pilot/CUSTODY.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/CUSTODY.md` |
| `omega_engine/alephir/pilot/README.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/README.md` |
| `omega_engine/alephir/pilot/evidence/.gitattributes` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/evidence/.gitattributes` |
| `omega_engine/alephir/pilot/evidence/adjudicated.tsv` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/evidence/adjudicated.tsv` |
| `omega_engine/alephir/pilot/evidence/laws.tsv` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/evidence/laws.tsv` |
| `omega_engine/alephir/pilot/evidence/results.tsv` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/evidence/results.tsv` |
| `omega_engine/alephir/pilot/sources.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/pilot/sources.json` |
| `omega_engine/alephir/receipts/ball-demo/00_workload.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/00_workload.json` |
| `omega_engine/alephir/receipts/ball-demo/01_candidates.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/01_candidates.json` |
| `omega_engine/alephir/receipts/ball-demo/02_generator.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/02_generator.json` |
| `omega_engine/alephir/receipts/ball-demo/03_substitutions.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/03_substitutions.json` |
| `omega_engine/alephir/receipts/ball-demo/04_cost.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/04_cost.json` |
| `omega_engine/alephir/receipts/ball-demo/ana_absorption_inventory.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/ana_absorption_inventory.json` |
| `omega_engine/alephir/receipts/ball-demo/checkpoint.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/checkpoint.json` |
| `omega_engine/alephir/receipts/ball-demo/convergence_v1.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/convergence_v1.json` |
| `omega_engine/alephir/receipts/ball-demo/cross_corpus_structural_compression.md` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/cross_corpus_structural_compression.md` |
| `omega_engine/alephir/receipts/ball-demo/experiments.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/experiments.json` |
| `omega_engine/alephir/receipts/ball-demo/fugu_ultra_exchange.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/fugu_ultra_exchange.json` |
| `omega_engine/alephir/receipts/ball-demo/result.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/receipts/ball-demo/result.json` |
| `omega_engine/alephir/tests/__init__.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/fixtures/dag_parity_sample.jsonl` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/tests/fixtures/dag_parity_sample.jsonl` |
| `omega_engine/alephir/tests/fixtures/retrieval_query_set_v1.jsonl` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/tests/fixtures/retrieval_query_set_v1.jsonl` |
| `omega_engine/alephir/tests/fixtures/toolchain_mismatch.record.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/tests/fixtures/toolchain_mismatch.record.json` |
| `omega_engine/alephir/tests/pr1274_corpus_eval.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/reproduction_manifest.json` | DOC-MOVE | `atlas/ANA-000-ALEPH/docs/aleph_ir_source/tests/reproduction_manifest.json` |
| `omega_engine/alephir/tests/run_regression.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_aleph_ir_005.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_aleph_ir_006_custody.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_aleph_ir_v0.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_audit_recovery.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_ball_production.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_component_boundary.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_corpus.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_declaration_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_detect.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_distinction_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_dual_vertical_v1.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_evaluate_adversarial.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_finite_lift_obstruction.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_generalize_nested_binders.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_inventory_ir_index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_ir003_contract.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_ir003_index.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_ir003_inventory.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_lift_forget.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_llr_combined.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_llr_integration.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_one.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_production_defects.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_reconstruction_review.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_remediation_slice_a.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_remediation_slice_b.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_rust_engine_parity.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_schemas_e2e.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_slice_c_audit.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_step1_defects.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_store_compat_and_recovery.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_transport_ir.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_verify_obstruction_refine.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
| `omega_engine/alephir/tests/test_worker.py` | RETAIN-PYTHON (residual Q1) | `— (stays at source path this pass)` |
