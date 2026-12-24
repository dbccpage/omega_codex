# Reference update receipt — 2026-12-24 (review repair same day)

Review repair (HOLD findings): historical execution records restored
byte-identical to base, SHA-256-bound receipts audited against
destination digests (36 files restored where the rewritten source
fails its recorded digest), directory-vote/ancestor rewrites
downgraded from "proof" to INFERRED classes with a mechanical
recount, count reconciled (3,766 reference-changed + 3 tooling =
3,769 applied; 3,754 landed + 15 oversized staged), and the tool
fixed so execution/evidence/verification/hash-bound files are never
rewritten. Full detail: `REFERENCE_REPAIR_AUDIT.md` beside this
receipt. This receipt describes the applied tree; the 15 oversized
files are not on the PR branch, so it does not certify the exact
landed tree. Merge order: #1584 merges before #1593; re-run the
deterministic tool after #1584 lands. Merge is Jeremy's.

Base: `2fea28bcf7033ee8da070fc86c1314f3aad1f132` (main at push; work began at `abd3e1832081ea790b022d5b080ca07a5a802384`, main moved via #1591 during branch creation, target trees unchanged between bases, pass 3 reconciled against the new main).
Scope: `atlas/documentation/claims_and_dag`, `atlas/documentation/anomalon_cosmos`, `dag`.
Tool: `update_references.py` beside this receipt (fixture: `test_fixture.sh`, PASS).
No claim statement, status, evidence class, or DAG node status was changed;
only proven-move reference tokens were replaced in place. Changed JSON files
were re-parsed: 1,500 changed `.json`, 0 invalid.

## What was rewritten

Pass 1 rewrote 104,032 reference occurrences; pass 2 (directory-vote
inference: >=3 exact renames under a prefix, >=90% agreement, target
exists — heuristic, not proof of the individual mapping) rewrote 235
more; pass 3 against new main rewrote 585 more. Verification dry-run
on the applied tree: 0 MOVED remaining. Evidence classes (recount in
the audit): EXACT_RENAME 85,912 individually witnessed by git
exact-rename history (`--find-renames=100%`, 534,839 rename records);
INFERRED_DIR_PREFIX_OR_VOTE 11,773; INFERRED_ANCESTOR_REBASE 7,163.
A basename match alone was never applied. `MOVED_UPDATED_GENERATED` rows are generated artifacts edited
directly because their generators could not run (below); their inputs in
these trees were updated in the same change so regeneration converges.

Changed files: 3,766 reference-changed + 3 new tooling files = 3,769 applied (247.4 MB on disk); 3,754 landed on the PR branch, 15 oversized staged.
Files over the 16 MiB connector snapshot bound, staged for local landing
(see below): `dag/taxonomy/file_estate.tsv` (31,982,231 B), `dag/derivation_dag.json` (16,932,692 B).

## Final classification (verification run, applied tree)

| tree | class | count |
|---|---|---:|
| atlas/documentation/anomalon_cosmos | EXTERNAL_UNCHECKED | 1 |
| atlas/documentation/anomalon_cosmos | HISTORICAL_RETAINED | 148 |
| atlas/documentation/anomalon_cosmos | RESOLVES | 570 |
| atlas/documentation/anomalon_cosmos | UNRESOLVABLE | 552 |
| atlas/documentation/claims_and_dag | BINARY_UNCHECKED | 3 |
| atlas/documentation/claims_and_dag | EXTERNAL_UNCHECKED | 2,714 |
| atlas/documentation/claims_and_dag | HISTORICAL_RETAINED | 32,052 |
| atlas/documentation/claims_and_dag | RESOLVES | 79,181 |
| atlas/documentation/claims_and_dag | UNRESOLVABLE | 22,830 |
| dag | BINARY_UNCHECKED | 18 |
| dag | EXTERNAL_UNCHECKED | 8,608 |
| dag | HISTORICAL_RETAINED | 156,908 |
| dag | RESOLVES | 535,453 |
| dag | UNREADABLE | 100 |
| dag | UNRESOLVABLE | 279,498 |

HISTORICAL_RETAINED covers provenance/changelog/receipt files, historical
columns, pinned-SHA URLs, legacy/dated snapshot directories, relocation
subject columns, and the SHA-256-bound TFQM integrated edition sections.
EXTERNAL_UNCHECKED URLs were not verified. BINARY_UNCHECKED / UNREADABLE
files were not parsed. Slash-less bare filenames outside markdown links
were not extracted.

## Generators and checkers

- `ops/dag_reports/build_atlas.py` (claims README regeneration command):
  not present in the repo at base. Fenced; generated claims artifacts were
  direct-edited as `MOVED_UPDATED_GENERATED`.
- `dag/taxonomy` catalogue generator (`anomalon/.../catalogue.py` in
  taxonomy README): path and file not present in the repo at base. Fenced;
  taxonomy tables direct-edited likewise. Non-path columns were not
  regenerated.
- `refresh_wall_atlas.py --help`: exit 0. Full regeneration not run: it
  needs the full tree plus Playwright/Chromium and Inkscape, and writes the
  wall atlas/ZIP; run it from a full checkout to refresh
  reconstruction artifacts.
- `dag/derivations/integration/tfqm/atlas_landing/verify.py`: baseline
  exit 1 (`missing transfer file: atlas/PROVENANCE.json`); after this
  change that reference resolves and it fails later, exit 1
  (`atlas/archive/classical_action_waves/classical_action_waves.md` via
  `archive_paths.txt`/`archive_editions.json` transfer contract). That
  contract repair is not a reference-token update and is left owed.
- `atlas/documentation/anomalon_cosmos/check_canonical_aleph_alignment.py`:
  could not run in the sparse clone (`repo root not found`, needs
  `fm/lean/Aleph.lean` in tree). Owed from a full checkout.
- `classify_ana_education.py`, `replay_report_need_obstruction.py`: not run;
  no reference defect in their inputs required regeneration.

## Unresolvable references (retained in place, not invented)

302,880 occurrences remain UNRESOLVABLE after both passes. Most-cited
missing targets:

- `atlas/archive/papers/core/majorana/the_majorana_problem.md` ×2,155
- `atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl` ×1,769
- `fm/lean/Studies/GenesisComputation.lean` ×1,554
- `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean` ×1,494
- `../finite_quantum_mechanics/claims/claim_ledger.yaml` ×1,147
- `../../code/rust/src/` ×1,101
- `code/rust/src/qm/campaigns/qc_self_obstruction.rs` ×1,034
- `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md` ×1,011
- `dag/derivation_dag_operads.binding.yaml` ×1,003
- `atlas/archive/papers/core/mub6/mub6_claim_ledger.md` ×942
- `lean4/DerivationSources/Integration/RecoveredSources/ExternalSources/Anomalon/Lean4/QuantumMechanics/DerivationDagQMClosure.lean` ×880
- `atlas/archive/papers/core/mub6/theory_of_finite_mub6.md` ×846
- `atlas/archive/papers/core/mub6/mub6.md` ×824
- `code/rust/src/wdp/genesis_tm.rs` ×822
- `code/rust/src/qm/dag_witnesses.rs` ×769
- `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md` ×746
- `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt` ×743
- `lean4/quantum_mechanics/DerivationDagQMClosure.lean` ×732
- `../../code/lean4/` ×725
- `atlas/archive/finite_quantum_mechanics` ×708
- `fm/lean/Studies/GenesisCompUniv.lean` ×687
- `atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md` ×684
- `fm/lean/ProofChecks/Reasoning/StreamingRecovery.lean` ×682
- `atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md` ×623
- `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt` ×606

Citing files with the most unresolvable references:

- `dag/taxonomy/file_estate.tsv` ×43,020
- `dag/derivations/tfqm/derivations/implementation/evidence/evidence_map.json` ×16,384
- `dag/derivation_dag.json` ×15,855
- `dag/derivations/integration/tfqm/atlas/derivation_dag.json` ×11,244
- `dag/derivations/tfqm/derivation_dag.json` ×11,244
- `dag/v2/indexes/source_graphs_tfqm.json` ×11,244
- `atlas/documentation/claims_and_dag/reconstruction_tfqm.tsv` ×10,861
- `dag/derivations/integration/source_relevance_audit_2026_11_09/libraries/ana_library.json` ×9,045
- `dag/taxonomy/estate_folders.tsv` ×6,667
- `dag/derivations/integration/source_relevance_audit_2026_11_09/libraries/duplicates.json` ×6,130
- `atlas/documentation/claims_and_dag/atlas_claim_map.yaml` ×4,822
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md` ×4,356
- `dag/derivations/tfqm/derivations/implementation/theory_of_finite_qm.jsonl` ×4,332
- `dag/derivations/tfqm/derivations/maintenance/source_consolidation/source_consolidation_manifest.json` ×4,243
- `dag/derivations/tfqm/derivations/evidence/contract_score_coverage_scope_audit.json` ×3,925

## Landing the remainder (connector limits)

Batches 2-35 landed 3,754 files on the PR branch. 15 oversized files
remain staged only: connector ceiling observed 4.35 MB pushed OK,
5,321,053 B returned HTTP 413, and no local git push route exists in
the repair environment (no credentials). Staged:
`dag/taxonomy/file_estate.tsv` (31,982,231 B),
`dag/derivation_dag.json` (16,932,692 B),
`atlas/documentation/claims_and_dag/atlas_claim_ledger.md`,
`atlas_claim_map.yaml`, `reconstruction_map.html`,
`reconstruction_tfqm.tsv` (5,321,053 B),
`dag/derivations/integration/CLAIM_LEDGER.md`,
`dag/derivations/integration/tfqm/atlas/derivation_dag.json`,
`dag/derivations/tfqm/derivation_dag.json`,
`dag/derivations/tfqm/derivations/implementation/evidence/evidence_map.json`,
`dag/taxonomy/subject_claims.tsv`, `dag/test_gap_catalog.json`,
`dag/test_gap_catalog.md`, `dag/tripartite_correspondence_audit.json`,
`dag/v2/indexes/source_graphs_tfqm.json`.
Generated artifacts among these and elsewhere in the change are
temporarily maintained snapshots until their generators are restored
or run; regeneration convergence is not demonstrated.

To land the remainder from a checkout of this branch, run the
deterministic tool and commit everything it changes:

```sh
python3 atlas/documentation/claims_and_dag/update_references.py --repo . --base 2fea28bcf7033ee8da070fc86c1314f3aad1f132 --apply --include-generated --allow-dirty --out /tmp/reference_update_out
git add atlas/documentation/claims_and_dag atlas/documentation/anomalon_cosmos dag
git commit -m "Reference update: remainder"
```

After #1584 merges, re-pin to the new main and re-run instead of
landing against the old base.
