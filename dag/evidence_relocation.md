# Evidence relocation map

## Lean sources and the numbered topics

The [Lean directory](../lean4/) contains the 663 Lean sources formerly under `dag/derivations/` at Omega revision `5644280510ac1d984746fdd5a947d2436e9efcb1`. Scoped projects retain distinct modules with the same name in [DerivationSources](../lean4/DerivationSources/). The [OWE-200 review](derivations/01_pregenesis/owe_200/) documents the byte-pinned review packets. Two identical copies reuse the registered `Owe200/ForkQuotient.lean` and `Owe3095/CalibratedChain.lean` files.

Four later Lean sources from main revision `1ec5acfacd0a67b880f4ed90804824a13fc00eae` bring the total to 667. The rational-gate audit and its [333-row input worksheet](../lean4/DerivationSources/Integration/Agent3GradeOneFixtures/WORKSHEET.tsv) retain their relative paths.

Run `python omega_engine_applications/omega_codex_apps/codex_search/atlas/verify_derivation_sources.py` at the repository root to compare the working sources with their original Git blobs and replay the 337 recovered-source SHA-256 entries. The external source map and paper inventory are read at their capture revision, `3445e56f`. The native DAG lists the active Lean receipts. Where the relocation table already binds an older registered receipt, its successor lives under `evidence/source_layout/`.

The LGGR custody checks recover the historical Rust implementations by restoring the original spelling of quoted Lean paths. The [paired test digests](../anomalon/omega_engine/operations/operations/cicd/receipts/derivation_source_layout/lggr_rust_inputs.tsv) identify the historical and current test programs wherever a custody manifest binds the test source itself. Their manifests retain the original hashes. The [native replay receipts](derivations/integration/verification/evidence/gated_execution_receipts/current/) record the enabled suites against their current inputs.

The [TFQM DAG](derivations/tfqm/) can also be replayed with its original relative paths. Run `git archive --output=tfqm-dag.zip 5644280510ac1d984746fdd5a947d2436e9efcb1:dag/derivations/tfqm` from the repository.

The [finite-QM core](derivations/10_finite_qm_core/) includes the intake dossiers and four source papers. [WDP](derivations/06_wdp/) includes its presentation evidence. The [architecture review](derivations/architecture_review/README.md) records which material supports a DAG checkpoint or clock obligation and links to the original integration reviews.

## Numbered folders and replay evidence

The active L1-to-L2, finite-QM structure, Majorana, and computation derivations live under
`08_l1_to_l2`, `16_finite_qm_structure`, `28_majorana`, and `29_computation`.
The [path table](derivation_layout.tsv) maps names from Omega revision
`714354738eb95173dda0672fcc150c34e061dfdf` to the current files and records their original Git blob IDs.
The [path table](derivation_layout.tsv) gives the destination for each retired path on this branch. The [file index](../atlas/documentation/claims_and_dag/derivation_files.html) is tied to its published revision. To generate the index and offline ZIP for the checked-out revision, run `python -B omega_engine_applications/omega_codex_apps/codex_search/atlas/refresh_wall_atlas.py --revision HEAD --zip omega-codex-wall-atlas.zip`.

The 43 Majorana entries with identical content share a current path. In four other Majorana entries the
two versions differ. One finite-QM pair differs in its line endings. For each of those five pairs, the table
locates the original bytes in the [pinned TFQM tree](derivations/tfqm/) and the active edition lives in the
numbered folder. Run transcripts, source editions, manifests, and program fixtures can require
distinct physical names even when they have the same Git blob. Expand a file in the index to see those names.

Derivation Markdown lives in its topic or named dossier. Native receipts and run outputs are grouped in
the owning topic's or dossier's `evidence/` folder. Five interdependent F2 replay packages retain the paths in their original receipts. Their readers resolve relocated Lean inputs through the path table. These are `f2_interval_domain`, `f2_fundamental_calculus`, `f2_dyadic_schedules`,
`f2_minimum_polynomial`, and `f2_score_bounds`. Six targets of links inside byte-pinned research documents also retain their original paths, so their links open in a checkout. Source archives and recorded package structures keep
their original relative paths. The file index includes the contents of all of these folders.

The [live receipt table](derivations/FILE_RECEIPTS.tsv) checks paths and LF-normalized SHA-256.
At the starting revision, 5,023 tracked files had no row and 63 included rows had a different digest.
New inventory entries record a file hash only. Where a prior digest changed, its original review can
be read at the revision and path named in the finding. The [file TSV](../atlas/documentation/claims_and_dag/derivation_files.tsv)
also records byte-exact Git blob IDs, modes, current aliases, earlier names, and explicit native DAG artifact owners.


## Root documentation directory retired

The remaining 256 files from the root documentation directory have moved into the derivation tree. The active DAG and claim ledger link to the new locations. The original directory and historical path strings remain identifiable in Git history and in the receipt relocation map.

- [Foundation notes and research map](derivations/01_pregenesis/foundation_notes_research_map.md)
- [Codex spine and reading sequence](derivations/08_spine/codex_spine.md)
- [Witnessed Difference notes](derivations/06_wdp/notes/)
- [Finite-to-continuum study](derivations/08_finite_to_continuum/ftc_finite_to_continuum.md)
- [Cross-incidence identity](derivations/09_information/incidence_identity.md)
- [Historical architecture and review evidence](derivations/architecture_review/)
- [Shared verification registry and receipts](derivations/integration/verification/)

The inventory and planning notes below describe the earlier consolidation. The shared verifier still reads the gated receipts as a unit from their new directory. Historical receipts keep their original byte bindings and recorded paths.

The M1 audit validates all 58 historical digests against the Git blobs at
`87d5cd2a9510235793ad9b21ff037ab2d763bd36`. It also compares the relocated receipt
with that commit's receipt and checks the relocated source notes at their
current paths. The live DAG check follows [DER-9140](../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9140)
through its Lean receipt and Rust check. The clock-comparison note and Rust
receipt retain their recorded LF bytes on checkout.
Replaying M1 requires the pinned snapshot in local Git history.

The [inventory](evidence_relocation_inventory.tsv) classifies all 1,929 tracked files under `docs/`, `research/`, and `audit/` in the Atlas consolidation worktree based on `e7aef57f`. Each row gives the explicit DAG owners, proposed destination where one was identified, and observed consumers.

| Directory | Moved | Destination review | Shared evidence | Owner review | Path or evidence review | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `docs/` | 323 | 5 | 5 | 4 | 181 | 518 |
| `research/` | 514 | 0 | 0 | 422 | 452 | 1,388 |
| `audit/` | 21 | 0 | 0 | 0 | 2 | 23 |

Ownership comes from exact paths in DAG artifacts and module receipt registration. The consumer columns come from literal path searches and relative Markdown links in tracked text outside the frozen Atlas archive, plus the three active Atlas files. They include both runtime dependencies and prose mentions. Directory constants, computed paths, external links, and content inside binary files can escape this scan. An empty column does not establish that a move is safe.

## Completed prose moves

The seven single-owner prose notes now live at their derivation destinations in the inventory. The DER-83 and DER-85 notes retain their place in the One Way of Seeing reading sequence through updated links. The Lean receipts remain at their registered paths.

For DER-345 and DER-346, the DAG identifies the owners of `docs/wdp_path_sum_extensions.md` and `docs/incidence_budgets.md`, respectively. Confirm a destination for each alongside its derivation before changing the paths.

## Shared and path-sensitive evidence

| Source | Derivation or destination | What must be checked |
| --- | --- | --- |
| Active Lean receipts | Relocated beside the associated derivations. Modules shared across stages, and modules without a mapped derivation page, use [shared Lean receipts](derivations/integration/evidence/lean_receipts/). | The module registry and DAG paths point to the relocated receipts. The [path map](derivations/lean_receipt_relocations.json) lets gated execution verify historical receipt paths at the recorded commit and the identical bytes at the new path. |
| `docs/gated_execution_receipts/` | The nodes named in each receipt | The Rust gate reads the directory as a unit. Keep it in place until the reader, writer, and tests support the proposed layout. Preserve the bytes and the Git commits and files each receipt binds. |
| Receipt history directories under `docs/` | Historical receipt custody | Review each historical manifest and pinned path before moving the collection. The original records remain evidence for the revision at which they were written. |
| `research/route/` | Shared by DER-31, DER-32 and DER-33. Moved as one package to [06_wdp/route](derivations/06_wdp/route/README.md). | All seven original files match their prior Git blobs. The Rust checker reads the relocated source-custody manifest. The package index links to the current Lean receipt and explains how to read the historical reports at their recorded paths. |
| `research/integration/legacy_2026-11-09/` | Cross-derivation integration evidence. Moved as one package to [the integration archive](derivations/integration/README.md). | All 132 original files retain their committed bytes. The Rust registry builder checks the relocated unit manifests and reproduces the existing registry. |
| `research/recovered_sources/` | Shared provenance. Moved as one package to [the recovered-source archive](derivations/integration/recovered_sources/README.md). | All 375 files retain their Git blobs. The original manifests retain their recorded paths and hashes. See the [path mapping](derivations/integration/README.md#recovered-sources) for checking those records after the move. |
| `audit/2026-11-05_minimal_chain/` | DER-19 records the audit. Its files are referenced by 38 DAG nodes. Moved as one package to [dag/derivations/01_pregenesis/der_19/evidence/minimal_chain](derivations/01_pregenesis/der_19/evidence/minimal_chain/0_README.md). | All 21 package files match their prior Git blobs. Live DAG artifacts, catalogs, and education links point to the new path. Pinned source URLs and historical integration records retain their original references. DER-20 is a separate audit with its own frozen inventory. |

## Acceptance for a move

1. Verify the destination and all consumers of the old file and its containing directory. Preserve relative paths inside frozen packages or document how to replay them at their original revision.
2. Move the file or package, update live links and registrations, and compare the evidence bytes before and after. Apply the existing byte-preservation attributes to the new path where required.
3. Check local links, validate the DAG, run `atlas_receipts --check`, and run the affected receipt or registry check. A prose move needs only the applicable link and graph checks.

All three source directories still contain evidence that needs this work before they can be emptied.
