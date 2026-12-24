# Omega Codex Atlas

The [Lean source ownership register](../fm/lean/SourceTaxonomy.md) links the Lean source editions to this Atlas, the native DAG and the imported TFQM stages.

Open the [wall overview](reconstruction_wall.svg), the [interactive reconstruction](reconstruction_map.html), or the [searchable DAG files](derivation_files.html). The [file table](derivation_files.tsv) includes earlier paths and byte-identical copies.

On the Floor, [DER-9167 · An edge without nodes](reconstruction_map.html#DER-9167) compares two disjoint strokes with two that share one end. The [derivation and Lean receipt](../dag/derivations/owe_05_occurrence_license/edge_without_nodes/README.md) give the terms for each comparison.

To rebuild this edition and its offline ZIP from the repository root, run
`python3 -B omega_engine_applications/omega_codex_apps/codex_search/atlas/refresh_wall_atlas.py --zip omega-codex-wall-atlas.zip`.
Use `--revision COMMIT` to select another committed DAG edition. The build uses Python, Git, Playwright with Chromium, and Inkscape.

The [Genesis archive (ANA-003-GEN)](papers/000_anomalon_cosmos/ANA-003-GEN/README.md) holds the Genesis monograph with its Pre-Genesis and S(n) sources. The education strands are [Pre-Genesis](papers/000_anomalon_cosmos/ANA-000-PREGEN/education/README.md), [S(n)](papers/000_anomalon_cosmos/ANA-001-SN/education/README.md), and [MSS-N](papers/000_anomalon_cosmos/ANA-002-MSSN/education/README.md).

The [cognitive warfare and limits of knowing archive](../papers/000_anomalon_cosmos/ANA-006-COGOPS/README.md) holds the paper library and its source editions. The [Local Green, Global Red archive](../papers/000_anomalon_cosmos/ANA-005-LGGR/) contains volumes I through VIII.

The [quantum mechanics and gravity archive](papers/006_quantum_mechanics_and_gravity/README.md) holds general relativity, the records on quantum waves computed exactly from classical action, the Majorana problem, and the meron, Hubbard and fermion sign-problem records. The [computation and information archive](papers/007_computation_and_information/README.md) holds the [From U0 to computation archive](papers/007_computation_and_information/000_from_u0_to_computation/README.md) and indexes the computation and information spine. The [proposal fidelity protocol archive](papers/000_anomalon_cosmos/ANA-050-PFP/README.md) is the reading home for the deposited PFP research; the deposit stays in `experiments/pfp/`.

The integrated [TFQM book](atlas.md#tfqm-edition), [ledger](atlas_claim_ledger.md#tfqm-edition), and [change log](atlas_change_log.md#tfqm-edition) keep the landed text. The archive copies under `archive/tfqm/` are removed.

Run the transfer verifier from the Omega Codex root to check the landing and all 105 Born-readout claim links.

```sh
python -B dag/derivations/integration/tfqm/atlas_landing/verify.py
```

The regeneration command in the navigator below runs from the root of the [pinned TFQM checkout](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a). The Born-readout companion links to Omega’s claim records. Its [original TFQM edition](archive/finite_carriers_to_born/references.tfqm-source.md) is available for provenance.

<!-- TFQM integrated edition begins -->
<a id="tfqm-edition"></a>
# atlas

AuthorityEffect: None.

## Consolidated Atlas, 2026-11-15

Top-level atlas triad unifying [`dag/derivation_dag.json`](../dag/derivations/tfqm/derivation_dag.json) (`1,026` nodes, `1,034` routes, `1,078` `TFQ-*` records across `36` stages) and [`atlas/archive/finite_quantum_mechanics/claims/`](archive/finite_quantum_mechanics/claims/claim_ledger.yaml) (`834` source claims, `131` application claims, `FQM-DAG1`, `FQM-CARRIER-CONTRACT-V2`, `42` gaps, `17` discharged, `13` `ATLAS-REV-*` findings):

- [`atlas.md`](atlas.md#tfqm-edition) — 14-chapter monograph and DAG index (`#dag-index`)
- [`atlas_claim_ledger.md`](atlas_claim_ledger.md#tfqm-edition) — complete Part I DAG claim ledger and Part II FQM reconciliation
- [`atlas_change_log.md`](atlas_change_log.md#tfqm-edition) — inventory, corpus boundaries, and PDF/Zenodo provenance log

Regenerate or check via `python -I -X utf8 ops/dag_reports/build_atlas.py --write` / `--check`.

## Where the folders are

On 2026-11-16 every study folder (`classical_action_waves`, `everett_mw`, `finite_carriers_to_born`, `finite_dynamics_and_action`, `finite_quantum_mechanics`) was moved into [`papers/`](papers) with the former `papers/` and `education/` trees. The move changed paths only; the paths named below without `archive/` are relative to `atlas/papers/`.

## What this is

The original import copied seven paper folders from a private research repository. Its manifest records 5,613 files, including 323 files with recorded edits on 2026-10-26, when links into that repository were removed and paths were updated to the renamed folders (six of them were also changed by the certifi bump in #450). Those files are marked `edited_after_copy` in `PROVENANCE.json`, which also keeps their original sha256. On 2026-10-26 the folders were renamed to descriptive names under `atlas/` (the old-to-new map is `destination_renames` in `PROVENANCE.json`):

- `finite_obstruction_calculus/genesis` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))
- `finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))
- `finite_obstruction_calculus/witnessed_difference_programme` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))
- `finite_obstruction_calculus/genesis_ongoing` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))
- `finite_obstruction_calculus/local_green_global_red` (removed 2026-11-06; the series now lives in [local_green_global_red_lggr](https://github.com/dbccpage/local_green_global_red_lggr))
- `finite_obstruction_calculus/symmetric_groups_and_minimal_symbol_systems` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))
- `projection_obstruction` (migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex))

The remaining folders in this repository (`everett_mw`, `finite_quantum_mechanics`, and `general_relativity`) hold study notes, Lean 4 sources, and the Python, Rust, JSON and YAML files cited by the DAG; `finite_to_continuum` and `computation_complexity_pvnp` were also migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex).

## Classical action and quantum waves, 2026-11-12

[`classical_action_waves`](papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action) is not a copied source. It holds a draft paper written here, [what classical action gives exactly](papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/classical_action_waves.md), a draft [note to the authors](papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/note_to_the_authors.md) of the paper it studies, our own version of the same paper, [quantum waves from classical action](papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/quantum_waves_from_classical_action.md), which ends with where it advances the studied paper and where it does not, and a [companion page](papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action/references.md) that links every claim to its record, its Lean statement and its code. The paper and the note name no file; the companion names them all. These pages are outside the import manifest and change no status.

## Finite dynamics and action, 2026-11-16

[`finite_dynamics_and_action`](archive/finite_dynamics_and_action) is not a copied source. It holds a draft paper written here, [finite dynamics and action](archive/finite_dynamics_and_action/finite_dynamics_and_action.md), which states what the 70 nodes of the `FINITE_QM_DYNAMICS` and `CONTINUUM_INTERFACE` stages support about path sums, unitary steps and classical action waves, and a [companion page](archive/finite_dynamics_and_action/references.tfqm-source.md) that links every claim to its record, its Lean statement and its code. The paper names no file; the companion names them all. These pages are outside the import manifest and change no status.

## Finite carriers to Born readout, 2026-11-16

[`finite_carriers_to_born`](archive/finite_carriers_to_born) is not a copied source. It holds a draft paper written here, [finite carriers to Born readout](archive/finite_carriers_to_born/finite_carriers_to_born.md), covering the 105 records of the `L1_EMERGENCE`, `L1_TO_L2`, `FINITE_QM_CORE` and `FINITE_HILBERT` stages: ℓ¹ emergence, the conditional ℓ¹ to ℓ² lift and its imports, Born readout, Gleason on finite rays, contextuality and Bell-type bounds. Its [companion page](archive/finite_carriers_to_born/references.md) links every record to its ledger entry and Lean declarations. The paper names no file. These pages are outside the import manifest and change no status.

## The fermion sign on finite graphs, 2026-11-17

The [fermion sign on finite graphs](papers/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/paper.md#part-iii-the-fermion-sign-on-finite-graphs) covers the 41 records of the `FERMION_SIGN` stage, including diagonal sign gauges, cancellation by pairing, and Hubbard determinant sectors. The [meron benchmark](papers/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/paper.md#part-vi-meron-cluster-benchmark), [Hubbard controls](papers/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/paper.md#part-vii-fermi-hubbard-sign-boundaries), and [fermion-sign claim ledger](papers/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/paper_claim_ledger.md) are collected in archive band 006. The [companion references](papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/references.md) identify the Lean statements and Rust controls.

## QM and computation consolidation, 2026-11-05

The former `foundations/` and `core/` contents now live under the corresponding
numbered stages in [`dag/derivations`](../dag/derivations/tfqm/derivations). Start with the
[combined reading path](../dag/derivations/tfqm/derivations/first_mark_to_quantum_gravity.md)
and [file crosswalk](../dag/derivations/tfqm/derivations/maintenance/source_consolidation/source_crosswalk.md).
The computation and complexity sources were consolidated under `atlas/computation_complexity_pvnp/` and migrated to [`omega_codex`](https://github.com/dbccpage/omega_codex).
The import counts and prior byte audit below describe their historical
snapshots, before this further consolidation; the new manifest records this move.

## Restored source files, folded in 2026-11-06

A later import restored 109 individually cited files (and their contract companions) under a separate
`sources/atlas/papers/` tree. On 2026-11-06 that tree was folded in here: each file moved, byte for byte, into its
paper folder (`fermion_sign_problem`, `finite_quantum_mechanics`, `finite_to_continuum`, `general_relativity`,
`majorana`, `mub6`, `quantum_foundations`, and `finite_obstruction_calculus/lggr_quantum_observer_presheaf`).
Four MUB receipts were byte-identical to `code/rust/quality/fixture_register/history/` and were removed. The
manifest now lives in `PROVENANCE.json` under `restored_sources`. Same-named files elsewhere in the repository are
later editions, not copies; these are the editions the DAG cites.

## What status these files have

They are source texts. Whatever a file in `atlas/` says about being proved, verified or checked is the source's own wording. It is not a status in this repository, and it changes no node in `dag/derivation_dag.json`. The statuses in the DAG govern; see [`dag/derivations/implementation/evidence/pages/README.md`](../dag/derivations/tfqm/derivations/implementation/evidence/pages/README.md) for how each status is backed.

The original import was a source-custody operation. The governed code-scoring policy names its own source populations, and `ops/dag_reports/build_readme_facts.py` treats `atlas/` as an archive. The current byte audit is linked below. A build or theorem claim requires the corresponding module, toolchain and verification receipt. DAG citations of copied upstream files use their current atlas paths.

## Bytes and provenance

`atlas/**` is marked `-text -whitespace` in `.gitattributes`, so line endings and trailing whitespace stay as copied. [`PROVENANCE.json`](PROVENANCE.json) records the source commit, the source path, the current path, the SHA-256 and size of every file, and every exclusion rule with its count.

## What was left out, and why

Left out of the copy (counts and sizes are in `PROVENANCE.json`):

- version-control and dependency trees: `.git` (including a 431 MB pack temp file, over GitHub's 100 MB limit), `.lake`, `.venv`, `site-packages`, the Lean build tree `lean4/b`;
- build output and caches: `build`, `dist`, `__pycache__`, `.pytest_cache`, `.mypy_cache`, `.ruff_cache`, `.hypothesis`;
- binaries: `*.pyc`, `*.pyd`, `*.dll`, `*.pdb`, `*.exe`, `*.olean`, `*.ilean`, `*.trace`, `*.so`, `*.lib`;
- `*.zip` snapshots of the same folders (redundant, opaque);
- nested `.gitignore` and `.gitattributes` files, a `.coverage` database, and a folder-local `.claude` settings file;
- nine files that were never tracked in the source repository (egg-info, LaTeX aux/log/toc, a scratch file);
- one full copy of a published third-party paper (Witten, arXiv:1001.2933) from a `references/` folder.

No file over 25 MB is kept, and no file matched a secret pattern. Absolute local paths from the original machine remain in some logs and receipts; they were left as written.

Because files were removed, the `MANIFEST.sha256` and `SHA256SUMS` files inside the copied folders may list files that are not here.

The papers directory contents were moved directly under `atlas/` on 2026-11-05. The provenance manifest records the current locations and retains the historical rename map.

## Current import audit

The November 5 byte audit
compares every recorded import entry with the current tree. It finds 5,558
matching entries, 53 with different bytes or sizes, and 2 missing generated
auxiliary/log files. The manifest retains the recorded hashes, and the audit
lists each discrepancy with its observed hash and size.

The current atlas also contains 1,548 files outside that original import
manifest, mainly under core and foundations. Their origin needs to be read from
their own source records. The manifest's original import totals and exclusion
counts describe that import operation.

For historical source citations beginning with `atlas/papers/`, the current
local prefix is `atlas/`. Imported snapshots and their recorded byte hashes
preserve the original citation text. Mutable education and derivation links
have a separate [relocation receipt](../dag/derivations/tfqm/derivations/evidence/reviews/checker_review_ledger/2026-11-05-atlas-reference-cleanup.json).

The [publication relocation audit](../dag/derivations/tfqm/derivations/evidence/reviews/checker_review_ledger/2026-11-05-publication-atlas.json) checks this PR tree. Earlier November 5 cleanup receipts record observations in the maintainer's older source checkout; their mismatches and missing files do not describe this publication checkout. The later `everett_mw` notes are outside the original 5,613-file import manifest.

The publication audit matches 5,606 of the original 5,613 import records. Seven requirements/lock files already differed from those recorded import bytes on the PR base; the move preserves those files and the original manifest digests. All 5,613 manifest destinations are present.
<!-- TFQM integrated edition ends -->

The four MUB receipts referenced in the TFQM edition now live in [the Rust test directory](../code/rust/tests). The [transition record](../code/rust/tests/mub/fixture_receipt_transitions.rust-workspace.json) gives their current paths and digests.
