<!-- markdownlint-disable MD013 -->

# Change log

Companion to [paper.md](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/190_benchmarks_and_claims_about_intelligence/edition.md). Claim statuses: [paper_claim_ledger.md](paper_claim_ledger.md).

The format is based on Keep a Changelog. Dates are the local calendar day of the edit. This folder is not a derivation-graph release.

## [0.4.0] — 2026-11-30

### Changed

- Created `docs/` and moved every item in `single/` whose name does not begin with `paper` into it. That includes the collectors, the supplied notes, `readme.md`, and the four audit directories.
- Retargeted links in `paper.md` and `paper_claim_ledger.md` to `docs/`. Retargeted links from `docs/readme.md`, `docs/cited_links.md`, and `docs/first_draft.md` back to the paper files. The rubric link in `_genesis_lean/u0/README.md` now points at `single/docs/htc_rubric.md`.

## [0.3.0] — 2026-11-30

### Changed

- Renamed `MONOGRAPH.md` to `paper.md`.
- Renamed every other file under `single/` whose name was not already lower case. The index is now `readme.md`. Supplied-note bodies were left as preserved text, including the historical sandbox path inside `htc_supplied_notes.md`.
- Retargeted links inside this folder, and the rubric link in `_genesis_lean/u0/README.md`, to the new names.
- Restored two external names that a global replace had lowercased: Anomalon’s `README.md`, and the `README.md` path in the wilsonmike compiler-course URL.

### Added

- `paper_claim_ledger.md`, the status list for the paper.
- This change log.
- Pointers from `paper.md` and `readme.md` to both files.

### Unchanged

- Collector arithmetic, source manifests, and audit JSON.
- No Lean file, Cargo test, model run, or derivation-graph edit.

## [0.2.0] — 2026-11-30

### Added

- A reading path that starts at Hotz’s post.
- Section 2A, the seventeen body links and two pictures in HTML order, with each link’s collector status.
- Section 8A, the three-part ledger: failed arguments, quality arguments matched to Codex results at stated scope, and ideas the work in progress does not yet carry.
- A text search of the local manifesto PDF: 58 pages; “Ellul” 0; “de Camp” 1; “Ancient Engineers” 1.

### Changed

- Paper 014 is cited by paper number. Folder `150_evaluation_authority_separation` is no longer called Paper 150.
- Paper 011 is cited by paper number. Folder `120_institutions_shared_warrant_and_suppression_of_correction` is no longer called Paper 120.
- The `4562c299` example states the validator’s 110 accepted claims and 17 rejected corruption controls, and the source auditor’s path-order failure.

## [0.1.0] — 2026-11-30

### Added

- First assembly, then named `MONOGRAPH.md`: Hotz, the singularity series, and Kaczynski, held to the collectors’ statuses and to the scoped cognitive-warfare results, with the twelve receipts a claim about intelligence has to carry.
- Index row in the folder readme.

### Unchanged

- `first_draft.md` remained the provisional literary reading.
- No collector was rerun for the assembly.
