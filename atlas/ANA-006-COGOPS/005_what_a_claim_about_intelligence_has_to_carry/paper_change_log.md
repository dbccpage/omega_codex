# Change log: What a claim about intelligence has to carry

Assembly record for the package in this folder. Assembled 2026-12-25 on
branch `arlo/rsi-005-cogops-paper` from base main
`795509558df07db8b6c81b45d4a8e40039e436e1` (origin/main re-fetched before
branching; it had not moved). Prose-only package: no Lean, no builds.
The source folder `experiments/005_rsi_singularity_unabomber` is not
modified or deleted.

## Source census

Mechanical census of the source folder at the base commit
(`find experiments/005_rsi_singularity_unabomber -type f`): **115 files,
1.9M**. Reconciliation: 30 files carried byte-identical into `sources/`,
4 files assembled into the monograph, 81 files excluded with reasons —
30 + 4 + 81 = 115. The per-file table is §5 below; every source file
appears exactly once.

The manuscript's body text is present in three fragments:
`190_benchmarks_and_claims_about_intelligence/paper.md` (§§1, 2, 2A, 3),
top-level `paper.md` (§4), and `paper2.md` (§§5, 6) — matching the
edition map in `190_benchmarks_and_claims_about_intelligence/edition.md`,
which splits the November 30 manuscript into four papers (190/200/210/220).

## What was assembled

`what_a_claim_about_intelligence_has_to_carry_monograph.md` carries:

- front matter in the ANA-006-COGOPS 000 monograph style (title, author
  Jeremy H. Carroll, subtitle naming the November 30 reading, date,
  version 0.1.0) and an abstract built only from the edition's preface
  and the fragments' own opening paragraphs;
- §§1–6 **verbatim** from the three fragments, in edition order, with
  continuous numbering; each fragment's H1 title is demoted to an H2 part
  heading and its internal headings are kept as written. Verbatim
  integrity was checked mechanically: with markdown link targets
  normalized away and the one marked assembly note removed, each
  fragment is a substring of the monograph;
- one added section, “Editorial status: the missing movement”, written
  as assembly apparatus (not source text), recording what §§7, 8, 8A
  and 9 were to contain per the edition map, that their text is absent,
  and what in-package material partially covers that ground
  (`first_draft.md` §§7–9; the scope collector's retained receipts);
- Appendix A: `rsi_minimum_example_v0_1.md` reproduced verbatim and
  labelled a companion working paper (Carroll, 15 November 2026), with
  its own evidence ledger intact.

The only changes to fragment text are the link repairs in §2 and the
marked assembly note at the first P- ledger citation.

## Link repairs

Rule: links whose target is copied into this package's `sources/` are
retargeted to the package-relative path; links to targets that do not
exist in the repository (the 220/230/242/244 papers, the circulation
collector, the Paper 014 folder) become plain text; citations of the
missing P- ledger are retargeted to this package's claim ledger. Links
written as `sources/…` in the fragments already resolve in this package's
layout and were left unchanged (in the experiment folder they pointed at
the edition's planned `sources/` subfolders, which were never created
there).

| # | Fragment | Before | After |
|---|---|---|---|
| 1 | `190…/paper.md` | `[Ledger entries P-10–P-18](../220_circulation_and_shared_warrant/paper_claim_ledger.md)` | `[Ledger entries P-10–P-18](what_a_claim_about_intelligence_has_to_carry_claim_ledger.md)`, plus the marked assembly note that the original P- ledger is not in the repository |
| 2 | `190…/paper.md` | `[Edition and section map](edition.md)` | `[Edition and section map](sources/edition.md)` |
| 3 | `190…/paper.md` | `[When benchmark warrant transfers to an external target](../242_when_benchmark_warrant_transfers/when_benchmark_warrant_transfers.md)` | plain text (target not in repo) |
| 4 | `190…/paper.md` | `[circulation collector](../220_circulation_and_shared_warrant/sources/htc_circulation_and_purpose.md)` | plain text (target not in repo) |
| 5 | `190…/paper.md` | `[singularity collector](../200_recursive_improvement_and_forecasts/sources/htc_singularity_collector.md)` | `[singularity collector](sources/htc_singularity_collector.md)` |
| 6 | `190…/paper.md` | `[urban collector](../200_recursive_improvement_and_forecasts/sources/htc_urban_collector.md)` | `[urban collector](sources/htc_urban_collector.md)` |
| 7 | `paper.md` | `[Ledger entries P-03 and P-50](../220_circulation_and_shared_warrant/paper_claim_ledger.md)` | `[Ledger entries P-03 and P-50](what_a_claim_about_intelligence_has_to_carry_claim_ledger.md)` |
| 8 | `paper.md` | `[Edition and section map](../190_benchmarks_and_claims_about_intelligence/edition.md)` | `[Edition and section map](sources/edition.md)` |
| 9 | `paper.md` | `[Prescribed self-scores against external recovery](../244_prescribed_self_scores_and_external_recovery/prescribed_self_scores_and_external_recovery.md)` | plain text (target not in repo) |
| 10 | `paper.md` | `[first draft](../210_technological_choice_and_authority/sources/first_draft.md)` | `[first draft](sources/first_draft.md)` |
| 11 | `paper2.md` | `[Ledger entries P-30, P-31 and P-41](../220_circulation_and_shared_warrant/paper_claim_ledger.md)` | `[Ledger entries P-30, P-31 and P-41](what_a_claim_about_intelligence_has_to_carry_claim_ledger.md)` |
| 12 | `paper2.md` | `[Edition and section map](../190_benchmarks_and_claims_about_intelligence/edition.md)` | `[Edition and section map](sources/edition.md)` |
| 13 | `paper2.md` | `[Matching warrant to mandate in an institutional audit](../230_matching_warrant_to_mandate/matching_warrant_to_mandate.md)` | plain text (target not in repo) |

The byte-identical `sources/` copies keep their original internal links
as evidence; the link check in §4 covers this package's authored files
(monograph, claim ledger, README, reading guide, this change log).

## Missing material (not in the repository; not reconstructed)

1. The §§7, 8, 8A, 9 text — the 220 paper, “What must travel with a claim
   about intelligence?” (§7: what the cognitive-warfare archive already
   forces; §8: the twelve receipts; §8A: the ledger against the work in
   progress; §9: what the assembly still has not collected).
2. `paper_claim_ledger.md`, the P-numbered ledger cited as P-03, P-10–P-18,
   P-30, P-31, P-41, P-50.
3. The circulation collector, `htc_circulation_and_purpose.md`, and its
   companion `htc_circulation_supplied_notes.md`.
4. The HTC rubric, `htc_rubric.md`.
5. The circulation audit directory (`source_manifest.json`,
   `support_map.json`, `verification.json`) named in the edition map.
6. The 200/210 paper folders as folders: their body text survives only
   as the top-level `paper.md` and `paper2.md` fragments (assembled
   here as §§4–6); their per-paper `sources/` layouts never existed in
   this tree.

## Verification receipts (2026-12-25)

- **Source-copy reconciliation.** `sha256sum` of each of the 30
  `sources/` files compared against its experiment-folder original
  (with `edition.md` and `import_manifest.json` sourced from the
  `190_benchmarks_and_claims_about_intelligence/` subfolder): **30/30
  byte-identical**. Hashes in §6.
- **Code-golf audit replay.** From a disposable copy of the package's
  `sources/codegolf_audit/`: `python3 -B reproduce.py` (default mode —
  offline; the run reports `upstream_bytes_and_extract_verified: false`;
  `--verify-upstream` was not run). Exit 0. Output reproduces the
  packaged numbers: 96 cells, Astra 92.264678%, humans 87.532886%,
  pairwise 53/17/26, Life width-100 countermodel 99 vs 100. The
  regenerated `results.json` matches the packaged copy.
- **Urban audit replay.** From a disposable copy of the package's
  `sources/urban_audit/`: `python3 -B illustrate.py`. Exit 0.
  `coordinate_order_preserved: true`; ODE residuals all 0; control
  example reachable rank 1. The regenerated `math_checks.json` is
  identical to the packaged copy except the recorded SymPy version
  (1.12 in this environment vs 1.13.1 in the packaged file).
- **Link check.** Every relative link in the package's authored files
  resolves to a file inside the repository (checked mechanically).
  `grep -c '\.\./2'` on the monograph: 0. Remaining `paper_claim_ledger`
  mentions in the monograph are the marked assembly note and the
  editorial section, not live references.
- **Section check.** The monograph contains the headings `## 1.`–`## 6.`
  (with `## 2A.`) in edition order, each exactly once.

## Per-file disposition (all 115 source files, each exactly once)

| Source file | Disposition | Destination / reason |
|---|---|---|
| `190_benchmarks_and_claims_about_intelligence/edition.md` | Carried, byte-identical | `sources/edition.md` |
| `190_benchmarks_and_claims_about_intelligence/import_manifest.json` | Carried, byte-identical | `sources/import_manifest.json` |
| `190_benchmarks_and_claims_about_intelligence/paper.md` | Assembled | Monograph §§1, 2, 2A, 3 (verbatim except the link repairs listed above) |
| `2026_10_23_numerical_completion_and_projection_release.md` | Excluded | Receipt/release record for COGOPS 000/001 deposits, not this paper |
| `Industrial Society and Its Future-Ted K.pdf` | Carried, byte-identical | `sources/Industrial Society and Its Future-Ted K.pdf` |
| `cited_links.md` | Carried, byte-identical | `sources/cited_links.md` |
| `codegolf_audit/astra_life.py2.txt` | Carried, byte-identical | `sources/codegolf_audit/astra_life.py2.txt` |
| `codegolf_audit/cells_96.csv` | Carried, byte-identical | `sources/codegolf_audit/cells_96.csv` |
| `codegolf_audit/life_cases.jsonl` | Carried, byte-identical | `sources/codegolf_audit/life_cases.jsonl` |
| `codegolf_audit/reproduce.py` | Carried, byte-identical | `sources/codegolf_audit/reproduce.py` |
| `codegolf_audit/results.json` | Carried, byte-identical | `sources/codegolf_audit/results.json` |
| `codegolf_audit/source_manifest.json` | Carried, byte-identical | `sources/codegolf_audit/source_manifest.json` |
| `codegolf_audit/verification.json` | Carried, byte-identical | `sources/codegolf_audit/verification.json` |
| `first_draft.md` | Carried, byte-identical | `sources/first_draft.md` |
| `htc_codegolf_collector.md` | Carried, byte-identical | `sources/htc_codegolf_collector.md` |
| `htc_codegolf_supplied_notes.md` | Carried, byte-identical | `sources/htc_codegolf_supplied_notes.md` |
| `htc_scope_and_receipts.md` | Carried, byte-identical | `sources/htc_scope_and_receipts.md` |
| `htc_scope_supplied_notes.md` | Carried, byte-identical | `sources/htc_scope_supplied_notes.md` |
| `htc_singularity_collector.md` | Carried, byte-identical | `sources/htc_singularity_collector.md` |
| `htc_supplied_notes.md` | Carried, byte-identical | `sources/htc_supplied_notes.md` |
| `htc_urban_collector.md` | Carried, byte-identical | `sources/htc_urban_collector.md` |
| `htc_urban_supplied_notes.md` | Carried, byte-identical | `sources/htc_urban_supplied_notes.md` |
| `paper.md` | Assembled | Monograph §4 (verbatim except the link repairs listed above) |
| `paper2.md` | Assembled | Monograph §§5, 6 (verbatim except the link repairs listed above) |
| `return_to_chatgpt.md` | Excluded | Review of a different paper series (Papers 002/004–008, institutional); not part of the November 30 manuscript |
| `rsi_minimum_example_v0_1.md` | Assembled | Monograph Appendix A (verbatim except the link repairs listed above) |
| `scope_audit/search_log.md` | Carried, byte-identical | `sources/scope_audit/search_log.md` |
| `scope_audit/source_manifest.json` | Carried, byte-identical | `sources/scope_audit/source_manifest.json` |
| `scope_audit/verification.json` | Carried, byte-identical | `sources/scope_audit/verification.json` |
| `simulation-bostrom.pdf` | Carried, byte-identical | `sources/simulation-bostrom.pdf` |
| `supplied_packet/REVIEW.txt` | Excluded | Supplied review packet for COGOPS 000/001 deposits, not this paper |
| `supplied_packet/independent_results.json` | Excluded | Supplied review packet for COGOPS 000/001 deposits, not this paper |
| `supplied_packet/independent_review.py` | Excluded | Supplied review packet for COGOPS 000/001 deposits, not this paper |
| `supplied_packet/source_inventory.json` | Excluded | Supplied review packet for COGOPS 000/001 deposits, not this paper |
| `supplied_packet/verification.json` | Excluded | Supplied review packet for COGOPS 000/001 deposits, not this paper |
| `urban_audit/coordinate_transforms.png` | Carried, byte-identical | `sources/urban_audit/coordinate_transforms.png` |
| `urban_audit/coordinate_transforms.svg` | Carried, byte-identical | `sources/urban_audit/coordinate_transforms.svg` |
| `urban_audit/illustrate.py` | Carried, byte-identical | `sources/urban_audit/illustrate.py` |
| `urban_audit/math_checks.json` | Carried, byte-identical | `sources/urban_audit/math_checks.json` |
| `urban_audit/source_manifest.json` | Carried, byte-identical | `sources/urban_audit/source_manifest.json` |
| `urban_audit/verification.json` | Carried, byte-identical | `sources/urban_audit/verification.json` |
| `verification_logs/archive_build.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/archive_build.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/baseline_results.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/baseline_review.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/baseline_review.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/check_cold_seal.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/check_proof_identity.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_deposit_lean.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_deposit_lean.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_extract.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_extract.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_extraction.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_final_seal.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_future_reproduction.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_future_reproduction.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_independent_results.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_independent_review.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_independent_review.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_original_seal.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_reproduction.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_seal.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_seal.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_tests.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/cold_tests.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/execution_refresh.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/execution_refresh.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/extract_release.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/final_receipt.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/fixture_refresh.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/fixture_refresh.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_build.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_build.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_page_1.png` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_page_15.png` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_preview.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/pdf_preview.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/preview_pdf.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/proof_identity.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/proof_identity.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/record_source.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/repaired_results.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/repaired_review.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/repaired_review.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/reproduce_future.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/review_regressions.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/review_regressions.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/run_check.py` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_deposit.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_deposit.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_execution_replay.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_execution_replay.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_full_census.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_full_census.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_census.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_census.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_final.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_final.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_verified.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_named_verified.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_final.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_final.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_release.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_release.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_sealed.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_sealed.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_verified.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/source_tests_verified.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/spine_sync.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/spine_sync.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/uncertainty_binding.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/uncertainty_binding.txt` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |
| `verification_logs/unchanged_proofs.json` | Excluded | Verification log for COGOPS 000/001 deposits, not this paper |

## SHA-256 of the `sources/` copies (identical to the experiment-folder originals)

```
0162a54ecfc1a1eeb2b4d56d66023837fb779ca78af3684c746b680b2f4a8d4d  Industrial Society and Its Future-Ted K.pdf
493392741800ca4cb5e7b98d3718e047398c04427becef74851fb58cfef72343  cited_links.md
dce98b95b0fc61bb07ca5a20512bc4687755774856ff9b38ce962222183f321b  codegolf_audit/astra_life.py2.txt
6f379d972998412a98eaa76dd879784b9af0b24ce650ee8176f7d2b0c5f9cd70  codegolf_audit/cells_96.csv
5b71ed2084e0d6d0aae03066dc8e618e6b6cc3a58a868964e69555631e802a5c  codegolf_audit/life_cases.jsonl
3e0b1a8c4f5621394448a9e775a96e401c882268c17dbae315688bd0d63a2c54  codegolf_audit/reproduce.py
9bb6e1ca7ed6e0c073b5f00f6fa255eb9d1eb688a4305367b93bcba5cbf9256d  codegolf_audit/results.json
b71cd568ad22e83efa5273e4a8012bd8c3d75dca623b797cdef2269dec26b13b  codegolf_audit/source_manifest.json
d4b640347ce7c19eb4c1480f4eaf8da10c3769cd135e58f6459139a1b30417ec  codegolf_audit/verification.json
4e06a1a17cff0e9dce6fd46a188367a2260688b9b220bb8a407ce61fadbf873b  edition.md
cf982a6cc7bb481ec35fc75ff826fd7ef154ece0b98a6cf538c999db76bb552d  first_draft.md
89929569e62700306577c43a0e980d52cc98a0481243c2705c3182619cf9287a  htc_codegolf_collector.md
1cae7a4881816da64ad0c9b8b02f890d2a05b2ddd575629f1d043e5c53046909  htc_codegolf_supplied_notes.md
f52133f75057aec70b16ce065278fbcf3bbe28cfe024e497e25aa0c0a3176c2a  htc_scope_and_receipts.md
a90c688586f0105f7cf950cc6a9185aa283646614ee4bccd8af4a937f4f2da6f  htc_scope_supplied_notes.md
3e350b0947f768152fdd6cfd8fc30ee1b7b739ee35ebfddd103f3607237ec687  htc_singularity_collector.md
c7fb8528d328392797f7a194eed502af9ce79b5e4c1d7ad82caf0adda23b6e81  htc_supplied_notes.md
d2534503f8f51fdf341cec4158e375ebfeef218a8a25ad05accc1fb71b4bfe45  htc_urban_collector.md
95a3d0ac66c603d489a29e72c88fe737677162ff9e1deae32466db879be7651d  htc_urban_supplied_notes.md
b74c8d1846ec4ed9bdbd6ce70a2ce4d8e253c17520265bb829b90ea7a50d9e29  import_manifest.json
735d729423ebce1beeda010da03982c14ee08c02ec2f851a8d8529bc24eb13f1  scope_audit/search_log.md
135fd208da77fbcf4aa5eaa8b8b9eafd1cedfe86ab3814b7107672284b759f59  scope_audit/source_manifest.json
ab4d7d72e3e816e5a65ff70a6b77db9b0550a0e01a36dea2a5fd54c33944483d  scope_audit/verification.json
be823e12764a35cdd6b36d8db0d5047eebeb2d3137801f5524cd84f1d4f297de  simulation-bostrom.pdf
c7e8b2c053c4e3f99259f3fb08309b2c61cbcfbb4a0f576f6b004ede911db26c  urban_audit/coordinate_transforms.png
69ae281f7bdf4be6a58ed19b145be7b0c585c0b553565b25fad5056081d6da29  urban_audit/coordinate_transforms.svg
1cf46269dbeaceac8fd7e8589b4487b7f453cdd219e4c145b513bee4785e8359  urban_audit/illustrate.py
ab9216aaa9771edf0ecfde8550ce6e4d25bff5f83224d022e67eaa93ce213c98  urban_audit/math_checks.json
237d2423dad4929486f8c166b5b96b230d1924cba353e5a77a9518ffe9efcec9  urban_audit/source_manifest.json
f43c0521a7c6407968ad9056a0265dcd44fe37751eab76bd4aeab1e8e35222d7  urban_audit/verification.json
```
