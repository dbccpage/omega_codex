# 006_mub reorganization — status at GitHub 429 hard stop (2026-12-15)

Base pinned: main `bc514db18c3e89eb996f310830e5a048451e6eeb`
("Delete _ow/ir and record the ANA-001 and ANA-002 review notes. (#1413)").

Open PRs at check: #1415 (repair/ana-094-lggr-v-contracts) and
#1414 (feat/p2-e10-e19-owners), both based on bc514db1; neither title/body
mentions 006_mub. Branch-level / file-level overlap was NOT verified before
the rate limit; that check is still owed. The parallel 006-wide update
commissioned 2026-12-15 05:19 EST had produced no open PR touching 006_mub
visible in that listing.

## Inventory (complete, recursive, at pinned SHA)
- 1,936 files, 110 directories, 143,355,447 bytes total.
- By top level (files / bytes): (root) 9 / 290,727; _dag 4 / 327,500;
  archive 32 / 573,609; code 215 / 4,321,156; documentation 192 / 29,632,327;
  evidence 13 / 1,092,229; inventory 11 / 244,967; kits 209 / 3,815,204;
  lean4 1,000 / 71,247,158; literature 20 / 20,666,477;
  manuscript 101 / 2,920,533; mub6 94 / 8,056,576;
  quantitative-gap 36 / 166,984.
- Extensions: .lean 1011, .md 193, .rs 187, .py 173, .json 167, .pdf 53,
  .gz 44, .txt 20, (none) 16, .tex 15, .jsonl 10, .tsv 8, others fewer.
- Root loose files (9): .gitattributes, README.md,
  attribution_and_licenses.md, grok_research_prompt.md,
  mub_derivations_dag.json, paper.md, paper_change_log.md,
  paper_claim_ledger.md, system_inventory.md.
- Duplicate blobs: 31 blob SHAs covering 63 files. Largest group: all 20
  literature/*.pdf are byte-identical to documentation/literature/*.pdf.
  Also: documentation/mub6_classification/evidence/* duplicates
  evidence/classification/* and evidence/ct/b2312/* (balls.tsv, fourier-shell,
  seed-summary, b2312 LICENSE/leaves.tar/parent-phases/seed-chart/tree);
  kits/LICENSE-APACHE-2.0 = kits/one-equator-three-axes/LICENSE-CODE.txt;
  mub6/mub6.md = mub6/zenodo/preprint/mub6.md;
  kits/seed-2312-fixed-cap/graphs/seed-2343-pad-7.json.gz =
  seed-2343.json.gz. None deleted; deletion/owner choice is Jeremy's.
- Empty file (1): code/python/d10/cerebras_v001.py (0 bytes,
  blob e69de29bb2d1d6434b8b29ae775ad8c2e48c5391). Retained, flagged.
- Full inventory: inventory.json (path/size/blob SHA/type for every entry).
  Draft identity path map: path_map_draft.tsv (1,936 rows, every old file
  exactly once, disposition + duplicate partners).

## What blocked completion
After the inventory, fetching file contents for provenance extraction
(README.md, attribution_and_licenses.md, archive/README.md,
documentation/index.md, system_inventory.md, grok_research_prompt.md,
documentation/mub6_provenance_and_bridge_coverage.md, inventory/README.md,
evidence/classification/README.md succeeded only as download notices in this
client; content bodies were not captured) the next get_file_contents call
(kits/d10-upgrade/CITATION.md) returned HTTP 429 from the GitHub MCP server.
Per standing rule that is a hard stop for the GitHub provider in this task:
no retry, no alternate endpoint, no delegation around it. Therefore:
- No branch was created, nothing was pushed, no PR exists.
- Provenance/credit text was NOT read; no credited man, contribution, or
  acknowledgement is asserted here. Path-derived name leads only (unverified,
  do not publish as credit): cardenes_wuttig_tindall, jaswal, szollosi,
  grassl, haagerup, karlsson, matolcsi(_weiner), brierley_weigert, jaming,
  tao, plus license/citation files under kits/ and manuscript/.
- Commit authorship/co-author trailers, inbound search_code references,
  and content-level duplicate-owner checks are all still owed.

## Recommendation for the resumed pass (design, not yet executed)
The tree is already substantially organized into canonical subtrees
(code, lean4, documentation, manuscript, mub6, kits, evidence, archive,
_dag, inventory, quantitative-gap). Moving those wholesale via the
connector is unsafe/infeasible: push_files is UTF-8-only, <=2,000 files and
<=16 MiB per snapshot, and cannot delete; the tree is 1,936 files /
143 MB including 53 PDFs, 44 .gz, .tar/.zip/.png binaries, checksum
manifests (evidence/SHA256SUMS, kits/*/SHA256SUMS), and flat Lean module
names in lean4/ whose imports a move would break. A move would need
create-at-new + delete-at-old per file (thousands of write approvals) and
would break inbound citations for no structural gain.

Bounded reorganization instead:
1. Keep every canonical subtree in place, byte-identical (identity map in
   path_map_draft.tsv already accounts for all 1,936 files exactly once).
2. Reorganize only the loose root layer if README/attribution contents
   support it (e.g. paper.md + paper_change_log.md + paper_claim_ledger.md
   grouped, grok_research_prompt.md into documentation/prompts or archive),
   each move byte-identical with blob-SHA verification, old->new rows in a
   committed PATH_MAP.tsv, and inbound references updated or ledgered.
   Decide only after reading README.md / attribution_and_licenses.md and
   search_code for inbound references to the root files.
3. Add PROVENANCE_AND_CREDITS.md at 006_mub/ root extracting verbatim
   credit from attribution_and_licenses.md, README.md, manuscript author/
   acknowledgement blocks, kits CITATION/NOTICE/LICENSE files, and commit
   trailers — naming every credited man and, where sources state it, what
   Jeremy contributed to them. Do not infer beyond sources.
4. Flag, do not delete: the 20 duplicated literature PDFs (choose one
   canonical home), duplicated classification evidence, empty
   cerebras_v001.py. Deletion list for Jeremy in the PR body.
5. Update README.md index to describe the layout rationale and point to
   PROVENANCE_AND_CREDITS.md and PATH_MAP.tsv; that plus any root moves is
   the entire content-edit list.
6. Recheck main head and open PRs/branches touching 006_mub immediately
   before branch creation and before delivery (parallel 006-wide work).

## Verification actually run
Inventory recursion at pinned SHA completed (counts above recomputed from
inventory.json). No code/Lean checks run (no content altered). CI: not
applicable, no PR. Blob-identity of any move: not applicable, none made.
