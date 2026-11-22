# Finite to Continuum in Omega Codex

**[Read the monograph](paper.md).** Start with the two marks, then follow either the [actual-state question](paper.md#owe-10) or the [source of an error bound](paper.md#answer-gap). The [claim ledger](paper_claim_ledger.md) is the route from an individual argument to its sources. The [DAG chapter](../../dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md) records where the original eight results landed.

## Find and review a source

[source_review.tsv](source_review.tsv) is the portable source index. Open it as a tab-separated table. Its paths are relative to the repository root. The chapter column gives the permanent manuscript anchor. Its notes record what a source contributes or which question it leaves open. A reviewed entry records a review of its stated result and relevance to this edition. Individual claim rows identify the narrower mathematical verification performed.

The [original inventory](derivation_review_inventory.md) records a working-tree scan at `03c9a30c1000621b2a5cae345fd5bdacc988d81e`, including uncommitted material. The index carries all 904 Markdown paths, 15 primary Lean paths and 16 Lean context paths, plus 23 sources followed from the manuscript and graph. The 12 core documents, 36 title/path matches, and 52 stronger text matches each have a review finding. All 804 incidental matches remain individually marked pending. Distinct paths retain their own rows, including mirrored and generated pages. A receipt, a provider prompt, and a proof have different uses even when they mention the same theorem.

`snapshot_sha256` binds the actual bytes in the inventory checkout. For the 23 edition additions it binds the source in the manuscript checkout at `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. `edition_lf_sha256` binds the file used in this edition after converting CRLF to LF. These columns preserve the original scan while permitting portable checks of the working text. The dated inventory keeps its original links. The checker uses [the relocation table](../../dag/derivation_layout.tsv) to match those paths to the current source index and uses the original paths when checking a discovery checkout. The two DAG articles carrying new monograph navigation have distinct snapshot and edition content.

## Check or revise the edition

Run this read-only check from the repository root with Python 3.12. It uses the standard library.

```text
python experiments/finite_to_continuum/check_monograph.py
python -m unittest discover -s experiments/finite_to_continuum -p test_monograph.py -v
```

Append `--inventory-checkout PATH` to the first command to compare the discovery hashes against the exact source working tree as well. It checks coverage and digests, chapter and claim links, local destinations and anchors, DAG terms and relations, and the source, imports and dependencies in the cited Lean receipts. The second command recomputes the worked examples and exercises the checks with deliberately incorrect evidence. The ledger includes commands for the historical scoped Lean replays. Full Mathlib host checks and the original provider conversation have their own source records.

For a change of claim, edit its proof or countermodel in the manuscript, keep its permanent claim ID in the ledger, and record the changed terms, evidence and outcome in the [change log](paper_change_log.md). For new claims, take the next unused ID. When a reviewed source changes, read its new statement, update the relevant claim and its index row, and retain the original snapshot digest. A change in a DAG conclusion goes through its own reconstruction and verification process.
