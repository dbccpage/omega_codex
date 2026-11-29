# How to follow the 114 paper recommendations

AuthorityEffect None

## Statement

The paper index contains **114 unique rows**, each with its own title, source path, claimed scope, suggested action and proposed tracks. It gives 101 rows a positive relevance flag. A row recommends where to look. To find the evidence behind it, follow the row's source ID, its numbered scope document when available, and the comparator or manuscript named there. The crosswalk records the original line, a digest of that line, its catalog ID and its local comparison nodes. [Crosswalk](paper_routing.json) · [Original index snapshot](../../sources/snapshot_recovery/computation_program_valuable_papers.jsonl)

## Holds On (Terms)

The unit of this review is an index row. Some rows describe a single manuscript, others cover multiple manuscripts, and three summarize entire subject areas. The catalog's `valuable` and `has_lean4` fields refer to the indexed material on the cataloger's terms. For instance, the three Jeremy H. Carroll Markdown entries are marked as prose, even though one discusses a companion Lean development. All three embedded manuscript hashes match the original inventoried versions. The source checkout also holds later revisions of all three. The crosswalk identifies both hashes and the review of each later text. Their authorship and their full review records stay with them. OpenAI's repository credits its internal model and requests per-manuscript citation. The crosswalk retains the original IDs for each source group. [Foundational terms and sources](foundation_terms.md) · [Later Carroll revisions](transition_coverage.md) · [OpenAI credits and scope](openai_math_documents.md)

| Original source group | Index rows | How the local review uses them |
| --- | ---: | --- |
| OpenAI math | 92 | 88 numbered families, one verification-architecture entry and three subject-area summaries |
| Standalone papers in the experiments archive | 16 | Six positive recommendations and ten individual scope exclusions |
| Carroll computation notes | 3 | Direct links to the byte-matched original manuscripts on U0, classical computation and boundary aggregation |
| Anthropic math projects | 2 | A proposed word-RAM cost comparison and a formal-verification method comparison |
| Paper-ripper review | 1 | A proposed quantum-query comparison to an external proof and its finite audit |

## Discharges / Extends

Of the 88 numbered OpenAI families, 78 have a Markdown scope document in the pinned 248-document directory. **For 65 of those 78, the catalog's chosen manuscript directory contains a PDF named by that family's scope document. For the other 13, the family number matches but the chosen directory differs.** These 13 remain useful references to the family, with the exact manuscript-to-statement connection left for review. The ten numbered entries with no scope document remain literature leads. Ten of the 78 matched scope documents have no direct comparison node in the current DAG. Their crosswalk rows keep that field empty. The other 170 scope documents have their own previously completed readings. [All 248 scope readings](openai_math_documents.md)

Three examples affect how the computation DAG can use the index.

- **Binary naming.** Row 3 points to Carroll's account of the breaks from the inscription to an executable bit. Row 55 points to OpenAI family 243 on computation under symmetry and witnessed choice. The latter supplies a comparison after the finite structure and the allowed form of choice are specified. Each source retains its own terms. [CMP-004](cmp-004.md) · [Family 243](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/243.md)
- **Machine cost.** Row 80 points to a sampling result measured in exact value-and-gradient queries. Pricing each query, encoding the returned real data, and simulating arithmetic are additional obligations for a bit-time claim. The local binary table-sum result supplies a comparison whose alphabet, set of addresses and charge per read are explicit. [Family 139](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/139.md) · [Table-sum derivation](table_sum.md)
- **Counting and algebraic complexity.** Rows 67 and 68 refer to OpenAI families 378 and 379. The independently inventoried Anthropic ETH and VP/VNP packages have different source credits, statements and input encodings. Row 68 says seven comparator files and lists eight names. The pinned family 379 page links seven manuscripts and **eight distinct Lean comparator files**. Row 16 describes three manuscripts for family 107, whose pinned page now links four. The crosswalk records the verified counts alongside the original. [Family 378](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/378.md) · [Family 379](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md) · [Family 107](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md)

## Counterexamples / Excluded Scope

Row 89 cites a directory about four-state Potts reconstruction. Family 229 links the three-state targets for a supercritical reconstruction result. A family match alone would attach a proof to the wrong proposition. Row 24 similarly points to the hardness manuscript where family 117 identifies an SDP integrality-gap target. The three aggregate rows (112–114) describe 80, 148 and 59 families by the cataloger's count. Those counts contribute three index rows. They cannot serve as individual reading receipts or as exclusions from the requested 248-document review. [Family 229](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md) · [Family 117](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/117.md)

## Lean / Rust / Receipt Pointers

The checker resolves the original 114 line identities, joins numbered entries to the primary scope records, compares manuscript paths and distinct comparator filenames, and verifies the three local manuscript hashes. The Lean and Rust evidence belongs to the referenced computation claims. The handoff from a catalog suggestion to a proof still requires the original statement, its imports and a replay on the specified terms. [Checker](../../code/claims/paper_routing.py) · [Crosswalk and counts](paper_routing.json) · [Local machine-cost proof](../../lean/ComputationReview/TableSum.lean) · [Rust execution](../../rust/src/table_sum.rs)
