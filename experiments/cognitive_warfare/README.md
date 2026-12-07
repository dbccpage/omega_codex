# Research DAG

The [derivation DAG](derivation_dag.json) indexes the claims and evidence in the archived papers, Lean sources, and executable companions. The [Atlas claim ledger](../atlas/atlas_claim_ledger.md) gives the same identifiers with source locations. Each node records the remaining proof, replay, or evidence work.

The graph follows the evidence buckets used by Omega Codex. Derived entries carry a Lean replay, source-bound axiom census, or a projection checked against an elaborated theorem. Owed entries include claims awaiting proof, assertions awaiting executable replay, and evidence that needs scope review. Imagined entries record proposals and open questions.

Each entry identifies its source and gives a claim-level explanation. The `source_groups` record retains the original wording and maps an earlier entry to its components. Preserving the scope of a quantified claim, disjunction or shared certificate can require keeping its subexpressions together.

The archive includes historical editions, extracted text and review records. The audit identifies its sources and extraction methods in `archive_audit`. Individual entries carry the source range, archive member, page, paragraph or register field used to locate them. The status column records remaining evidence work.

Editorial consequences state the assumptions needed to make an implicit conclusion explicit. The asserted facts, scope restrictions and proposed checks in historical registers retain their original attribution. Archived executable return paths describe what the code returns when execution reaches a branch. Interpreting those items as behavior on real inputs requires an appropriate replay.

Equivalence entries retain the exact archived declaration as the parent. Each implication has its own statement and evidence citation. Entries with a kernel check record the projection of the parent proof, and source-only implications carry the replay obligation.

A `requires_theorem` edge runs from a checked theorem to its dependent. A `source_reference_owed_audit` edge records a source reference whose elaborated resolution still needs checking. A `cites_theorem` edge identifies evidence whose scope requires review. The `source_dependencies` record preserves theorem-level links when the available evidence does not identify the exact component used.

The [existing cognitive warfare research DAG](../atlas/archive/005_cognitive_warfare_and_optimization/dag.md) and [its checked data](../atlas/archive/005_cognitive_warfare_and_optimization/dag.json) describe research prerequisites. The [programme crosswalk](../documentation/programme/README.md#genesis-to-reality-dependency-crosswalk) names dependencies across repositories.

The [derivation index](derivations/README.md) links the formal work that supports the [Atlas claim ledger](../atlas/atlas_claim_ledger.md).

## Direct source review

The DAG's `archive_audit.direct_review` records reviewed PDF pages, Word paragraphs and rendered pages, text lines, and release member lines. Each record carries the source checksum. Byte-identical copies inherit the same recorded review. The original `archive_audit.units` describes the earlier extraction pass.

The direct review covers the text and rendered page overviews of nine distinct PDFs across 129 pages. The record names the pages inspected at higher resolution. Both Word editions received rendered page overviews, body paragraph comparison with the corresponding PDF, and direct checks of unmatched paragraphs and tables. Page overviews leave individual glyph equivalence open.

The direct review covers 428 distinct text and code editions and 251 ancillary release members representing 145 distinct release sources. The final pass closed the remaining queue of 308 text and code editions and 140 release members representing 83 distinct release sources. The `latest_line_review` record connects those sources with the new claims. [Atlas direct reading section](../atlas/atlas.md#direct-reading-of-source-and-release-boundaries)

The DAG's `archive_audit.queue_scan` records a machine pass over all 356 text and code files and all 170 release members that were pending at its base commit. Each record gives the scanned range, byte identity and aliases, overlap with existing source locators, candidate gaps, and any ranges examined for a new entry. The repository verifier checks that the saved line ranges agree with the DAG and that inherited coverage matches the baseline lines. Derivation and evidence obligations remain attached to individual claims. [Atlas queue scan section](../atlas/atlas.md#claims-from-the-archive-queue-scan)
