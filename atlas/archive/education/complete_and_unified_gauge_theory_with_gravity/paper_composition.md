# Equation, statement and version registry

This is the first source-bound composition checkpoint for the supplied 247-page manuscript. It reuses the existing Omega paper kit and retains the manuscript, extracted text and review ledgers. It does not finish the scientific review or PDF conversion.

## What is registered now

| Object | Count | Meaning |
| --- | ---: | --- |
| PDF pages | 247 | One exact PDF version and existing per-page extraction records |
| Source fragments | 11,394 | Each existing fragment has a persistent ID and exact text digest |
| Numbered sections | 146 | PDF bold labels matched to unique source headings; extraction spans also hashed |
| Named statement candidates | 200 | Heading hashes and review links; full statement boundaries still need registration |
| Provisional review claims | 3,852 | Ledger record, statement, context and review-input hashes |
| Recorded premise entries | 5,951 | Individually named and hashed entries in existing claims |
| Additional assumption-audit fields | 88 | Supplied/required premises from the earlier contact audit |
| Distinct expression texts | 927 | Exact normalized LaTeX strings; identical strings may have different meanings |
| Math occurrences | 1,636 | 1,353 in restored pages 50–85, plus 283 editorial reading blocks |
| Located equation tags | 31 | PDF coordinates of tags (15)–(45), not complete formula regions |

These are inventory counts. An inline symbol is a math occurrence; several equations can share a display block; a repeated formula has several occurrences. Premise entries are not necessarily distinct hypotheses. Named candidates retain previously rejected or ambiguous headings. **Every equation in the original PDF has not yet been segmented and aligned.**

The [registry](paper_composition_registry.json) holds the records. [Verification](paper_composition_verification_receipt.json) binds the inspected files and observed checks. The reusable [YAML template](application_templates/composition.template.yaml) and [schema](application_templates/composition.schema.json) define the first structural contract. Schema validation cannot establish source fidelity.

## Identity and hashes

Give each object a persistent ID and each version a content hash. Keep the ID when intentionally revising the same equation, theorem, lemma, hypothesis or section. Record the new hash, previous hash, reason, change author, source version and invalidated evidence. Splits, mergers and uncertain correspondences need explicit lineage. Printed numbers cannot be unique identities: this manuscript repeats several theorem and lemma numbers.

This migration allocates IDs from existing source/claim keys and saves them. Future edits must carry those IDs forward. Rerunning initial allocation after inserting or reordering material is not a revision algorithm. The initial registry is generation 1. Generation 2 repairs 358 exclusive-endpoint line/column coordinates while preserving IDs, byte spans and equation hashes; the [revision record](composition_location_revision.json) reconstructs generation 1 exactly. Earlier restoration receipts retain earlier document revisions.

Original PDF SHA-256:

    73456d1aac8e8d10b5e02e3981ed69017d5f8ddb4c24526a2a75f5e58e8ac2a3

PDF, text, Markdown, TeX and Lean each need their own byte hash. Their hashes normally differ. Correspondence is a separately checked relationship between exact versions.

Raw hashes preserve bytes. Expression hashes use the existing kit rule: normalize CRLF to LF and strip only outer whitespace. Signs, order, grouping, command names and internal spacing remain significant. Record hashes use the kit's sorted-key compact UTF-8 JSON serialization, not an asserted RFC 8785 implementation.

Each review-input hash covers the full claim record, semantic projection, incident graph relationships, exact source-fragment hashes and PDF hash. Changed inputs make old evidence stale. Automated transitive invalidation and a revision-editing service remain application work; this checkpoint records the bindings.

## Coordinate meanings

The registry distinguishes original PDF pages, printed manuscript lines, extracted page lines, LF editor lines, UTF-8 byte spans and PDF bounding boxes.

All 146 numbered headings have observed printed line numbers. All 1,636 math occurrences have checked Markdown byte spans and PDF page context. Coordinates are one-based lines and Unicode columns; the exclusive endpoint after a newline is column 1 of the following line. The 31 tag locations identify equation numbers only. Complete formula boxes and original printed-line extents remain unknown; null values say so. Page-level correspondence is not exact token-level PDF alignment.

Section extraction spans end at the next heading of the same or lower level, or at References for the final appendix. Their hashes identify extracted text, not certified logical boundaries. Unnumbered sections, front matter and part headings still need registration. A theorem heading hash is likewise not a hash of its complete statement.

## Existing code reused

The local Anomalon checkout contains the Research Papers module and the deep composition hasher skill. Its newer math-spine adapter points to a deleted atlas kit directory. The implementation used here was read and executed directly from local Git history:

- Commit: 2c018380dd75d6e904c8c0f2654b5039ff12cd11.
- Path: omega_engine_atlas/_kits/paper_template/scripts/paper_spine.py.
- SHA-256: d3928c3be21b8b92439a3070a7346ea8916e16dbd15966022249776c9d37f33f.
- Reused operations: digest, canonical serialization, expression normalization, sandboxed Pandoc parsing, math-node extraction and ordered-format comparison.

The [checkpoint verification](checkpoint_composition_validation.json) replays the source hashes, claim/assumption hashes, all 3,272 Markdown spans and 36 restored-page parses, with thirteen detected corruption controls. No second implementation of those kit operations was added. The application adapter has not been repaired by this data migration. Historical code was loaded in memory: no recovered temporary kit or worktree remains. The local checkout's Git origin currently names the_symbol_game; the receipt records that observed origin.

The older hasher derives formula UUIDs from text and index, so they are unsuitable as persistent edit identities. Searching for raw LaTeX in PDF text also cannot verify mathematical layout. The newer kit already documents these limitations.

The existing paper_typing.py supplies content-bound claims and stale-review checks. It still needs distinct lemma, hypothesis and section variants and a fuller scientific type system. The application should extend these owners and repair the missing-kit route rather than duplicate their implementations.

## Five separate checks

1. **Custody:** files and spans match their hashes.
2. **Conversion fidelity:** PDF glyphs, fractions, scripts, matrices, figures and order match the restored representation.
3. **Statement fidelity:** objects, domains, assumptions and quantifiers are faithful.
4. **Mathematics:** a statement follows, has a counterexample or remains unresolved.
5. **Evidence scope:** the exact Lean theorem, calculation or citation supports this version of the claim.

Hashing establishes the first. Changed notation can be equivalent and still require a documented revision; identical notation can have different meanings in different contexts.

Next: register remaining PDF equations and complete statement boundaries, align source regions, and inspect the rendered conversion. There are still 211 pages whose source layout has not been restored. The [application retrospective](review_process_and_application_design.md) records this requirement and the reuse gap.
