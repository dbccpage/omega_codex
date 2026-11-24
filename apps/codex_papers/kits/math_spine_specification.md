# Canonical math spine, version 1

A claim ledger records assertions, assumptions, evidence, and review scope. A math spine records the exact expressions used by those assertions. Both belong to a paper package. The presence of one does not replace the other. This contract is implemented by `paper_template/scripts/paper_spine.py` and exposed through the Paper Research application.

## Identities and representations

| Object | Identity | What changes on revision |
| --- | --- | --- |
| Paper | Persistent UUID, saved in the registry | Keep it when moving or renaming an existing paper. New packages allocate a random UUID; imported papers supply their own UUID. Existing registered identities are preserved. |
| Edition | UUID derived from paper UUID and manuscript SHA-256 | Any manuscript byte edit creates a new edition. |
| Artifact | Paper/edition binding, media type, file SHA-256 | MD, TeX, PDF, and text have distinct byte hashes. They are representations of one edition. |
| Expression | Persistent spine entry UUID and exact-expression SHA-256 | Keep the UUID for an intentional revision; change the hash. Identical expression text shares an expression ID, not necessarily a meaning. |
| Occurrence | Edition-bound AST location; PDF destination where available | Repeated expressions have distinct occurrences. Locations are edition-specific. |
| Claim | UUID, statement, kind, domain, assumptions, dependencies | Recompute the claim hash when any semantic input changes. An equation without context is not a proposition. |
| Review | Claim UUID plus reviewed claim hash, method, evidence digest, scope, outcome | A mismatched hash makes the review stale. Critical dependency failures and cycles block support. |

Source-line byte ranges cover the original UTF-8 document, including nonsemantic whitespace. Every parsed Pandoc AST node is retained and hashed. This is syntactic inventory coverage. It does not assert that every scientific claim, diagram, or meaning has been extracted correctly.

## Build contract

1. Register each inline and displayed math expression in `*_math_spine.md`. Keep expression UUIDs stable. The JSON registry binds every ordered occurrence and its inline/display type.
2. A check rejects source/spine differences, deleted or inserted occurrences, duplicate identities, and opaque raw manuscript content. It does not silently update the reference.
3. Pandoc generates TeX. Parse it again and compare every ordered math occurrence with the source, including repeated formulas. Only outer whitespace and line endings are normalized; signs, commands, grouping, interior spacing, and ordering remain significant.
4. Generate a UTF-8 text rendition retaining math delimiters and code fences. Code examples must not become mathematical assertions. Compare its ordered formulas too.
5. Compile the checked TeX in a temporary directory with shell escape disabled. Refuse missing glyphs and overflowing horizontal boxes. Add nonprinting PDF destinations to every equation occurrence.
6. Bind the resulting PDF bytes, MD, TeX, text, spine, occurrence registry, preamble, tool versions, and builder source to a receipt. `verify` refuses later mutations instead of silently resealing them.
7. Inspect PDF pages. A successful compile, named destination, extracted word, or file hash is not an independent proof that the rendered glyph structure matches the mathematical expression. `pdf_symbolic_equivalence` therefore remains `not_established`.

The gate is deliberately conservative about LaTeX notation: algebraically equivalent rewrites still require an intentional spine edit. A hash is an integrity reference, not an independent signature or proof that the recorder is trustworthy. A coordinated change to source, spine, and receipt still requires scientific review.

## Editing and ingestion

From a standalone package:

```sh
python scripts/paper_spine.py init
python scripts/paper_spine.py check
python scripts/paper_spine.py build
python scripts/paper_spine.py verify
python scripts/paper_spine.py inventory --output docs/paper_inventory.json
```

Run `init` only once. For revisions, edit the manuscript and the relevant canonical expression deliberately, then run `sync`. New expressions need new explicit UUID entries. Never regenerate the whole spine to hide an unexplained mismatch.

From the repository root:

```sh
python -m omega_engine_research_papers.use_cases.paper_spine ingest --source external.pdf --paper-id 26b89462-36b8-5662-805a-607f90611333 --output import.json
python -m omega_engine_research_papers.use_cases.paper_spine review-summary --claims claims.json --reviews reviews.json --output summary.json
```

The top-level application CLI also exposes `spine`. Import MD, TeX, text, or PDF with the same paper UUID to associate formats; this association is a supplied provenance assertion, not an automatically proven equivalence. Sandboxed Pandoc parsing prevents arbitrary TeX input-file reads. Imported PDF inventory contains page geometry and word bounding boxes. Scans need OCR; images, diagram semantics, equation recognition, and uncertain reading order remain unresolved. External inputs are never automatically compiled or executed.

## Review fractions

Report the declared denominator, weighting policy, supported/refuted/unresolved/unreviewed/stale counts, evidence methods, and critical blockers. Eighty-five supported and fifteen unreviewed claims mean 85% supported in that inventory, not 15% wrong. Multiple representations do not multiply claims. Inventory completeness, claim granularity, evidence authenticity, and checker soundness remain separate review obligations.

The current schema validates record shape, version bindings, typed failure reasons, and evidence references. It does not independently replay every referenced proof or authenticate the reviewer. A support record is a recorded assessment, not automatic proof acceptance.

## Lean 4 boundary

LaTeX syntax alone does not determine a Lean proposition. Formalization requires symbol meanings, types, domains, quantifiers, assumptions, and a reviewed correspondence to the manuscript. Store a mapping from claim hash and expression IDs to the exact Lean module, declaration, source hash, compiler version, and axiom census. A generated proposition creates a proof obligation; it does not discharge it. Keep failed, unresolved, and absent formalizations explicit; never turn `sorry` into support.

Paper 005 supplies a small concrete bridge in `docs/formalization_map.json`: the corrected finite counterexample is linked to two checked Lean declarations. This is a manually reviewed translation, not a general natural-language-to-Lean compiler.
