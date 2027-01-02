# Republication and paper typing review — 2026-10-16

Scope: finite-obstruction papers 003 (representation abundance), 004 (role non-impersonation), 005 (authority gap), and 013 (operator lifts), together with the publication kits and the Paper Research ingestion, review, and rebuild paths. Changes are prepared locally; no external publication has occurred.

## Scientific corrections

| Paper | Correction | Remaining scope |
| --- | --- | --- |
| 003, 2.2.0 | Disambiguated rational-valued versus exact cochains; aligned finite domains and strict local-check hypotheses; separated property identification from candidate identification. | Candidate-family completeness and authenticity of measurements are admitted; supporting Lean lemmas do not formalize the entire manuscript. |
| 004, 1.3.0 | Universal descent is vacuously true outside an observation map's image; operational use needs an inhabited fiber. Restricted constructor correspondence, exception propagation, and finite evidence factorization to their actual domains. | Pure exception bind does not establish rollback, token unforgeability, or necessity of six roles. |
| 005, 2.1.0 | Former Lemma 7.1 was false: zero NGD need not imply boundary information factorization. New Proposition 3.1 proves the conditional-probability statement. Example 3.4 refutes the stronger necessity claim in Python and Lean. Restricted backlog claims to their accounting assumptions. | No universal deployment law, institutional authenticity theorem, or automatic truth certification. |
| 013, 2.1.0 | Completed the fixed-mass sign-selection proof and its continuity step; qualified numerical-stability claims. Removed an inherited false citation: arXiv:1302.6609 resolves to “Group Actions on Banach Spaces,” not the listed Ricard work. | Real-vector and topological arguments are written proofs; the Lean package verifies narrower integer/rational identities. |

## Detailed kit and application findings

1. The existing composition hasher derived formula UUIDs from formula type, context index, and formula text. Inserting text could change identity, and editing an expression conflated identity with content. Its TeX de-duplication could collapse repeated occurrences. The new spine separates persistent expression identity, expression hash, edition, and occurrence.
2. Searching PDF-extracted text for raw LaTeX is not equation verification: extraction drops syntax and spatial information. The new builder checks MD/TeX/text expression sequences, compiles fresh, binds exact PDF bytes, and records named destinations. Independent PDF symbolic equivalence remains unresolved.
3. Rebuild discovery originally did not know math spines. The edition, rule context, 52-gate, and paper-review discovery paths now exclude them. Legacy artifact builders in these four packages delegate to the canonical builder.
4. The edition rebuilder could retain an existing PDF when its extracted text matched a new compilation. Images, glyph positioning, and rendering can change without changing extracted text. It now compares PDF bytes. Spine-enabled editions also invoke the canonical receipt verifier.
5. Existing claim status models conflate review outcome with proof method and can treat a mechanized label as proof coverage. The new typed records keep outcome, method, content binding, domain, assumptions, evidence, and failure reason separate. They do not automatically authenticate evidence.
6. The line-based Markdown ingestion model is not complete semantic extraction. New ingestion preserves parsed nodes and source coverage; PDF import preserves page/word coordinates and explicitly reports its extraction limits. All imported elements begin unreviewed.
7. A single “correctness” percentage would obscure denominator selection, claim splitting, repeated representations, unreviewed content, and fatal dependencies. The implemented summary uses one count per declared claim, rejects duplicates, withholds stale reviews, and reports transitive critical blockers and support cycles separately.
8. The repository has conflicting historical guidance about retaining claim ledgers. The user's explicit requirement governs this revision: ledgers remain, alongside the new spine. The spine is not a replacement claim registry.
9. Existing packaging gates check file presence and heuristic witness naming. These checks are useful release-envelope checks but do not validate a witness's mathematics or prove PDF parity by themselves. The new conversion and scientific checks are additional obligations.
10. Standalone release logic has stronger adversarial integrity checks in paper 003 than in the other packages. Those protections are preserved; package-specific verifiers are extended with spine checks rather than replaced wholesale.

## Implemented typing boundary

`domain/models/paper_typing.py` defines artifact formats, typed claims, content-bound reviews, evidence methods, and failure reasons. `use_cases/paper_spine.py` exposes the canonical kit implementation plus review-summary validation. The CLI supports package checking/building, external MD/TeX/text/PDF inventory, and explicit review fractions.

The inventory contains every parsed node and original source line, not a guarantee that every semantic assertion has been recognized. Current automatic statuses are unreviewed. Existing claim ledgers retain human-readable proof scope. Full claim segmentation, citation entailment checking, image/OCR mathematics, independent PDF formula recognition, empirical evidence replay, and general Lean elaboration remain future work; no completed implementation of those capabilities is claimed.

## Publication history

The repository already contained dated October 8 and October 10 release archives, followed by October edits. This establishes recent local preparation and contradicts treating May as the last known local revision. It does not establish when a public deposit occurred. Public Zenodo API reads for the four repository-declared record IDs were attempted on October 16 and blocked by the environment's HTTP tunnel with 403 Forbidden. “Not published since May” therefore remains unverified. Existing identifiers are retained as prior-record relationships, not assigned to the new editions.

The current deliverables use the requested preparation date, 2026-10-16. A new public DOI must come from the eventual repository deposit workflow; this task does not mint one.

## Validation record

The sibling `republication_validation_2026-10-16.json` records actual final checks and artifact counts. It distinguishes Python regression tests, Lean builds and axiom censuses, source/format binding, archive verification, deposit preflight, and visual page inspection. None substitutes for the others or establishes whole-paper truth.

See the [canonical spine specification](../../omega_engine_atlas/_kits/math_spine_specification.md) for the data contract, commands, and Lean boundary.

## Full republication checklist

The separate 52-point Stage Ω checklist was also run. Its ledger-ID parser rejected existing identifiers such as C1 and C01 solely because they lacked hyphens; this compatibility defect is fixed with duplicate-ID regressions. Each ledger now contains exact executable test entry points. Paper 003's proposed educational demonstrations are explicitly future work and do not advertise a shipped notebook.

The recorded checklist reports BLOCKED, with 24 PASS, 23 NOT_VERIFIED, 5 NOT_APPLICABLE, and zero FAIL results per paper. Its independent semantic-review, execution-evidence acceptance, external-record verification, and author-authorization channels do not become PASS merely because an imported receipt says PASS. Actual tests, Lean builds, fresh rendering, visual inspection, and extracted-archive verification were performed and supplied as content-bound evidence. This establishes prepared, locally verified packages; the checklist status does not identify a failed PDF or ZIP build. Coverage thresholds and the full lint/type-check suite were not measured. Bibliography verification is partial: the checked arXiv identifiers and the blocked Zenodo lookups are recorded, and a complete citation-entailment audit is not claimed.

After that snapshot, the author explicitly authorized committing, pushing, opening a PR, and merging the prepared changes, and stated that Zenodo publication will be performed manually. The recorded evidence is retained unchanged; repository integration and manual publication do not establish the remaining independent review predicates.
