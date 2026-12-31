# Paper and reference intake contracts

Version 0.1.0 is a first application contract, exercised on the supplied Nielsen manuscript. It provides reusable YAML inputs and a JSON Schema, not a deployed reviewing application or a mathematically typed representation of every assertion.

- [Paper template](paper.template.yaml): document identity, source bytes, front matter, authors, affiliations, dates, page capture, conversion status and correction requests.
- [References template](references.template.yaml): printed entries, normalized metadata, citation occurrences, source spans, corrections and support status.
- [Schema](review_input.schema.json): the structural contract for both YAML documents after parsing them as data.
- [Populated paper](../paper_intake.yaml), [populated references](../reference_ledger.yaml) and [readable intake view](../paper_intake.md): the current example.
- [Verification receipt](../paper_intake_verification_receipt.json): checks performed for this example and their limits.

The JSON/JSONL source inventories remain the owning evidence. These YAML records are explicit adapters over those inventories. Their source digests let a checker detect stale copies. A production application should generate views from a shared evidence store rather than maintain several manually synchronized catalogs.

## Metadata and corrections

Each metadata field retains `source_value`, the proposed/current `value`, its state, source-fragment identities, external evidence and a note. The states mean:

| State | Meaning |
| --- | --- |
| `unparsed` | The field has not been extracted; its value is null |
| `not_supplied` | No value was supplied within the stated inspected scope; its value is null |
| `source_stated` | The manuscript supplies this value; cited fragments locate it |
| `verified` | An identified external source supports this value for the relevant version |
| `disputed` | Competing evidence or an unresolved conflict prevents acceptance |

`not_supplied` does not mean that an identifier or fact does not exist elsewhere. Dates retain their role and precision: a manuscript date, preprint date, publication date and repository access date are different. Do not turn a month into an invented day. Authors have stable identities and explicit affiliation links; affiliation numbering and correspondence marks are presentation, not part of their names. Preserve imported identifiers, including their case.

Lookup missing identifiers and affiliations using primary records where possible. Record the query, result, version match and unresolved identity. A same-name university record does not establish that person's current enrollment or employment. A similarly titled preprint with a different page count is a candidate, not a replacement for the supplied paper. These are evidence requirements for accepting a lookup, not reasons to omit useful searches.

The proposed application front page displays the title, subtitle, version/date, DOI, authors, affiliations and source identity. Each field shows its evidence state and offers **“Something wrong? Propose a correction.”** The correction form retains the old value and asks for a proposed value, reason and supporting source. An empty field can invite information without asserting an error. Submission creates a pending record; acceptance records the decision and invalidates affected downstream checks. It must never silently edit the source PDF or convert a user's suggestion into verified metadata.

The current correction records are data for this workflow. No web form has been implemented, no author has been contacted, and `accepted_in_review` means reviewer acceptance only. Production records still need actor identity, timestamps, append-only decision history, conflict handling and access control before this becomes a multi-user application.

## Every PDF page, then every conversion check

Pin the original file's digest, byte length, page count and version before conversion. Create exactly one page record for every original page, including covers, blanks, figures, references and appendices. The immutable PDF is the retained visual source; raster images can be derived from it with recorded page, crop, scale and renderer settings. Keeping every raster permanently is not required to preserve the original page.

Each page record links its dimensions and rotation to the source digest, its exact raw-transcription range and hash, and its converted-page anchor. Raw offsets are zero-based Unicode character offsets in LF-normalized text, with an exclusive end. Source fragment identities remain separate from document line numbers. Citation columns are one-based, with an inclusive end.

Conversion acceptance requires separate checks:

1. **Custody and coverage:** every page exists once; hashes, ranges, ordering and page links agree with the pinned source.
2. **Extraction recovery:** recorded transformations recover the original extraction exactly. This detects alteration or omission of captured text, but cannot detect everything the extractor originally missed.
3. **Source reading:** inspect the original page for column order, clipped material, ligatures, equations, superscripts, subscripts, accents, matrices, tables, figure labels, arrows, captions and footnotes. Preserve explicit unresolved regions.
4. **Rendered conversion:** compare the actual rendered Markdown or export against the original page. Check formula attachment and layout, not merely a matching bag of words. Reading a TeX string is not this final rendering check.
5. **Classification:** distinguish an extraction defect, a source printing defect, a scientific error and an editorial clarification. Preserve the author’s original statement even when the review repairs it separately.

No aggregate completion flag may be true while a page has unresolved conversion issues. The populated example has all 247 page records and reversible extraction evidence, but only thirty-six pages with restored prose/formula layout. Even those thirty-six retain a pending final rendered-conversion acceptance. Existing visual inspection records are carried forward with their specific limits, not promoted to full transcription certification.

## Reference checks in both directions

Preserve every bibliography entry as printed, with exact raw fragments. Normalize title, authors, year, venue, volume, issue, pages/article number, DOI and version in separate fields. Do not silently replace a bad citation with the source the reviewer thinks was intended. Leave unidentified fields null and retain candidate identities separately.

Every occurrence records its exact token and source spans, resolved reference identities, unresolved placeholders and candidate associated claims. Numeric ranges are expanded; split-line citations retain each fragment. The schema permits numeric, author-year, footnote, DOI, URL and other occurrence styles. The current adapter has only been exercised on this paper's numeric citations; support for another style is a contract allowance, not a demonstrated extractor.

The checker must answer separately:

| Check | Required result |
| --- | --- |
| In-text occurrence → bibliography | Every recognized target resolves uniquely, or has an explicit unresolved finding |
| Bibliography → occurrences | Every entry has the correct inverse occurrence list; report uncited entries without assuming they are errors |
| Source spans | The cited token and every bibliography fragment equal the recorded source text |
| Identity and version | Author, title, year, locator and identifier refer to the intended work and edition; check corrections/errata where relevant |
| Duplicate candidates | Distinguish duplicate entries from different editions or distinct same-author works before merging |
| Claim support | Inspect the cited passage and its premises; compare it with the exact claim being made |

A reference appearing beside a claim supplies a location relationship. It does not establish that the reference proves the claim. A multi-reference bracket can contain a mixture of checked and unchecked sources. A metadata correction does not automatically change a mathematical verdict. Missing `[?]` placeholders remain visible even when adjacent numbered references resolve.

## Structural and semantic acceptance

Parse YAML with safe data constructors and reject duplicate mapping keys. Validate with the Draft 2020-12 schema, including format checking. Templates have `mode: template`; their placeholders and empty arrays must never be admitted as completed captures.

Schema validation checks shapes, types, allowed states and required evidence fields. A separate semantic checker must check unique identities, exact page coverage, file digests, source spans, author/affiliation links, reference resolution in both directions, correction targets, count consistency, stale adapters and unsupported completion flags. Neither check certifies the truth of a cited theorem or the physical model.

For this first example, schema validation and independent source comparisons were executed using installed YAML, JSON Schema and PDF libraries. Negative controls deliberately damage page coverage, source hashes, spans, links and completion states. The receipt records the results. A permanent production checker and ingestion service remain implementation work; new repository checker code should reuse the existing Rust owners and follow repository code contracts. The existing Rust DAG validator checks graph structure, not these reference or conversion semantics.

## Composition and version identities

[composition.template.yaml](composition.template.yaml) and [composition.schema.json](composition.schema.json) add persistent object identities, exact content hashes, typed coordinate records and explicit incomplete-coverage flags. The populated [composition guide](../paper_composition.md) separates the 1,636 registered math occurrences from every-equation coverage of the PDF. The [checkpoint verification](../checkpoint_composition_validation.json) checks the concrete records; the schema alone does not authenticate equations, source correspondence or scientific claims.

## Reviewer and operation provenance

[review_activity.template.yaml](review_activity.template.yaml) and [review_activity.schema.json](review_activity.schema.json) define a draft activity record for human, LLM and software review. It binds source artifacts, coordinates, exact prompts and responses, tool versions, reviewer/model identity, attempts, decisions and separate fidelity/validity checks. Unknown metadata stays unknown. The [validation record](../review_activity_template_validation.json) exercises the template; a live invocation recorder and authenticated event store remain application work. See the [whole workflow](../review_process_and_application_design.md#82-the-whole-application-is-the-accountable-path-to-that-result).

## Required reader output

The [supplied reference dissection](reference_dissection.pdf) is preserved byte-for-byte as the required presentation design. [Design conformance](../reader_design_conformance.json) records how this paper uses that structure, and [PDF validation](../reader_pdf_validation.json) binds the rendered review. The sample supplies the review method, not scientific evidence about the Nielsen paper.
