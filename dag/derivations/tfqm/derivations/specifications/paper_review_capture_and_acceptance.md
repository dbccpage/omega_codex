# Paper review: capture, verification and acceptance

Status: specification draft for repository publication, 2026-11-14. These are requirements for the application, not a claim that the existing checkpoint implements them. Author delivery remains explicitly on hold. Repository publication is authorized separately from scientific acceptance and delivery.

This addendum records the user's clarification after PR #644: the application's foundation is reliable document processing and accountable evaluation. Rust owns production parsing, validation, identity, storage and state transitions. Python may orchestrate research adapters and interchange. Human and model reviewers contribute proposals to that system. PFP integration and the detailed prompt workflow will be defined separately.

The existing [process retrospective and first design](../../../atlas/archive/education/complete_and_unified_gauge_theory_with_gravity/review_process_and_application_design.md) remains the historical account. Its published bytes and validation receipts are unchanged. The reference dissection remains the presentation contract. A reader matching that design is not automatically an accepted scientific review.

## 1. The result we must be able to defend

For every author-facing criticism or proposed repair, the application must answer:

1. Which exact document and passage did we read?
2. How was that passage extracted, and how do we know we transcribed it faithfully?
3. What did the author actually assert, under which assumptions and conventions?
4. Who or what proposed this finding, using which exact inputs?
5. What evaluated the proposal, what evidence resulted, and what does that evidence establish?
6. Who accepted this version, under what authority and for which use?
7. Which rendered sentence or equation communicates the accepted finding?
8. What would become stale if the source, interpretation, evidence, or decision changed?

The deliverable is a set of evaluated, explicitly scoped findings and repair proposals with recoverable history. Confidence, agreement among models, a successful parser, a Git merge and a policy exception are not substitutes for those answers. Mathematical validity and permission to publish are separate facts.

## 2. Capture the file and every page

`SourceSnapshot` must contain the supplied filename, extension, declared media type, detected format, exact byte length, SHA-256, document/version ID, acquisition event and accessible source provenance. Preserve the original bytes before transformation. A filename extension is not format validation. Missing author metadata or an uncertain document version remains unresolved; a similar online document must not silently replace the supplied file.

The current test case is:

| Field | Captured value |
| --- | --- |
| Filename | `303EA34A-D120-11F1-8256-DEFD2578C994.pdf` |
| Extension | `.pdf` |
| Format | PDF |
| Bytes | 9,657,895 |
| SHA-256 | `73456d1aac8e8d10b5e02e3981ed69017d5f8ddb4c24526a2a75f5e58e8ac2a3` |
| Pages | 247 |

Create one page identity for every page, including covers, blanks, references and appendices. Record its parent source hash, zero-based page index, one-based PDF page number, printed page label when present, geometry, crop box and rotation. Displayed page numbers are not unique identities.

Be precise about what a page hash covers. A page generally is not one contiguous range of the original PDF file. Its identity is anchored to the source snapshot and page index. An exported single-page PDF, a page raster and extracted page text each have their own derivative bytes, length and hash. A page record also has a hash under the application's versioned serialization rule. Do not describe any of those as the original page's raw byte slice.

Record the exporter/renderer/extractor version, configuration, relevant font dependencies, resolution, transformations and output artifact hashes. Equal input hashes do not guarantee reproducible renderer output unless the relevant environment is also controlled. A source PDF retained with its page map preserves the source; large raster artifacts may be regenerated when their production is reproducible and their required evidence remains recoverable.

## 3. Inventory the whole document, without inventing completeness

Every identified section, subsection, theorem, lemma, proposition, corollary, definition, hypothesis, assumption, proof, equation, table, figure, caption, citation and bibliography entry needs an occurrence record. Preserve unclassified content too. The initial inventory must account for page regions/text segments as identified content, explicitly unresolved content, or excluded page furniture with a recorded reason. Overlaps and nesting must be explicit rather than counted as accidental duplication.

Required object fields:

| Field group | Requirement |
| --- | --- |
| Identity | Stable object ID, kind, printed label, parent/child relationships and revision ID |
| Original content | Exact source/extraction artifacts, byte hashes and occurrence-specific source anchors |
| Complete extent | All relevant regions, possibly across pages; separate statement, hypotheses, proof and editorial interpretation |
| Representations | Raw text, corrected transcription, Markdown, LaTeX, parsed structure and rendered form as separate versioned artifacts |
| Context | Definitions, variable bindings, domains, conventions, units and dependent object versions needed to interpret the object |
| History | Previous version, change reason, responsible actor/activity, evidence and downstream invalidation |
| Coverage | Candidate, complete, ambiguous, missing or excluded, with an explanation and remaining obligation |

A theorem heading is not its full statement. A list of reviewer-written premises is not an exhaustive inventory of the author's hypotheses. An equation number's bounding box is not the equation's bounding box. Identical equation strings in different contexts must retain distinct occurrences. Printed numbers may repeat. Inline mathematics, unnumbered displays, aligned systems, cases, scripts, matrices and diagram labels must not disappear because they lack an equation number.

Structural parsing should be deterministic wherever the input and rules permit it. PDF layout and implicit logical boundaries can remain ambiguous. A parser may emit candidates and unresolved regions; a reviewer or model may propose boundaries. Neither high confidence nor a syntactically valid record may silently promote a candidate to a verified extraction.

## 4. Coordinates, hashes and conversion fidelity

For each source span, record the coordinate type and its owning artifact version. Text spans use zero-based UTF-8 byte offsets with an exclusive end. Editor lines and Unicode columns, if provided, are separate derived coordinates with an explicit convention. PDF regions need units, origin, page geometry, rotation and any transform applied. Multi-region objects retain their ordered region list. Printed margin lines are source labels, not text-buffer line offsets.

Every byte hash must specify its artifact. Keep raw byte hashes separate from normalized-content hashes. Canonical record hashing requires a versioned serialization rule with explicit encoding, key ordering, number handling, newline and Unicode policy. Duplicate keys and invalid coordinate ranges must be rejected. Changing the canonicalization rule creates a new version rather than silently changing identity.

PDF, extracted text, Markdown and rendered output normally have different hashes. Their correspondence is a checked relation between exact versions, not equality of hashes. Each transformation must record inputs, outputs, code/tool versions, configuration, ordered operations, omissions, warnings and unresolved regions. Retain the original representation or enough exact data to recover it; do not require or claim that Markdown can reconstruct the original PDF bytes.

Five checks must remain separate:

| Check | What a pass establishes | What it does not establish |
| --- | --- | --- |
| Byte integrity | Recorded bytes/spans match their digests | The extractor read the source correctly |
| Coverage and ordering | Required pages/regions/objects are accounted for under the declared policy | Every mathematical claim is understood |
| Source-to-extraction fidelity | The relevant reading matches the source evidence | The author's mathematics is correct |
| Text-to-Markdown/render fidelity | The accepted reading survives serialization and final rendering | The interpretation has the right assumptions |
| Statement fidelity | The reviewed proposition preserves the source's objects, domains, quantifiers and qualifications | The proposition is true |

For equations, compare signs, fraction grouping, superscripts/subscripts, accents, indices, matrices, operator order, delimiters, line continuations and attachment to surrounding claims. Compare the actual rendered conversion with the source region. A text round trip can preserve the same original extraction error. Independent extraction or OCR can expose disagreements; agreement alone is not a universal correctness certificate. Unresolved readings require inspection and an explicit decision before supporting a definitive criticism.

Preserve the author's printed equation even when it is wrong. Put a proposed correction in a separate version with a mathematical justification. An extraction error, a printing error, an interpretive ambiguity and a scientific error are different findings.

## 5. Rust's responsibilities and the boundary of model work

| Responsibility | Production owner | Acceptance boundary |
| --- | --- | --- |
| File intake, hashes, identity and safe artifact storage | Rust core | Exact bytes and declared format/version |
| Page inventory, parser adapters, span mapping and ordered transformations | Rust core using pinned tools | Coverage, explicit coordinates, unresolved extraction states |
| Structural schemas, duplicate/missing-object checks, references in both directions | Rust validators | Shape and consistency; reference support remains a separate question |
| Revision graph, stale-result detection, event history and release manifests | Rust core | No accepted result silently survives changed dependencies |
| Frozen request construction, response capture and retry accounting | Rust workflow layer | Requests and responses bound before interpretation |
| Research conversions and exploratory interchange | Python adapters where useful | Outputs enter the same artifact/check contracts |
| Scientific interpretation, candidate criticism, candidate repair | Human or model reviewer | Proposal only until evaluated and adjudicated |
| Formal proof, exact computation or other domain evaluation | Appropriate checker and/or qualified reviewer | Exact premises and actual evidence scope |
| Acceptance and author delivery | Identified, authorized decision maker | Explicit finding/release versions and purpose |

No claim is made about what percentage of total effort is deterministic. The design rule is to use deterministic code for tasks that have deterministic acceptance criteria, and reserve scientific judgment for the questions that require it. Another model's agreement is additional testimony, not an independent mathematical check by itself.

## 6. Freeze review packets before sending them

After extraction reaches the required fidelity for the material being reviewed, build a `ReviewPacket` containing the exact object versions, source regions/images, necessary definitions and assumptions, dependency versions, the question to answer, permitted outputs and evaluation criteria. Material elsewhere in the paper may be necessary; arbitrary context truncation must not erase a qualification and create a false objection. Record included and unresolved context.

Each packet has a stable ID, revision, content hash, template ID/version, complete rendered application-controlled prompt, input manifest and intended reviewer role. The draft [review-activity contract](../../../atlas/archive/education/complete_and_unified_gauge_theory_with_gravity/application_templates/review_activity.template.yaml) already provides a starting structure. Its current schema is not yet the complete admission engine specified here.

Keep extraction correction, interpretation review, mathematical challenge and proposed repair as distinguishable operations. An exploratory review of uncertain transcription must carry that uncertainty and cannot authorize a definitive finding. Detailed routing and prompt sequences are intentionally deferred for the user's next workflow definition; no PFP integration or external model dispatch is performed by this specification.

Capture the raw response before parsing it. Record provider, requested model, returned model/version when available, request ID, actual application-controlled messages and attachments, parameters, tool/retrieval inputs and results, timestamps, usage/cost when available, and failures, retries or substitutions as separate attempts. Inaccessible backend metadata remains unknown with a reason. Retain the reviewer's stated rationale and checkable derivation; this does not require access to a model's private internal reasoning or hidden provider instructions. Never capture credentials.

## 7. Evaluate and authorize each finding

A `FindingVersion` must bind the original passage, accepted transcription, exact proposed criticism or repair, assumptions, source/dependency hashes, supporting and contrary evidence, checker results, remaining obligations and the proposal's origin. A claim such as "the paper is wrong" is too broad to admit without a precise target.

Evaluation must establish that the evidence addresses that target. A counterexample must satisfy the target's hypotheses. A formal proof must prove the stated proposition under the recorded assumptions. An exact numerical replay must disclose units, input/calibration provenance and comparison rules. A citation must be the intended work and version, and its cited result must actually support the use made of it. A valid local result does not establish the full physical interpretation.

Use separate evaluation and decision states, rather than one overloaded "approved" flag:

- Evaluation: `not_evaluated`, `supported_with_scope`, `refuted`, `inconclusive`, `blocked_on_source`, or `stale`, with evidence and limits.
- Decision: `unreviewed`, `accepted_for_stated_use`, `rejected`, `superseded`, or `revoked`, with an identified decision maker.
- Delivery: `internal_draft`, `ready_for_author_review`, or `released`, bound to an exact release manifest.

These proposed states need an explicit transition policy in the implementation. Hash/schema consistency is necessary but cannot grant a substantive evaluation or decision state. A model response cannot grant its own acceptance. The decision maker may accept a repair as a supported proposal without asserting that the author agrees or that the revised physical theory is established.

An acceptance event must include actor identity, actor role and authorization basis, decision time, purpose, exact finding and evidence-manifest hashes, reason, conditions, and known limitations. Keep contrary evidence and rejected attempts. Later decisions append history; they do not overwrite earlier decisions. An upstream change marks affected downstream findings and releases stale. Revalidation produces a new record; it does not rewrite the historical check as though it ran on new bytes.

Hashes alone do not authenticate who approved an event. The production system needs authenticated actors, scoped permissions and a verifiable decision log; signed manifests or trusted checkpoints can anchor history where required. A hash chain without a trusted head does not by itself prevent replacement of the entire history. Public redactions need their own derivative hashes and manifests; retain authorized originals under appropriate access controls.

## 8. Release the dissection only from the accepted evidence set

The final reader must follow the supplied design and be generated or reconciled against a frozen evidence set. Bind material sentences, quoted source passages, equations and repair recommendations to the relevant finding versions. Generated prose must not add stronger claims than the evidence licenses. Inspect the final PDF for transcription and rendering defects, independently of checking the underlying Markdown.

The release manifest binds the source snapshot, inventory/coverage version, accepted findings, evidence, prompt/attempt history available for audit, decision events, template version, Markdown and PDF hashes, and open obligations. A final authorization must identify the release manifest and intended recipient/use. Approval of repository code policy or permission to merge a checkpoint does not grant scientific acceptance or permission to send it to the author.

Block author delivery when a material criticism depends on unresolved transcription, an unreviewed statement translation, insufficient evidence, stale dependencies, or missing required acceptance. A scoped interim review may explicitly list unresolved questions, but must not advertise them as demonstrated author errors or imply complete-paper certification. Unavailable historical metadata must stay visible and prevent any claim of complete provenance; it cannot be filled in retrospectively by guesswork.

Reconstruction must preserve valid original results, show each changed assumption/conclusion, retain the original target, and identify every downstream obligation introduced by the repair. A scientifically attractive proposal remains a proposal until its stated evaluation is complete. The goal is defensible, inspectable findings, not an unsupported global guarantee that the paper or review contains no errors.

## 9. What the present checkpoint still lacks

The published checkpoint captures all 247 pages and many source/review records. Mathematical layout restoration covers 36 pages; 211 remain. Even the restored pages retain a final rendered-conversion acceptance obligation in the intake contract. The composition registry's 200 named-heading candidates are not complete captured theorem/lemma statements. Its 1,636 registered math occurrences are not an inventory of every original PDF equation.

The original file hash and the reported checkpoint inventories can be checked. They do not establish whole-paper extraction fidelity, exhaustive hypotheses, independently reviewed statement translations, or final acceptance of every criticism. Configured session model/provider were recovered, but complete per-finding historical requests, backend versions and authenticated reviewer decisions are not available. No production Rust ingestion/state-transition service, independent scientific review programme or author-release authorization is claimed.

The next work must close these specific obligations in the declared scope before delivery. It must not infer completion from the size of the evidence folder, the number of Lean declarations, an appealing PDF, or the fact that the checkpoint was merged.

## 10. Implementation acceptance cases

Before treating this specification as implemented, demonstrate these outcomes with held-out clean and defective examples:

| Case | Required outcome |
| --- | --- |
| A blank page, appendix or figure-only page is omitted | Coverage refusal identifies the missing page/region |
| A theorem heading is captured without its statement or hypotheses | Candidate remains incomplete; no complete-theorem claim |
| A fraction bar, minus sign, exponent or matrix entry changes during conversion | Fidelity check exposes the changed reading and blocks dependent criticism |
| A formula is omitted, duplicated or reordered without changing another formula | Occurrence/ordering checks detect it; repeated legitimate occurrences remain distinct |
| An assumption is inherited from an earlier section | Packet includes it or records unresolved context; no silently weakened target |
| A coordinate moves but the text hash is reused | Span-to-artifact verification rejects the mismatch |
| A citation resolves but does not support the cited claim | Pointer check passes; support evaluation records the distinct failure |
| A model returns convincing prose without adequate evidence | Response is retained; no supported/accepted finding is granted |
| A checker is valid for a finite model only | Finding and reader retain that exact scope |
| A source premise changes after acceptance | Dependent finding and release become stale; prior history remains recoverable |
| A response is malformed or a retry uses a different model | Preserve separate attempts and actual identities; no silent substitution |
| An actor lacks authority or an approval points to different bytes | Decision admission fails |
| An accepted equation is damaged in the final rendered PDF | Publication check blocks delivery despite correct source Markdown |
| An unchanged accepted package is reopened | Replay reproduces deterministic checks; judgments are inspectable, not falsely called deterministic proofs |

The first end-to-end acceptance exercise must trace one source equation, one complete statement with its hypotheses, one citation and one proposed repair through capture, conversion, evaluation, decision and reader rendering. The worked equation case now demonstrates capture and scoped numerical evaluation, with preserved failed attempts and a source-bound historical Lean run. Its decision remains unreviewed and delivery is held. It does not complete the statement, citation, independent fidelity, authorization or full-reader acceptance exercises. Broader coverage and held-out papers remain required.

## 11. Frontend option: formalize and check my paper

Record this as a proposed service option, not an implemented or currently purchasable product. The customer can request an evidence review, Lean 4 formalization of selected claims, or a scoped formalization programme for the supplied paper. Avoid promising to "finish" a paper: the intake must identify what finishing would mean for the requested claims and artifacts.

The frontend should collect:

- The exact source version and requested sections, claims or equations. A whole-paper request still needs an inventory and an assessed work scope.
- Requested Lean 4 deliverables: faithful statement translation, named assumptions, proofs where obtained, counterexamples where found, and explicit incomplete obligations.
- Executable-check preference: Python, Rust, or both. This selects delivered checks and supported execution paths; the production application's validation and evidence core remains Rust.
- The permitted relationship to the original claim: retain it verbatim, propose a repaired statement separately, or evaluate customer-approved additional assumptions. Never quietly weaken a false claim to manufacture a passing proof.
- Acceptance criteria, available expert review, budget and stopping conditions, estimated work/cost, and approval for any scope expansion. Keep actual usage, failed attempts and cost visible.
- How results may be reused: project-private by default; separate permission for cross-project examples, benchmarks or shared improvements. Owning a parser improvement is different from permission to publish a customer's paper or data.

The scope assessment can return `provable_under_stated_assumptions`, `conditional_on_additional_assumptions`, `counterexample_found`, `ambiguous_statement`, `missing_definition`, `unsupported_physical_bridge`, or `not_completed_within_scope`. A compilation success never substitutes for statement correspondence. Lean proves a proposition in its recorded formal setting; it does not establish an empirical premise merely because that premise was formalized as an assumption.

Show the original and formal statements together, with an explanation of every supplied assumption and change. Python and Rust checks must bind to the same claim version as the Lean result. Their agreement is meaningful only with the shared assumptions and implementation dependencies disclosed. Payment buys the contracted investigation and evidence artifacts; it cannot predetermine a successful theorem or physical conclusion.

The intended Omega Engine/PFP integration is a future execution adapter for these contracts. It must preserve source identity, exact packets, attempts, evaluations and authorization rather than replacing them with an opaque agent result. No such integration or customer-facing interface is built by this specification.

## 12. Learning from work must produce evaluated system changes

The user's objective is that useful work improves Omega Engine's reasoning and maintenance capabilities. Record that as a product objective with measurable evidence. Merely spending model tokens, storing transcripts or obtaining a pleasing review is not evidence that the system improved. This case does not establish autopoiesis or general self-improvement.

Every completed case may propose a `CapabilityChangeCandidate`: a parser repair, a stricter source check, a reusable proved lemma, a numerical checker, a prompt or workflow change, a failure detector, or a resource-efficiency improvement. It must include the originating case/version, observed defect or opportunity, minimal reproducer, proposed change, applicability limits, clean controls, independent/held-out examples, expected benefit, privacy/reuse permission and affected dependencies.

Use an explicit lifecycle:

**observed issue -> candidate change -> isolated evaluation -> authorized promotion -> monitored use -> rollback or revision.**

Compare the candidate with the previous capability version. Measure relevant error detection, false objections, source fidelity, valid cases rejected, review usefulness, latency, memory and cost. Preserve failed and inconclusive experiments. A case used to design a new rule is not its held-out confirmation case. Formal lemmas enter a versioned proof library with their assumptions and scope; they do not turn into evidence for unrelated physical claims.

Production adoption requires a separate authorization binding the candidate bytes, evaluation evidence and rollback target. Automating maintenance later requires explicit permitted-change scope, resource limits, monitoring and a recoverable prior version. The current assistant may propose improvements; this example does not grant it authority to rewrite Omega Engine or promote a new capability autonomously.

For the [single-equation worked case](../../../reviews/nielsen_equation_case_20261114/README.md), the initial lessons are candidates concerning margin-number contamination, typographic delimiter handling and split visual lines. They remain case-derived candidates until tested on independent documents. The detailed customer options and learning records are saved with that case. The [previous local specification](../../../reviews/nielsen_equation_case_20261114/product/specification_before.md) is retained to make this extension inspectable.

## 13. Requirements learned by reviewing the worked case

The initial verifier accepted a missing final receipt and did not compare reported finding numbers with its recomputed answer. Both false passes were reproduced in an isolated copy. The [review record](../../../reviews/nielsen_equation_case_20261114/review/review_findings.md) distinguishes those baseline failures from repaired checks.

An application implementation must:

1. Validate the finding itself against evaluated outputs: intervals, units, uncertainty comparisons, rounding and decision state. Rehashing a false finding must not make it supported. Hash verification alone only answers whether bytes match a recorded digest.
2. Require the final receipt and compare its contents with a fresh replay and the exact manifest. Missing, stale, malformed or contradictory receipts fail. Verification must not create the receipt it is supposed to check.
3. Reject duplicate JSON keys, nonfinite numeric values, path traversal, linked artifact paths, duplicate object IDs, invalid spans and unsupported syntax. Bound work before arithmetic expansion, including cumulative exponents rather than only each written exponent.
4. Preserve the complete comparison: the computed quantity, reference quantity, uncertainty, root convention and surrounding qualification. Reading only the last argument of a comparison call is inadequate.
5. Keep historic inputs with their original checks. An old receipt for version 1 cannot be rebound to repaired version 2 merely by recomputing hashes. Preserve failed versions and append a repair record. A published commit or another trusted checkpoint must anchor custody; the local archive digest is not an authenticated user signature.
6. Test demonstrated false passes, clean controls and malformed inputs. Record the exact checker and harness versions, commands, exit codes and outputs. Regression cases developed from this paper are not held-out evidence of general reliability.
7. Treat the send-to-author hold as a separate checked record. Code publication, a passing checker and a supported numerical finding cannot clear that hold.

The repaired Python demonstration checks one fixed case using its pinned original archive. Its source text spans are replayed against preserved extraction, and a separate recorded PyMuPDF replay checks those two pages against the original PDF. The default verifier does not rerun the PDF renderer or Lean compiler. Its archived visual inspection is assistant testimony, not automated semantic equivalence of PDF, LaTeX and Lean. The frontend, Rust ingestion service, authenticated approval service, full-paper parser and production capability promotion remain proposed work.
