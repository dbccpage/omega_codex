# From one paper to a reviewing application

**Working draft. Finalization waits for completion of the manuscript audit.**

This document is the requested final retrospective and first application-design draft in preparation. It will explain what we did to Jennifer Lorraine Nielsen's 247-page manuscript, what worked, what failed, and what should become reusable machinery. “Omega Engine” and “Anomalon paper reviewing application” identify the intended direction; neither is an official product name established here.

The present account is anchored to the audit checkpoint with inventory SHA-256 `6429251b752d00e1bdf3335be133bef102674ede9d16832ceb3e0a75dc53e4bb`. It describes work already evidenced at that checkpoint and marks proposed application features separately. The later intake/reference-template addition is recorded in [its own verification receipt](paper_intake_verification_receipt.json); the original checkpoint remains historical. Final counts, outcomes and retrospective judgments must be refreshed when the audit ends.

## 1. What we started with and what we produced

We started with a PDF, a request to examine every claim and price every assumption, and a 13-page example of dissection followed by reconstruction. We treated “MP” as a request for a Markdown reading edition. The example supplied the presentation method: what the paper shows, assumes and claims; sentence-level examination; imported machinery; explicit calculations; a repaired reconstruction; and answerable questions for the author.

We did **not** turn the whole paper into a fully typed YAML object. The actual intermediate records are predominantly JSON and JSON Lines, accompanied by Markdown, Lean source, existing Rust programs and execution receipts. Some Lean contract companions have a YAML filename and JSON-formatted contents. Serialization is not mathematical typing: a field called `statement` does not certify the statement's meaning, and a field called `proof` would not make its contents a proof.

The subsequent intake pass added actual schema-validated [paper YAML](paper_intake.yaml) and a separate [reference YAML ledger](reference_ledger.yaml), with [reusable templates](application_templates/README.md). These structure metadata, page custody and bibliography relationships. They do not turn the mathematical prose into checked types or complete the paper review.

The main products at the starting checkpoint were:

| Product | What it contains | What it establishes |
| --- | --- | --- |
| [Preserved PDF](303EA34A-D120-11F1-8256-DEFD2578C994.pdf) and [manifest](source_manifest.json) | Original source and identity | Which document the review concerns |
| [Raw transcription](source_transcription.md) and [source units](source_units.jsonl) | All 247 pages; 11,394 source fragments with coordinates | Traceability to extracted text, with extraction limits |
| [Reading edition](source_edition.md) and [map](source_edition_map.json) | Cleaned page presentation, reversible transformations and separate editorial readings | A working Markdown edition, still awaiting some mathematical layout repairs |
| Twenty-three claim ledgers | 3,852 provisional assessments, including visual-only assertions | Initial coverage and recorded judgments; final atomic completeness remains open |
| [Source graph](source_dependency_graph.json) and [condensed graph](claim_dag.json) | Asserted relationships, references, decomposition and qualified reference cycles | Structural organization; graph acceptance is not scientific validity |
| Twenty-nine bound Lean modules | 479 printed declarations, including definitions and reused results | The statements and assumptions in the individual receipts, with their actual scopes |
| [Rust numerical replay](calibration_source_build_receipt.json) | Fresh compilation and exact interval evaluation of supplied appendix formulas | Numerical evaluation under supplied inputs |
| [Reader review](dissection.md) and [evidence guide](reader_evidence_guide.md) | Dissection, repair costs, surviving results and reconstruction | A working explanation for a reader, not yet the finished publication artifact |

## 2. The work we actually did

**Preserve and locate.** We retained the source bytes, recorded their digest, extracted page text, assigned source-fragment identities and checked the coordinate mappings. This made it possible to distinguish a source error from an extraction error or a reviewer error.

**Repair the reading representation.** We removed page furniture and marginal line numbers with recorded evidence, recovered misdecoded embedded-font glyphs, and added separately identified mathematical and figure readings. The font pass normalized 759 glyph pieces into 653 symbols. It did not finish every fraction, script, matrix, accent, underbrace or figure layout. The raw extraction remained intact.

**Normalize the intake and audit references.** We added explicit title, subtitle, date, author, affiliation and identifier fields with provenance, plus a record for each original page. We imported the 265-entry bibliography and 439 exact citation occurrences into a separate YAML ledger. All 720 recognized numbered targets resolve; four occurrences still contain question-mark placeholders. Field normalization is partial for three entries and pending for 262. Existing targeted source checks remain linked to their owning evidence. We separated citation matching, source/version identity and actual support for a claim, and preserved printed errors beside correction records.

**Find and assess claims.** We started from named statements, then added prose, equations, table cells, captions and visual assertions. We recorded the source span, a statement, premises where identified, verdict, reasoning, repair cost and formal scope. The contact/transport continuation exposed supplied inputs and unpaid steps for all 44 assessments on pages 50–55. A mapped fragment can still contain several claims requiring further decomposition.

**Separate relationship types.** We recorded the paper's relationships without treating every citation or “therefore” as a valid implication. The raw source graph retains two qualified reference components. A separate condensation passes the existing Rust DAG validator. Preserving that distinction avoids silently deleting inconvenient source relationships merely to obtain an acyclic result.

**Reconstruct and challenge the mathematics.** We checked definitions, signs, factors, dimensions, operator types, quantifiers and claimed uniqueness. We looked for a smallest informative counterexample and then asked what additional hypothesis would repair the claim. The fixed-metric connection example is useful because it supplies both the obstruction and a compatible-metric repair.

**Formalize the applicable statement.** We reused existing Lean results and added modules where a concrete proof obligation justified them. The check included actual declaration statements and their axiom dependencies. Some results concern finite matrices; others concern all polynomials, real derivatives, coordinate models or conditional structures. These are different scopes, not interchangeable units of progress toward a whole physical theory.

**Replay numerical claims.** We reused the existing Rust owner code and adapter, then completed a fresh dependency build rather than relying only on a cached binary. We compared formula evaluations with the manuscript's supplied experimental intervals and distinguished calibration from prediction. This did not prove the physical derivation of the formulas or the full numerical algorithms in Lean.

**Reconcile and explain.** We linked the evidence into the reader draft, corrected stale assessments, checked bindings and links, preserved prior records, and removed temporary test material. This was an iterative process. We did not execute one already-integrated, automatic reviewing pipeline.

## 3. The operants: reusable review actions

Here “operant” means an action that transforms an identified input into a review result while preserving stated constraints. The following is a proposed operation catalogue extracted from the work. It is not a verified mathematical operad or an installed application registry.

| Operation | Input → output | Check required before reuse |
| --- | --- | --- |
| Capture source | Document bytes → immutable source identity | Digest, length, page count, version provenance |
| Extract and anchor | Source → text/visual fragments with coordinates | Round trip to source; unresolved reading states retained |
| Repair transcription | Anchored fragment + layout evidence → revised reading | Evidence for the correction; original bytes remain recoverable |
| Decompose assertion | Source span → candidate atomic claims | Quantifiers, qualifications and conjuncts preserved; parent/child map |
| Price assumptions | Claim + context → supplied/required/open conditions | No missing premise silently inserted into the author's statement |
| Resolve convention | Formula + conventions → explicit interpretation | Signs, units, normalizations and domains checked together |
| Type-check mathematics | Objects + operations → valid composition or obstruction | Degree, dimension, scalar field, domain and codomain agree |
| Normalize paper metadata | Pinned front matter + primary lookup evidence → provenance-bearing fields | Preserve source values, distinguish missing from unparsed, and avoid same-name identity assumptions |
| Reconcile references | Citation spans + printed bibliography → forward/inverse links and unresolved findings | Exact spans, unique targets, ranges, split citations, placeholders and version distinctions |
| Check citation support | Claim + exact reference/version → support boundary | The cited result actually entails the claimed step under matching hypotheses |
| Reconstruct derivation | Claim + premises → candidate proof or residual | Every step licensed; residual obligations remain explicit |
| Challenge claim | Candidate → counterexample/near miss/control | Witness satisfies the target's hypotheses and contradicts its conclusion |
| Propose repair | Failed claim + obstruction → replacement and price | Changed hypotheses and conclusion displayed; original target preserved |
| Verify formally | Source-bound proposition + proof → checked declaration | Exact statement, source/toolchain pins, exit status and axiom audit |
| Replay numerically | Formula + supplied inputs → exact values/intervals | Owner reuse, arithmetic and calibration provenance; comparison policy |
| Check global consistency | Local findings + full claim network → conflicts/coverage gaps | Local green checks do not conceal an unmet global requirement |
| Reconstruct reader account | Accepted findings + limits → dissection and repair narrative | Every material sentence follows its evidence; positive results retained |
| Record lesson | Observed failure + valid controls → proposed guard or workflow change | Held-out evaluation before automatic use; false-positive cost measured |

Each occurrence needs its own source identity, input and output types, hypotheses, permitted effects, checker identity, cost record, failure class and remaining obligations. Two operation names composing syntactically is not enough. A “finite counterexample” output cannot enter a port requiring a theorem for all dimensions without an explicit bridge.

## 4. What the paper did well, and where it failed

These are judgments about the manuscript's arguments, not the author's ability or biography. The completed retrospective must reconcile them with the final audit.

**Results worth retaining.** The paper gives enough explicit formulas and intermediate claims to permit detailed checking. Several conditional constructions and algebraic calculations survive. The [interaction review](action_interaction_review.md) retains the checked gauge coefficient groups. The [prequantization review](prequantization_review.md) preserves the displayed identity once conventions are fixed. The conditional classification core and compatible Hopf constructions deserve their proper scope rather than blanket dismissal.

**Recurring failures.** The paper repeatedly moves from a useful representation to a uniquely selected physical model; from a supplied metric or connection to a claim that no choice was made; from topology to a particular pointwise curvature or spectrum; and from local algebra to stronger global or empirical conclusions. Some formulas have degree or operator-type problems. Some numerical comparisons inherit calibration or uncertainty assumptions that are not priced adequately. The [reader review](dissection.md) identifies concrete instances rather than treating these patterns as evidence by themselves.

**What a repair should preserve.** Keep valid local calculations and conditional results. State the extra metric, action, symmetry, domain, physical identification and empirical input where each first enters. Rebuild the downstream argument from the repaired statement. A weaker theorem can be a valuable scientific result, but it does not retroactively prove the original stronger claim.

## 5. What our review did well

1. **It preserved custody.** The source, transcription transformations, assertions, formal statements and numerical checks can be traced separately.
2. **It corrected its own reading risks.** The PDF's \(i/\hbar\) and \(\hbar/2\) were preserved after extraction obscured their fraction bars. Those are not author errors.
3. **It retained positive findings.** The prequantization and gauge-coefficient results prevent a review from becoming a one-way search for defects.
4. **It priced repairs concretely.** The connection example shows both failure under a fixed metric and success under a chosen adapted metric. It explains what changes and what that change buys.
5. **It distinguished evidence scopes.** Polynomial-domain operator proofs, finite matrix witnesses, written geometric bridges and physical assumptions remain separately labeled.
6. **It reused owners.** Existing Rust and Lean material supplied much of the machinery; the fresh Rust build addressed a reproducibility gap without creating another numerical implementation.

## 6. What our review did poorly or inefficiently

**We allowed coverage machinery to get ahead of semantic closure.** All pages acquired initial mappings before all compound claims, citations and source layouts were fully resolved. The application must expose those as separate completion dimensions from the beginning.

**Our claim schema was uneven.** Earlier premise arrays could be empty without clearly saying whether the assertion had no premises, the premises were inherited, or the review had not found them yet. The explicit contact assumption audit repairs that ambiguity locally. It does not fix every ledger.

**Too much state was maintained through repeated prose and receipt updates.** At the starting checkpoint, the inventory bound 230 local artifacts totaling 96,795,927 bytes. Of those, 128 filenames contained “receipt,” totaling 32,203,837 bytes; twelve contained “revision,” totaling 28,256,275 bytes. These filename categories overlap and are not additive. They show a substantial evidence-management burden, not proof that every receipt was unnecessary. A shared evidence store and generated views should reduce duplication while preserving history.

**The process was expensive without a controlled efficiency evaluation.** The app's active-goal counter reported 7,171,455 tokens and 61,993 seconds at the retrospective's starting snapshot. These counters are not dollar cost, human effort, a comparison with another reviewer, or a quality score. We did not establish an optimal review strategy. The application needs per-operation costs and stopping rules, especially for repeatedly revisiting already-settled bindings.

**Formal progress was easier to count than global progress.** A growing number of checked declarations can obscure the remaining gap to the original claim. The application should report the proposition actually covered, not reward declaration count. It should explicitly expose an unformalized manifold bridge even when its coordinate calculation passes.

**The reader artifact arrived after substantial machinery.** A maintained reader outline and a few representative completed sections earlier in the process would have tested whether the eventual result matched the supplied dissection example. The checkpoint now supplies a visually checked, 16-page dissection in the required design; scientific completion remains separate from presentation completion.

**Independence remains limited.** Kernel checking independently verifies a formal derivation from its declared premises; it does not independently certify our reading of the author's claim. Reviewing and formalizing in the same ongoing process can share interpretation errors. The application needs independent statement-fidelity review and clean controls, not just another run of the same checker.


**Checkpoint correction to our own process.** On resuming this work, validation of
supporting code took priority before the supplied reader design was rechecked.
That was the wrong ordering. A broader repository test was also started and then
cancelled when the user restated the single-paper scope. The source-specific
proof and numerical checks were completed, but no result is claimed for the
cancelled broader test. At publication, the two mandatory repository checks were run separately: their actual outcomes and the unchanged baseline atlas defects are retained in [the commit-check receipt](checkpoint_commit_gate_validation.json) and [baseline comparison](checkpoint_atlas_baseline_evidence.json). The application should load the required output design
at intake, show a representative completed section early, and require an explicit
scope reason before expanding validation beyond the paper's evidence.

The PDF's initial typesetting attempt failed because a header invoked hyperlink
configuration before the package was loaded. That failed attempt is retained in
the rendering evidence; the subsequent rendered pages were visually inspected.
These are reviewer/tooling defects and should not be confused with defects in
the author's paper.

## 7. First application design

The application should turn a paper into a navigable argument with explicit evidence and repair alternatives. Its basic screen should show the source passage, the proposed reading, the atomic claim, its dependencies, the evidence boundary and the cheapest informative next action. A reader should be able to move from a criticism back to the exact source and forward to a proposed repair.

The proposed canonical records are:

| Record | Required meaning |
| --- | --- |
| `SourceSnapshot` | Immutable document/version bytes and provenance |
| `SourceSpan` | Page/region/text coordinates plus extraction confidence and unresolved layout |
| `Claim` | Original wording, normalized statement, quantifiers, objects and source spans |
| `Assumption` | Supplied, imported, required, disputed or unresolved; location and downstream use |
| `Relation` | Citation, claimed implication, checked implication, decomposition or comparison, with scope |
| `ReviewAttempt` | Operation, inputs, candidate, checker results, cost and lineage |
| `Evidence` | Written proof, formal declaration, computation, experiment or primary-source import, with pins and limits |
| `Repair` | Original target, altered premises/conclusion, justification, price and invalidated dependents |
| `OpenObligation` | Exact missing dependency and what observation would resolve it |
| `ReaderArtifact` | A generated account of current findings with sentence-to-evidence bindings |

JSON or YAML can serialize those records. The substantive typing belongs in their contracts and checkers. A mathematical type such as “real one-form on a three-manifold” must not be reduced to an arbitrary string that merely passes a JSON schema.

Proposed architecture:

```mermaid
flowchart LR
  S[Source and reading evidence] --> C[Claims and assumptions]
  C --> Q[Obligation queue]
  Q --> P[Typed review proposal]
  P --> H[Independent host checks]
  H --> E[Evidence and attempt history]
  H --> R[Repair or challenge]
  R --> P
  E --> V[Reader and graph views]
  E --> G[Global completion audit]
  G --> Q
```

The queue should prioritize expected downstream impact and information gained per cost. It should distinguish a missing source, an unresolved convention, a likely false implication and an expensive theorem. A failed check should identify the failed requirement without silently weakening it. Repairing an upstream assumption should invalidate affected downstream findings until they are rechecked.

The application should maintain a coverage vector: source transcription, atomic decomposition, assumption accounting, citation support, proof/computation scope, empirical support and reader presentation. There should be no single “percent proved” produced from page, claim or theorem counts.

### Intake, correction and conversion contract added after the first draft

The user identified reference checking and conversion fidelity as mandatory application operations. The [version 0.1.0 contract](application_templates/README.md) now supplies two reusable YAML templates and a Draft 2020-12 schema, exercised on this manuscript. The [readable intake view](paper_intake.md) previews the front page: source-stated metadata, missing identifiers, version scope and a per-field correction invitation. Author affiliations remain source statements unless verified; a similar-name university result cannot establish current academic status.

Each correction retains the source value, proposed value, evidence and decision state. The workflow should expose “Something wrong? Propose a correction” on the web front page, preserve the source file and invalidate dependent findings when a correction is accepted. The current work creates the data contract and example records. It does not deploy a web form or contact the author. Production actor/timestamp history, concurrent decisions and access control remain to be built.

All 247 source pages have manifest entries with byte-pinned source identity, geometry, exact extraction ranges, conversion links and open issues. Reversibility of extraction does not prove that extraction captured every mathematical feature. Thirty-six pages now have restored prose/formula layout; 211 retain extraction layout. The [pages 66–75 continuation](operator_source_restoration_receipt.json) preserves the source’s operator, interaction and gravitational arguments, including disputed signs and implications. The [pages 76–85 continuation](holonomy_source_restoration_receipt.json) adds the holonomy/Verlinde passages and full printed Lagrangian while retaining original errors, formula grouping and proof numbering. The contract therefore separates page custody, text reconstruction, original-page inspection and comparison of the final rendered conversion. It requires formulas, tables, figures, reading order and clipped regions to remain explicit obligations.

The intake checks validate four YAML documents, compare the populated records with their existing source owners, and reject seventeen deliberately corrupted controls. During validation, we repaired wrong zero-padded page links and a schema that incorrectly rejected capital letters in existing claim IDs. We also corrected the checker to use the graph's existing atomic_review_ namespace. These were adapter/checker defects, not errors in the author's paper. The receipt preserves those distinctions.

This is a tested first data contract and one-shot migration, not a production ingestion service. It uses the existing source, bibliography and graph records rather than replacing their evidence. A permanent checker should reuse repository Rust owners, generate views from a shared store, and keep the three reference questions separate: does the pointer resolve, is it the intended source/version, and does that source support this claim?

### Equation and statement identities added at the integration checkpoint

The user also required every equation, theorem, lemma, hypothesis and section to have a name, exact source location, content hash and revision history. The [composition registry](paper_composition.md) is the first concrete migration: it registers all 11,394 existing source fragments, 146 numbered sections, 200 named-heading candidates, 3,852 provisional review claims, 5,951 recorded premise entries and 88 assumption-audit fields. It inventories 927 distinct expression texts at 1,636 occurrences across the 36 restored pages and 283 editorial reading blocks. These counts do not establish extraction of every equation or hypothesis from the PDF.

We located the existing Research Papers module and its math-spine publication kit in Anomalon Git history. The current adapter points to a deleted kit directory. We reused the pinned parser, ordered-formula comparison, normalization and digest functions without copying another implementation into this repository. The missing adapter route, full statement segmentation, independent PDF formula recognition and automatic invalidation of dependent reviews remain application work.

Persistent IDs identify objects across intentional edits; SHA-256 identifies exact content versions. Repeated printed theorem numbers receive separate identities. A source heading digest is explicitly not a complete theorem-statement digest. Each existing claim's review-input digest includes its statement/premises, complete ledger record, graph relationships and source bindings. The template separately represents raw files, normalized expressions, occurrences and review inputs.

The integration review found a defect in our coordinate convention: 358 formula-content spans ended after a newline but used the previous line's end column. Their bytes and equation hashes were already correct. Generation 2 repairs those endpoints to the next line, column 1; retained deltas reconstruct the original registry exactly. The new checks re-read 3,272 Markdown spans, replay 36 pages through the existing parser and detect thirteen sign, omission, ordering, grouping, assumption, source and schema corruptions. This is a reviewer/tooling defect, not an error by the author.

The final application must expose separate results for byte custody, PDF-to-text fidelity, text-to-Markdown fidelity, mathematical statement interpretation and scientific correctness. A hash or a successful format conversion cannot discharge the others.

## 8. Reuse PFP and related systems

These are inspected reuse points and proposed adapters, not an assertion that this manuscript review already ran through an integrated PFP service.

| Existing mechanism | Proposed review use | Remaining integration work |
| --- | --- | --- |
| [Historical PFP stage contracts](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/8b8e0d2f98299052caf277f10495272d7af058c7/dag/pfp/stage_contracts.yaml), P0–P5 | Mine, derive, verify, repair, challenge and record individual obligations | Define source-bound review certificates and domain checkers |
| [PFP proposal checking](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/main/pfp/use_cases/pfp_proposal.py) | Bind original task, inputs and attempt; keep host verdict separate from proposal | Register review-specific judges and bounded failure feedback |
| [Typed workflow compiler](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/main/operads/application/typed_workflow_compiler.py) | Compose pinned review-operation occurrences with explicit ports | Define the operation contracts; compilation remains an unadmitted candidate, not scientific acceptance |
| [EIS two-signal gate](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/main/eis/domain/danger_gate.py) | Turn repeated failure patterns into candidate diagnostics | Require independent observed failure and clean-case screening before automatic intervention |
| [PCIV research selection](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/main/pciv/use_cases/research_selection.py) | Compare prompt or workflow changes on paired tasks and confirmation data | Build a review benchmark and cost model; retrospective anecdotes do not establish improvement |
| Existing Rust and Lean owners | Structural checks, exact computation and formal evidence | Preserve source/toolchain pins and semantic scope; write adapters where needed |

The repository's [historical PFP guide](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/8b8e0d2f98299052caf277f10495272d7af058c7/dag/pfp/README.md) required ordered input colours, output colour, arity, hypotheses, source pins, semantic predicates and licensed compositions. Those are a starting contract for review operations. This local PFP programme was retired in commit a992b578d0e50f2bbb25b7f33ca20d1bb0c6b384; these are historical design references, not live integration endpoints. We have not proved unit, associativity, equivariance or relation-stability laws for the proposed catalogue.

Source hashes for the inspected integration files are recorded in [the design receipt](review_design_receipt.json). The links above locate the projects; the recorded local digests identify what was actually inspected.

### 8.1 The supplied dissection is the output contract

The user's 13-page reference, **5_dissection.pdf**, has SHA-256
3d1635bfc12ec07f5d750cbc1aa138f2f49af2911904546f28baed7df9b793bc.
It is the required review design, not a vague stylistic example. Its sequence is:
an intelligible opening; explicit **shows / assumes / claims** distinctions;
sentence-level discussion and conclusion analysis; an imported-machinery ledger;
plain mathematical checks with repair costs; a bounded reconstruction; and
specific assertions that a respondent can refute from the paper.

The recovered draft departed from that design by compressing the conclusion
analysis into a table and ending with general questions. The checkpoint repair
replaced those with numbered, source-located examinations and sixteen refutable
statements, and added explicit retained results before the ordered repair work.
The [design conformance record](reader_design_conformance.json) binds the
reference and the revised reader. Structural conformance is not semantic
completeness or proof of identical page layout.

### 8.2 The whole application is the accountable path to that result

The application is not an LLM that returns a review-shaped document. It is a
versioned evidence workflow:

**capture → page rendering → extraction → transcription check → object and claim
identification → reference reconciliation → assigned review → mathematical
challenge → adjudicated repair → reconstruction → design check → release.**

Every operation records its inputs, outputs, responsible actor, method, tool
version, evidence, outcome and limits. Keep all attempts, including failures,
retries, substitutions and cancellations. Do not replace a failed answer with a
successful retry while retaining only the latter's provenance.

The [review-activity YAML](application_templates/review_activity.template.yaml)
and [schema](application_templates/review_activity.schema.json) specify the next
contract. A review can be assigned to a human reviewer, an LLM or a software
checker. Record a stable reviewer identity; for an LLM also record provider,
requested model, actual returned model identifier/version when supplied, request
ID, generation parameters, tool access, timestamps, usage and cost when available.
A product label such as “Codex” is not an exact API model identifier. Preserve
unknown metadata and its reason; never reconstruct it from guesswork.

Retain the complete rendered request: system/developer/user instructions in their
actual order, document versions, source spans, images, retrieval results and tool
outputs supplied to the model. Bind the raw response before parsing it, then bind
each parsed claim or proposed edit separately. Record a human's acceptance or
rejection as a new decision, not a rewrite of the model's response. These audit
details need not clutter the author-facing PDF; a finding's evidence link must
still resolve to them under appropriate access controls.

For an equation, retain the original PDF hash, one-based page, coordinate system,
region and/or exact extraction span; the raw extracted bytes; the proposed
reading and normalization rule; any corrected reading with its reason; the
Markdown/LaTeX rendering; and separate verdicts for PDF correspondence, conversion
fidelity and mathematical validity. A matching text hash can coexist with a
faithfully preserved extraction error. Only source comparison addresses that
error. Full glyph/layout restoration of the remaining 211 pages is therefore
still real work, not something the new hashes can close.

Use a stable object ID across edits and a fresh content digest for each version.
Review inputs also bind the premises, conventions, source version and dependency
versions. An upstream edit makes dependent results stale until replayed or
explicitly reassessed. A release manifest binds the selected findings, reader
source, rendered PDF, evidence inventory and unresolved obligations. An event
hash chain makes edits detectable against a trusted head; it does not authenticate
a reviewer by itself. Signatures and actor authorization are separate mechanisms
that the production application must implement.

Raw prompts and responses belong in an access-controlled review store. Never
capture API keys. If public evidence is redacted, retain a redaction manifest and
the relationship between authorized originals and public derivatives rather than
claiming the redacted file has the original's hash.

The present repository contains the example data, draft contracts, scientific
checks and reader. It does **not** yet contain an ingestion service, a full
provider-invocation recorder, an authenticated event store, a complete graphical
editor, or an automatic publication pipeline. The local session logs identify the configured model as gpt-6-astra and provider as openai for both the parent and checkpoint sessions; [selected metadata](checkpoint_reviewer_provenance.json) records that evidence without publishing the transcripts. The older receipts still do not identify every provider invocation, immutable backend version, or per-finding prompt/response binding. Those omissions must remain visible in the
first application specification.

A useful first end-to-end acceptance case is one supplied paper, one equation,
one citation and one disputed claim: reconstruct the source exactly; retain every
transformation; show who reviewed the precise version; replay the check; change a
premise and observe invalidation; and generate the required dissection section
with a link back through the entire chain. Repeat on unseen papers before
promoting a discovered review operation into automatic use or an operadic
composition rule.


## 9. How to evaluate the first implementation

Use paired clean and defective cases from this audit: intact versus misread fractions; a valid prequantization identity versus an unstated convention; a compatible Hopf connection versus universal metric forcing; a true finite witness versus an unsupported generalization; a correct numerical evaluation versus an unjustified physical prediction. Keep a confirmation set separate from examples used to design the prompts and guards.

Measure statement fidelity, defects correctly identified, valid claims wrongly rejected, repair correctness, source recoverability, scope honesty, downstream invalidation, reader usefulness and cost. A system that finds more objections by misreading more correct mathematics is worse. A system that preserves source custody but cannot explain its findings is incomplete.

Start by reproducing a small connected section end to end with the existing owners. Then test whether the same operations transfer to a different paper and discipline, including the supplied holographic-brain example. The first case supplies candidate lessons; it cannot establish general reviewing competence by itself.

## 10. What must happen before this becomes the final object

Finish the original manuscript audit and its source edition; reconcile the remaining atomic claims, citations, formal boundaries and reader presentation. Then refresh this document from the final evidence, add any further reviewer mistakes and successful repairs, and distinguish implemented application components from proposals still awaiting work.

The final document should answer plainly: what source entered; what representations were created; what operations ran; what each checker actually established; what the paper got right and wrong; what our process got right and wrong; what remained impossible or conditional; what the work cost; and what the next application should reuse, change and test. It should remain one readable Markdown object, with evidence links available for inspection rather than requiring the reader to reconstruct the story from the chat.
