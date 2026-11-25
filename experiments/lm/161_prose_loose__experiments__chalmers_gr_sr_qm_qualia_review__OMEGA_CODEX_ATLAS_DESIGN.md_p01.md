# prose bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/OMEGA_CODEX_ATLAS_DESIGN.md

Part 1. Unique sources: 1.

## `experiments/chalmers_gr_sr_qm_qualia_review/OMEGA_CODEX_ATLAS_DESIGN.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/OMEGA_CODEX_ATLAS_DESIGN.md`
- sha256: `10e2c4970d75b41f3be87521994bac76c4923fefe49baf369bcc3e9027d6291f`
- words: 7197
- also_byte_identical:
  - `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/OMEGA_CODEX_ATLAS_DESIGN.md`

```markdown
# Omega Codex: a derivation atlas with explicit terms and passage packets

Design version 0.2 · 25 November 2026 · Prepared for Jeremy

Revision 0.2 incorporates the supplied first reconstruction atlas and the Algebrica reference review. Read `FIRST_TRY_AND_ALGEBRICA_REVIEW.md` for the evidence behind the changes. The existing atlas is the implementation foundation; its search, term panels, source explorer and TFQM route behavior are retained.

## The proposed organizing principle

Every registered claim has a stable identity, an exact statement revision, the terms on which it has force, and evidence bound to that statement. Every proposed passage identifies its inputs, the additional terms it requires, the construction or argument it performs, the result it supplies, and any remaining demand.

The central reader question is: **“Given what is available here, what can I establish next, on which terms, and what do I still owe?”**

The left-to-right map is a view of these passages. It can begin at the primitive-difference programme and extend whenever another precise construction, question, countermodel, or realization is registered. It has no prescribed last discipline. Mathematics, computation, finite physics, enacted processes, experimental protocols, and practical tasks can all be represented. Each carries its own terms and evidence.

This document specifies an extensible architecture. The accompanying original catalogue accounts for every one of the 4,796 canonical IDs in the first metadata intake. The first implementation supplies a separate displayed composite of 4,769 native nodes and 11,088 edges; these datasets retain separate provenance. It does not claim that all their mathematical content has been reconstructed, that all possible knowledge is enumerable, or that a complete derivational route has been recovered from the exports. Exact completeness should always name a finite scope: all registered IDs in a snapshot; all transitions in a selected dependency cone; all required terms for a specified application.

The existing repository contract supplies the vocabulary: `Terms`, per-node `holds_on`, and the typed relation `supplies_terms`. Terms obtain between the relevant parties; the list may remain open. These names should remain canonical. The software's inventory and storage machinery do not become additional primitives of the mathematical programme.

## 1. What the supplied material establishes

The initial audit recomputed counts and joins from 18 metadata exports and inspected three small derivation documents at a recorded repository revision. Revision 0.2 also inspects 17 first-implementation files, decodes embedded JSON as data, and reviews Algebrica as a presentation reference. Neither review replays Lean or Rust. The first table describes the original metadata intake only.

| Inventory item | Result | What this establishes |
| --- | ---: | --- |
| Canonical DAG IDs | 4,796 unique | Complete identifier coverage in `dag_subjects.tsv` |
| Canonical edges in original summary | 11,216 reported | A summary count for that intake; this edge list was not included in the original 18 exports |
| Reported buckets | 2,095 DERIVED; 2,691 OWED; 10 IMAGINED | Historical grouping, separately preserved from current status |
| Reported discharged obligations in the OWED bucket | 1,279 | `OWE` cannot be interpreted as a live unresolvedness flag |
| Subject assignments | 11,085 | 4,762 primary and 6,323 secondary assignments |
| Subject vocabulary | 89 entries; 84 used | Existing MSC2020, PhySH and PhilPapers mappings can be retained |
| Catalogue records without a mathematical subject assignment | 34 | Deliberate metadata records, not missing mathematical classifications to invent |
| Scoped file inventory | 34,656 unique paths | Inventory of the selected estates, not the whole repository |
| Directly referenced estate files | 4,637 | File-reference coverage only |
| Artifact role-reference rows | 4,663 across 4,642 paths | Multiple roles can refer to one path; five paths lie outside the scoped estate |
| Lean source/receipt binding records | 967 | Every pair of recorded source hashes and paths matches within the supplied table |
| Immediate derivations directories | 43 | Every directory in the user's list is represented |
| Embedded TFQM source records | 1,026 | A source namespace to preserve independently |

Source: `sources/exports/summary.json`, `dag_subjects.tsv`, `subject_claims.tsv`, `vocabulary.json`, `file_estate.tsv`, `artifact_references.tsv`, and `lean_source_bindings.tsv`. Detailed computations are in `catalog/audit_findings.json`.

### What the first implementation adds

The supplied HTML already implements native ID/claim search, seven-rung navigation, source statements, incoming/outgoing typed relations, term suppliers, accumulated upstream terms, open obligations, evidence links, shortest seam paths, and a separate TFQM source explorer. The file browser searches current and earlier paths, Git blobs and native owners. These are existing features to extend.

| First-implementation view | Observed scope |
| --- | --- |
| Displayed native composite | 4,769 nodes, 11,088 edges and 4,306 ledger claims |
| Seven-rung pictured records | 476: 294 authored priced walkthroughs, 182 source-register entries |
| Selected open records | 1,353 unique IDs |
| TFQM source edition | 1,026 nodes, 1,034 routes, 1,078 source records |
| Derivation file browser | 11,598 paths, grouped into 11,029 Git blobs |
| Embedded term map | 116 term-key-to-supplier entries; not full formal predicate definitions |

The seven rungs are Floor, Distinction, Succession, Information, Presentation, Identity of presentations, and Own language. The implementation already distinguishes their editorial order from dependency. Its TFQM explorer already represents jointly required route inputs and alternative routes to a common output.

Source: `sources/first_implementation/`; reproducible source and UI audits are under `reviews/`.

### Edition and evidence boundary

The displayed native composite merges a historical snapshot at `3a3156419a79ff802a0ebe9df868294a55c50b33` with edition updates labelled `e61d056e7c3c800a2512b4c7cf80a7f986888d21`. The snapshot has 3,710 nodes and 8,459 edges. The edition contributes 3,421 node records: 2,362 overwrite historical records and 1,059 add IDs. It retains 1,348 historical records without an overlay, replaces 19 edges by index, appends 2,629 edges and adds one spine claim. No deletion/tombstone protocol is present in these payloads. These observations reconstruct the UI; they do not independently prove equality with the complete canonical DAG at e61.

The UI's ID set is contained in the original 4,796-ID inventory, with 27 inventory-only IDs. That is a dataset reconciliation item. Neither chronology nor deletion is inferred solely from the difference. TFQM remains independently pinned to `be848a5c3858ec1babe9201464bfc3cb66a2413a`.

Full native statements, source `holds_on` values, typed endpoint edges and a term-supplier map are now available in this displayed composite. The previous blanket absence statement therefore no longer applies. Keep the original catalogue's null fields as a faithful account of its own intake; use a separately versioned import for the richer first implementation.

Formal declaration types, full imported proof environments, exact application-instance compatibility and independent replay are still distinct review tasks. A `holds_on` list must be preserved exactly as source data; mathematical hypotheses inside a conditional statement may require additional extraction for a passage. A term-key-to-supplier mapping is not a formal definition of the predicate.

A prior attempt to retrieve the oversized canonical DAG at `85aa5df2954871e49ed7ac1e27c4ca693f023e4b` could not deliver its contents. This historical retrieval limit does not negate the graph data now supplied in the HTML. At integration time, inspect the actual checkout and current exporter instructions and compare the reconstructed composite to the intended canonical snapshot.

Historical line anchors must stay bound to their source versions. All 3,643 mapped node-heading anchors drift when applied to the newly supplied ledger bytes. Preserve the original pinned references and generate separate local anchors from the actual file's IDs/headings. The supplied claim map's primary, scoped and context link roles must also remain distinct.

## 2. The graph model

### Claims and passages

A stable DAG ID is an address. A claim revision is the exact assertion available at that address at a particular stage of the work. A passage is an independently versioned object relating particular claim revisions under specified terms.

The basic proposed judgment is:

\[
P_e:\quad \Gamma_e;\ A_1,\ldots,A_k\ \vdash\ B_1,\ldots,B_m.
\]

Here each input and output is instantiated on named carriers, coefficients, parameters and scopes. `Gamma_e` is the explicit collection of terms for this passage. A packet contains the argument, maps, relevant evidence bindings, unresolved demands, and countermodels to tempting weakenings.

This notation describes the architecture; it is not a new proof about Omega Codex.

A packet may need several inputs jointly. Two different packets may reach the same output on different terms. The supplied TFQM explorer already embodies this distinction; the next task is to register corresponding contracts for reviewed native passages. This yields a directed hypergraph, implementable as an ordinary bipartite graph of claim records and packet records:

``​`mermaid
flowchart TD
  A["Input claim A"] --> P["Passage P: all inputs required"]
  B["Input claim B"] --> P
  T["Additional terms and compatibility"] --> P
  P --> C["Target claim C"]
  D["Alternative input D"] --> Q["Passage Q: different terms"]
  Q --> C
``​`

A node page computes both predecessor and successor links. Following a backlink does not assert a converse theorem. The reader receives the requested two-way navigation while the inference retains its direction.

### A minimum entity model

| Entity | Required purpose |
| --- | --- |
| Claim identity and revision | Stable namespace/ID; exact statement; subclaim scope; content/version digest; logical role |
| Terms instance | Predicate or required construction; carrier, parameters, parties and context; provenance and current resolution |
| Passage revision | Joint inputs; outputs; terms; transport and compatibility maps; proof or construction; residual requirements |
| Discharge record | Which demand was resolved, for which instance, how, with what outcome and what remains |
| Artifact version | Repository, path, content digest, commit when known, role, relocation aliases |
| Declaration/check binding | Which declaration or assertion proves, checks, implements, refutes or reports which claim component |
| Verification run | Exact inputs and dependency versions; toolchain; invocation; outputs; result; evidence scope |
| Interpretation or realization | Map from mathematical objects to named operations/readouts; calibration and observational scope when relevant |

The normalized implementation may split these entities into additional tables. It should not collapse them into one `verified` flag.

### Relation types

Preserve the supplied native kinds `derives`, `supplies_terms`, `motivates_bridge`, and `extends_to`. Import their exact records and provenance before adding reviewed passage structure. A `motivates_bridge` or `extends_to` relation does not itself license an inference. A pairwise `derives` relation still needs an explicit contract to establish which sibling inputs are joint requirements versus alternatives.

The derivation projection uses only relations whose semantics are derivational prerequisites. Other relations retain their own meanings. The following are proposed normalized registry roles; they do not rename the imported native edge kinds:

| Relation | Meaning |
| --- | --- |
| `requires_claim` | A particular claim instance is a joint premise of a passage |
| `supplies_terms` | A source supplies explicitly named terms; retain the existing canonical relation |
| `produces_claim` | A passage supplies the target result on its stated terms |
| `discharges` | Evidence resolves a specific obligation instance with an explicit outcome |
| `refutes_rule` | A countermodel defeats a specified attempted implication or weakening |
| `represents` / `transports` | A map transfers stated structure while recording what it preserves or forgets |
| `realizes` / `interprets` | Mathematical quantities are connected to a specified operational or physical use |
| `proves` / `checks` / `implements` / `reports` | Distinct artifact-to-claim bindings |
| `cites` / `derived_from_source` | Documentation and provenance |
| `supersedes` / `relocated_from` | Version and path history |
| `related_topic` / `broader_subject` | Search and browsing relationships |

An equivalence needs its two directions or an appropriate equivalence witness. A source citation supplies neither. A discharging counterexample resolves a demand without establishing the attempted positive theorem.

Only the selected prerequisite projection must be acyclic. Citation, topic association, equivalence and navigation can have cycles. If a proof development uses mutually recursive definitions or a joint induction, treat its accepted construction as a coherent unit before making a DAG of its exported claims; do not pretend individual declarations have an acyclic relationship they lack.

## 3. The taxonomy

A taxonomy for this project needs independent facets. One tree cannot answer all the relevant questions.

| Facet | Question answered | Current source or new requirement |
| --- | --- | --- |
| Dependency position | What must precede this passage? | Compute from a chosen reviewed projection; the UI now supplies pairwise relations, while native packet grouping still needs review |
| Structural contribution | What kind of construction is being added? | Editorial browsing lanes, separately reviewed |
| Mathematical subject | What mathematics does this concern? | Existing primary/secondary subjects and vocabulary |
| Logical role | Definition, construction, characterization, theorem, bound, countermodel, obligation, source record? | Existing `claim_role` plus scoped refinements |
| Terms and scope | On which carriers, coefficients, participants, quantifiers and parameters does it hold? | `holds_on`, terms catalogue, formal statements |
| Evidence and resolution | What was proved, computed, reported, discharged or left open? | Separate statement validity, term applicability and verification states |
| Interpretation or realization | Where and how is this used? | Explicit maps and domain tags; no automatic physical conclusion from a topic |
| Source lineage | Which programme, repository, version and imported source does it come from? | Source IDs, source stages, review and relocation records |
| Artifact role | Derivation text, formal source, implementation, finite test, receipt, historical snapshot? | Existing role-reference records, refined to exact bindings |

Retain MSC2020/PhySH/PhilPapers as external browsing crosswalks. They help people find results using established terminology. They do not determine the project's primitive ordering. Preserve their source versions and review provenance. Title regexes are suggestions for classification; statement review remains a different event.

An optional SKOS export can express the subject vocabulary's broader/narrower/related relationships. It must remain separate from the proof graph: SKOS permits taxonomic configurations, including cycles, that would be unsuitable as proof dependencies. Source: W3C SKOS Reference, https://www.w3.org/TR/skos-reference/.

### Structural browsing lanes

These are overlapping lanes, not a theorem that every claim must traverse them in this order:

1. Primitive distinctions, comparison signatures and supplied finite carriers.
2. Terms, authorization, occurrence and the scope of a result's force.
3. Relations, symmetries, actions, quotients and identity across presentations.
4. Composition, paths, succession, retention, replay and transport.
5. Compatibility, descent, gluing, holonomy, residuals and obstruction.
6. Counting, weights, L1 costs, constraints and repair.
7. Representations, coefficients, quadratic structure, inner products, tensors and completion.
8. Information, computation, reasoning, correction and learning.
9. Declared physical models: finite quantum, relativistic, gauge and gravitational constructions.
10. Operational and empirical realizations, including practical applications.
11. Enacted processes, participation and presence, on the specific terms of their claims.
12. Open targets, alternative constructions and unresolved extensions.

These can branch and overlap. An information result may need little of lane 7. A recipe's constraint model need not travel through quantum mechanics. A result about participation must not be placed downstream of a completed physical reduction merely because it concerns presence. A subject heading never supplies a missing premise.

### Meaning of “left to right”

Compute a topological layout for a selected, versioned dependency projection. A longest-prerequisite-depth layout is one possible display convention. A route-local layout can start from the reader's current claims instead. Both are presentation choices, not measures of ontological depth, intelligence or certainty.

A claim with no registered incoming edge may be a declared starting point, supplied term, imported result, missing mapping, or disconnected work. Classify which case applies before displaying it as primitive. Keep the formal host and toolchain in an explicit supporting view; using Lean's `Bool`, integers or functions to formalize a claim does not show that those objects have already been reconstructed internally.

There need not be one universal rightmost endpoint. Planned and speculative targets can be represented by questions with explicit missing definitions or obligations. Label them as targets, not achieved results.

## 4. The current folders become source collections

The original intake's complete 43-directory and four-file mapping is in `FOLDER_MAP.md` and `catalog/proposed_folder_map.json`. It preserves paths and distinguishes research collections, imported collections, evidence stores, reviews and indexes. Every new lane assignment is labeled provisional and names its metadata basis.

Several examples show why folders cannot define the mathematics:

- `07_l1_emergence` has 13 files and no exported direct references, while the registered L1 counting claim `DER-76` points into `06_wdp`.
- `09_finite_hilbert` has 22 files and no exported direct references, while `DER-9700` points into `10_finite_qm_core/hilbert_lift_completion`.
- `tfqm` contains 4,282 files without a direct reference exported for that subtree. This creates a reconciliation question; it does not establish that the material has no use or that TFQM results are absent elsewhere.

Source: `derivation_folders.tsv` and `subject_claims.tsv`.

A source file may support several claims. A claim may need several files. A passage may draw on more than one collection. Existing loose indexes such as `CLAIM_LEDGER.md`, `FILE_RECEIPTS.tsv`, `lean_receipt_relocations.json` and `qm_problem_and_proof_atlas.md` should be indexed by their actual role; they should not become new mathematical premises just because they sit at the folder root.

Maintain stable identities when files move. The 33 recorded Atlas relocations preserve identical Git blobs. Preserve old-path aliases and link the same artifact history. Do not create a new mathematical object solely because its filename changed.

## 5. What a passage packet contains

The packet is a first-class object with its own stable identity and revisions. It can have several documents, but one authoritative manifest identifies which versions belong to the packet.

| Packet field | Required content |
| --- | --- |
| Question | The precise passage being attempted |
| Joint inputs | Claim IDs, exact statement revisions, selected subclaims and instantiations |
| Output | The precise result, including quantifiers and scope |
| `holds_on` | All locally introduced and inherited terms that remain relevant |
| `supplies_terms` | Where the terms are supplied, or the explicit fact that they remain owed |
| Construction or argument | The map, proof, algorithm, experiment or operational procedure |
| Compatibility | Carrier/coefficient maps, parameter substitutions, comparison rules and composition checks |
| Formal binding | Exact Lean declaration, elaborated type, proof-environment identity and dependency inspection |
| Executable binding | Exact Rust function/test/assertion, input domain, fixtures or exhaustive bounds, and correspondence to the claim |
| Receipts | Verification runs, versions, environment, commands, results and output digests |
| Countermodels | Which dropped term or attempted stronger inference fails, with the actual witness |
| Resolution | Proof, counterexample, conditional characterization, correction, withdrawal, or unresolved demand |
| Residual | What still must be supplied to use the output in the next passage |
| Scope exclusions | Specific stronger statements the packet does not establish |

The supplied schema and Markdown template implement this design as an initial review format. A syntactically valid packet does not become mathematically valid. Draft packets do not enable route execution.

### Forced, chosen and owed

Preserve the user's vocabulary while separating provenance from current availability:

- **Forced** means a named derivation establishes the term from named antecedents within a specified comparison class. The record links that derivation.
- **Chosen** means the construction explicitly selects a term, such as a mixer, carrier or normalization convention. The choice remains visible downstream.
- **Owed** means that a particular proposed use still lacks required support or supply.

A chosen carrier can still owe an existence witness or a calibration. A term forced by a conditional theorem is available for a particular use only when the theorem's antecedents have been supplied. One enum would erase these cases. Store origin and instance-resolution separately, and render the familiar words in the interface.

A proved conditional statement remains a proved conditional statement. It may have complete proof evidence and still require terms for an application. This is not a defect and should not be displayed as one undifferentiated red state.

## 6. Worked example: from L1 bookkeeping toward quadratic readouts

This example uses real registered IDs and three inspected derivation documents. It is a design demonstration, not an assertion that these IDs already form a verified connected route in the canonical DAG.

### Entry: the counting result

`DER-76` records weighted L1 counting under disjoint-additivity terms on a declared finite window. Its registered Lean source is `WitnessedDifference/CountingCost.lean`; its derivation document is under `06_wdp`. The catalogue summary alone does not extract its complete formal signature.

A reader standing here should be able to ask: “Which extra terms get me a readout preserved by the chosen mixer?”

### First obstruction: reversible bookkeeping does not supply weight keeping

The pinned `DER-12302` document gives a finite countermodel. With

\[
M(a,b)=(a+b,a-b),\qquad R_1(a,b)=|a|+|b|,
\]

we have:

| Input | Before | Mixed input | After | Required multiplier |
| --- | ---: | --- | ---: | ---: |
| (1,0) | 1 | (1,1) | 2 | 2 |
| (1,1) | 2 | (2,0) | 2 | 1 |

A common multiplier cannot satisfy both rows. These arithmetic values were independently reproduced for this design bundle. The source document additionally describes a reversible map between its named finite carriers using parity; it does not assert unrestricted surjectivity of the integer mixer.

The architectural consequence is exact: completing the inquiry about whether the four bookkeeping terms force weight keeping can yield a negative answer. That resolves an obligation about the inference. It does not make the inference available.

The packet should expose `bookkeeping_does_not_force_keeping` and `no_common_scale` as declaration names reported by the document, with formal binding/replay still to be checked. It should retain the new term required for weight keeping and the relevant open candidates under `OWE-10302`.

Source: `sources/pinned_derivations/der_12302_weight_keeping_not_forced.md` at the revision recorded in that directory's `provenance.json`.

### Second passage: specify which mixer and readout family

The pinned selector document distinguishes three outcomes:

| Route | Terms or choices that matter | Result recorded by the source |
| --- | --- | --- |
| Sylvester `H_(2^k)` (`DER-12310`) | Gaussian-integer sectors, separable anchored nonnegative readouts, nonzero case, named Sylvester mixer and keeping law | Common rational PSD binary quadratic form; multiplier `2^k` |
| Sylvester plus quarter turn (`DER-12310`, `OWE-10301`) | The previous family plus `q(iz)=q(z)` | Isotropic square `A(m²+n²)` |
| Four-sector cyclic mixer (`DER-12311`) | Corresponding separable terms with the specific `c4Mix` containing `i` | Isotropic square with multiplier 4 |
| Inner-coordinate route (`DER-12304`) | Nonnegative split readout plus the separate inner-coordinate mixing law and its exact scalar terms | Zero branch or isotropic square; scale 2 in the nonzero branch |
| Dropped separability (`DER-12312`) | General readouts with the stated orbit construction | The uniqueness claim broadens or fails; keeping alone does not recover separability |

The Sylvester quadratic family includes anisotropic and rank-one forms. Therefore “quadratic” and “isotropic modulus square” require distinct claim components or distinctly scoped target bindings. The cyclic route contains the quarter-turn information in its selected mixer. That choice must remain visible.

Source: `sources/pinned_derivations/der_12310_gaussian_quadratic_selector.md`.

### Why exact term signatures matter

The actual `DER-12304` prose distinguishes these two operations:

\[
\text{Outer mixing: }q(a+b)+q(a-b)=2(q(a)+q(b)),
\]

\[
\text{Inner mixing: }k\,q(m+n,m-n)=p\,q(m,n).
\]

Inner separability is another term:

\[
q(m,n)=q(m,0)+q(0,n).
\]

The readout `q(m,n)=m²+2n²` is split and satisfies the outer quadratic mixing identity, but it is not isotropic. For the inner law, `(1,0)` would require `p=3k`, while `(0,1)` would require `2p=3k`. For the stated positive denominator case those demands conflict. The exact codomain and denominator signature must still be extracted from Lean before this becomes a validated packet.

The example demonstrates why a field merely labeled “mixing” is inadequate. Its action, domain, coordinates and scalar conventions matter. The companion `examples/inner_mixing_packet.design.json` leaves those unextracted formal details explicitly owed.

The same document warns that a finite two-equality certificate identifies isotropy only within the already established quadratic family. Its mod-3 split function passes those equalities outside that family. Thus a passing small certificate cannot silently supply the background family.

Source: `sources/pinned_derivations/der_12304_inner_separability.md`.

### Further passages remain distinct

The same source names `weight_as_probability_terms` (`OWE-10305`) as a separate interpretive term. A quadratic weight has not thereby established its use as probability in every physical application. Likewise `DER-9700` records a finite Hilbert comparison, zero padding and harmonic truncation results; completion and a specific operational realization require their own terms and bindings.

A useful website route therefore distinguishes counting, chosen mixing invariance, quadratic classification, isotropy, probability interpretation, phase-sensitive composition, and particular physical realizations. It also shows which of these are alternatives or independent branches. It does not display all of them as an automatic universal chain.

## 7. Evidence and status semantics

### What the existing references mean

In the original metadata intake, every canonical ID has an exported document reference. The artifact table links 1,984 IDs to Lean source and receipt entries, 1,176 to Rust checks, and 461 to Rust source entries. These are file-level incidence counts. They do not establish that each corresponding assertion has an exact proof or test binding.

For example, `check_primitive_difference.rs` links 491 DAG IDs, and the shared `FILE_RECEIPTS.tsv` links 930. A green status on such a file cannot automatically certify all those claims.

The required evidence chain is:

**Claim revision and component → exact declaration or test assertion → artifact version → verification run → supported scope.**

For Lean, retain the fully qualified declaration name, elaborated type, universe and typeclass context as relevant, source and imported dependency identities, toolchain, and transitive axiom output. `#print axioms` reports transitive axiom use, including `sorryAx`; native evaluation or custom axioms require the corresponding trust account. Kernel acceptance is about the elaborated statement, so the prose-to-formal-statement mapping remains a separate review. These are proof-engine facts, distinct from the project's participant-relative `Terms` vocabulary. Source: Lean Language Reference, “Axioms” and “Validating a Lean Proof,” https://lean-lang.org/doc/reference/latest/Axioms/ and https://lean-lang.org/doc/reference/latest/find/?domain=Verso.Genre.Manual.section&name=validating-proofs.

For Rust, retain the test name, checked property, exact bounds/input domain, exhaustive versus sampled status, arithmetic conventions, mutation controls when present, compiler/features, and run result. Distinguish an implementation from a test of it. A successful finite computation supports the checked finite claim; extending it requires a further argument or coverage certificate.

### Independent status dimensions

Recommended public fields are:

1. **Logical role:** what sort of claim or record this is.
2. **Statement evidence:** formal proof, finite check, analytic argument, source report, conjecture, countermodel, or unreviewed.
3. **Terms for the selected use:** supported, chosen and explicit, conditional, owed, incompatible, or not yet assessed.
4. **Obligation outcome:** positive proof, negative result, conditional resolution, correction, withdrawal, or still open.
5. **Replay state:** reproduced for these inputs, recorded for matching inputs, stale, unavailable, or not run here.
6. **Realization state:** mathematical construction, specified operational interpretation, calibrated application, observed result, or not applicable.

Preserve original `bucket`, `status_detail` and review labels as source metadata. Display current adjudications alongside their evidence and version. Never overwrite imported statuses with a guessed unified value.

### Concrete reconciliation issues

The audit identified specific cases for the migration queue:

- **Historical prefixes:** 1,279 `OWE` records are marked discharged. Keep IDs stable and resolve current state independently.
- **Negative discharge:** `OWE-3007` is associated with a countermodel to forcing Born form from L1 additivity. Its completion does not authorize that passage.
- **Source versus canonical status:** `OWE-7309` has an upstream `machine_checked` label while its canonical status is `OPEN_PROOF_OBLIGATION`. Preserve both until the exact current binding is reviewed.
- **Scope tension in gravity:** `DER-16574`'s review mentions general 4D recovery as open under `OWE-10705`, while that obligation is marked discharged for a supplied-current fixed-angle box result associated with `DER-12710`. `DER-16578` and `OWE-10706` show a similar broad continuum-versus-finite-volume refinement tension. These are prompts to inspect the original claims, not findings that GR has been recovered or that the formal results are wrong.
- **Inherited discharge comparison:** all 335 target/source statement hashes differ, despite the `identical-claim-text` classification. Different extraction scopes or wrappers may explain this. Preserve the exact compared payloads, normalization rule, and equality/entailment witness; do not infer either semantic disagreement or proof transport from the labels alone.
- **Changed context:** `DER-36306` is explicitly about growth reopening a discharged demand. Scope and context versions belong in every discharge key.
- **Namespace collisions:** nine TFQM source records share ID spellings with canonical records but are labeled `same-id-only`. Keep them separate until an explicit mapping is established.
- **Migration history:** 28 historical Lean migration records include one earlier statement-change case. The current binding table records a newer matching receipt for that module. Do not report the historical exception as a current break.

Inventory findings are detailed in `catalog/audit_findings.json`. The additional named claim comparisons refer to the supplied `dag_subjects.tsv`, `reviews.json`, and the example source records. None authorizes deletion, wholesale reclassification, or invalidation of previously recorded mathematics.

## 8. The route and debt evaluator

The evaluator answers a finite registry question: what is supported by the selected corpus, receipts and terms for this use? It does not decide arbitrary mathematical truth.

A proposed availability expression for a target instance `t` is:

\[
\Phi(t)=\operatorname{available}(t)\ \lor\!
\bigvee_{e:\,t\in\operatorname{outputs}(e)}
\left[V_e\land C_e\land
\bigwedge_{s\in\operatorname{inputs}(e)}\Phi(s)\land
\bigwedge_{r\in\operatorname{requirements}(e)}\Phi(r)\right].
\]

`V_e` means the packet's evidence has been accepted for the exact assertion, version and requested evidence class. `C_e` means the required carrier, parameter, scope and interpretation maps are available and compatible. The conjunctions require every input for a packet. The disjunction preserves alternative packets.

The expression is a specification for finite evidence evaluation, not a claim that a simple Boolean implementation is sufficient. Unknown, conditional and contradictory support must remain distinguishable. An unknown input must not become false mathematical content. Conflicting evidence requires explicit resolution before an application is authorized.

### Debt for a selected route

For the selected route and instance, collect the unresolved leaf demands after applying only exact-instance discharges or checked transport/entailment witnesses. Retain the proof tree that explains each discharge. Keep chosen terms visible even when their construction is complete. If a route supplies only a conditional theorem, display that theorem together with its remaining applicability terms.

Do not subtract obligations merely because two records share a label, filename, proposition fragment, or printed ID. A successful result over one coefficient type may not instantiate a demand over another. A statement about one finite window may not discharge an all-window statement. A proof of local existence may not supply a coherent family of witnesses.

### Compatibility and resources

Before composition, check the maps and their stated preservation properties. This may require an explicit commuting comparison, shared-parameter witness, preservation of a readout, or a gluing result. Local success does not produce that witness automatically.

Where an application consumes resources or restricts reuse, track capacities and consumption explicitly. A logical fact may be reusable while a sample, permission or budget is not. A packet's operational demands therefore cannot always be represented by an ordinary set with unrestricted duplication.

The evaluator should return concrete outcomes such as:

- Supported passage on the displayed terms.
- Supported conditional statement; these applicability terms remain owed.
- A named failed or incompatible passage with its countermodel.
- No registered route in the selected corpus.
- Search budget exhausted, with the unfinished frontier retained.

These outcomes have different meanings. Failure to find a route is not an impossibility theorem; exhausting computation is not an anomalon.

### Multiple routes

Show alternative routes with their own term and evidence sets. If one route requires a stronger symmetry and another a particular mixer, display both. Do not collapse them into a single number called “distance to quantum mechanics.”

A useful first implementation evaluates a user-selected route and a bounded dependency cone. An optional later planner can enumerate nondominated demand sets, with explicit budgets and a result explaining which frontier was explored. Enumerating every alternative proof route can grow rapidly; the interface should remain useful without claiming exhaustive search.

## 9. Website behavior and search

The website is generated from the registry and its versioned read model. The first implementation already provides the main map, lookup and inspection functions. Extend it through coordinated **Read**, **Map** and **Inspect** views of the same records: readable mathematics, route/dependency exploration, and exact support/remaining-demand inspection. Status is maintained in the registry with provenance.

Algebrica is a presentation reference for statement-first articles, explicit conditions, linked proof context, counterexamples and examples. The existing Omega palette and seven-rung navigation remain useful. A subject or article outline is an additional entrance, not a replacement for the primitive reconstruction or typed dependencies. The reference review and pinned sources are in `FIRST_TRY_AND_ALGEBRICA_REVIEW.md` and `reviews/algebrica/`.

### Main views

| View | What the reader can do |
| --- | --- |
| Primitive-to-target map | Start from declared primitive nodes or the current available context; expand a bounded dependency cone |
| Claim page | Read the exact statement, terms, logical role, source status, current evidence, predecessor passages and uses |
| Passage page | Inspect what is jointly required, what is added, what is produced, why each term matters and what remains owed |
| Alternative-route comparison | Compare differing term packages and evidence scopes for the same precise target |
| Obligation page | See the demanded proposition, resolution outcome, scope and remaining residual |
| Countermodel view | Ask which proposed inference fails if a term is dropped |
| Evidence page | Inspect declaration/assertion binding, artifact version and verification run |
| Source collection view | Browse folders, imported programmes, historical artifacts and unresolved mappings |
| Subject search | Search by existing mathematical subjects and crosswalks |
| Application page | Follow a specific realization or operational procedure and its calibration/observation evidence |

An article can explain several claims, and a claim can have several explanations. Preserve primary, claim-specific and contextual link roles. A claim page should have a concise overview followed by expandable exact details. Its immediate questions are: What does this say? On what terms? How is it supported? What can use it? What is still owed?

The passage is a clickable object between claims. The reader can open any one of its multiple documents without losing the manifest that identifies the authoritative revisions.

### Search behavior

Retain the existing exact native ID/claim lookup and separate file/path/blob/owner search. Extend their shared read model with symbol/declaration/subject lookup and cross-result navigation. Support text search over titles, precise statements, terms, packet summaries, readout/carrier names, countermodel descriptions and source provenance. Facets should include subject, logical role, scope, source programme, evidence class, obligation state and realization.

Useful queries include:

- What can I establish from `DER-76` on my currently supplied terms?
- Which packets supply an isotropic quadratic readout, and how do their terms differ?
- Which proof uses quarter-turn invariance?
- Which claims rely on inner separability supplied by `OWE-10304`?
- What is reopened if this declaration or term changes?
- Which “discharged” demands were resolved by a counterexample?
- Show finite clock comparison results without importing a spacetime model.
- Find claims mentioning presence whose formal evidence is a finite enacted-process construction.
- Which files have no direct canonical mapping, and which collections do they belong to?

Semantic retrieval may propose candidates, but it cannot create proof edges or discharge terms. Exact IDs and structured filters remain authoritative. A search hit should show its match basis: exact ID, reviewed subject, statement text, or inferred semantic similarity.

### URLs and identity

The existing native hash resolver supports incoming deep links, but native selections redraw without updating URL/history, and a node wins resolution over a same-spelling ledger claim. There are 3,644 such node/claim overlaps in the supplied UI. Add distinct native-node and ledger-claim entity routes within the canonical namespace, Back/Forward support and a copy-link control. Preserve the existing separate TFQM source namespace. Retain historical fragment aliases.

Use namespace and stable ID in canonical URLs, for example `/claims/omega_codex/DER-12304`. Slugs are optional display text. The source inventory has 789 distinct slugs reused by multiple nodes, so slug uniqueness would lose information. Keep statement revisions addressable and show clearly when a page is historical.

Use separate namespaces for packet IDs, artifact versions, runs and imported claims. New packet IDs do not replace existing DAG IDs. An ID's numerical portion is an identifier, not dependency rank.

### Cross-domain use

The same passage format can describe a finite quantum construction or a pie recipe's constraint calculation. In the latter, the mathematical result might be feasibility under ingredient, capacity and timing terms. Executing the recipe adds actual supply, equipment, operating tolerances and observed readout. The taxonomic relation is explicit: a particular model is interpreted in a particular task. There is no requirement to claim that cooking has been reduced to a completed theory of quantum gravity.

Likewise a construction involving participation or presence keeps its exact reported and enacted distinctions. The atlas does not pre-decide reducibility, irreducibility, or the existence of a global observer. It shows what each registered result establishes on its terms.

## 10. Source of truth and implementation

Keep the existing canonical DAG and claim IDs. Extend its schema or add a versioned sidecar registry for passage manifests, exact evidence bindings and interpretation maps. Make one machine-readable representation authoritative for each new object, with generated human views. Avoid maintaining independent copies of the same claims in Markdown, JSON, a database and website UI.

A straightforward implementation can use normalized tables for claims/revisions, terms, packet inputs/outputs, bindings, runs, subjects and provenance. Indexed forward and inverse relations support the requested navigation. A generated SQLite database is useful for a local portable read model; a service database can serve a deployed site if needed. The mathematical semantics do not require choosing a graph database first.

The current atlas already provides exact record lookup, small-neighborhood inspection and whole-register views. The next work is to bind native passage semantics accurately and develop readable article pages. Keep portable static exports. For a served edition, measure initial loading and consider an initial index/spine with deferred detail: the current HTML eagerly expands two payloads totalling 24,761,360 JSON bytes before runtime object overhead. That is an architecture observation, not a measured performance failure.

### Proposed additive repository layout

The following is a proposal to reconcile against the actual checkout. Existing paths remain valid:

- `dag/derivation_dag.json`: existing canonical nodes and typed relations.
- `dag/transition_packets/`: versioned passage manifests and their short human summaries.
- `dag/evidence_bindings/`: exact claim-component-to-declaration/assertion bindings.
- `dag/taxonomy/`: subject vocabulary, external crosswalks and editorial lane definitions.
- `dag/derivations/`: existing derivation documents, receipts and historical material.
- `ops/atlas/` or the actual current exporter location: deterministic read-model generation and validation.
- Generated output directory: search index, read-only database and website payloads; rebuilt from the registry.

Use a small reviewed pilot before creating thousands of placeholder documents. Import existing edges as reported relations first. Only a reviewed inference contract can turn those relations into an executable passage. A pairwise dependency edge does not reveal whether its siblings are conjunctive requirements or alternative derivations.

## 11. Migration and acceptance

### Phase A: reproduce and reconcile the supplied implementation

Read the actual checkout's current instructions and locate its exporter. Reproduce the supplied HTML merge and its source manifests. Keep the historical baseline, native update, claim map, ledger file, TFQM graph and earlier inventory separately identified. Compare to the intended canonical graph before advertising complete edition equality.

Preserve the existing search, term, source, evidence and file-browser functionality. Repair the observed `DER-12902` formula corruption in the generating data and regenerate HTML/TSV together. Preserve historical citations and rebuild local ledger/atlas anchors from the exact bytes. Reconcile the 27 inventory-only IDs without assuming deletion or chronology.

### Phase B: complete native navigation and one readable article

Extend incoming deep links into namespaced navigation with browser history and distinct native-node/ledger-claim addresses. Review focus handoff when selected content changes. Give one claim a Read/Map/Inspect experience with exact identity and scope visible.

Use the existing L1/L2 candidate family: `DER-76`, `DER-12302`, `DER-12301`, `DER-12304`, `DER-12310`, `DER-12311`, `DER-12312`, relevant `OWE-103xx` terms and the actual local edges. This list is a scope selection, not an inferred chain.

### Phase C: review native passage contracts

Read exact formal declarations and canonical term records. Register separate contracts for the Sylvester classification, quarter-turn restriction, cyclic-mixer route and inner-coordinate route as supported by source. Bind countermodels to the exact weakenings they refute. Preserve all unextracted details as unresolved.

Reuse TFQM's explicit distinction between joint inputs and alternative routes. Keep the current upstream-terms union as an inventory; add remaining demands for a selected complete route only after reviewing its packet grouping and compatibility.

Reuse passing receipts only when exact claims, sources, imports, toolchains and flags match. Run the smallest checks needed for a concrete changed or unverified input. Test semantic failures that would mislead a reader:

1. A two-input packet remains conditional or unavailable when one required input is absent.
2. A proof of `P -> Q` does not supply unconditional `Q` while P is conditional.
3. A counterexample resolving an obligation does not activate the refuted rule.
4. Outer mixing and inner mixing remain distinct predicates.
5. A finite certificate retains its required quadratic-family term.
6. Different carriers, parameters or coefficient domains require explicit transport.
7. Local witnesses do not supply compatible global data without the required construction.
8. Changed statements or dependencies prevent unrelated receipt reuse.
9. Source-reported status does not overwrite canonical adjudication.
10. Namespace collisions do not merge identities; article/context links do not become proofs.
11. Blocking one alternative does not erase other routes.
12. Search exhaustion returns an unfinished result, not impossibility.

### Phase D: complete the pilot reading route

A reader can begin at the counting result, inspect the counterexample to automatic keeping, compare isotropy routes, see exact Terms/evidence, and find remaining interpretation demands. Native links preserve selection, edition and navigation history. The authored walkthrough, full statement and machine-readable packet agree on the result's scope.

### Phase E: extend by audited branches

The existing succession and information walkthroughs are strong further candidates. Expand through other branches with explicit packet semantics and realization maps. Add subject entrances and authored articles while retaining source namespaces, historical paths and exact statuses.

Report finite coverage measures: imported records, reviewed statement bindings, reviewed transitions, matching receipts and specified realizations. A coverage percentage concerns that declared corpus and activity; it is not a percentage of all mathematics or the cosmos.

## 12. What is delivered now

The design bundle contains the following:

- This design document and a complete proposed folder map.
- The original 18 exports, with per-file SHA-256 manifests.
- A deterministic importer and all 4,796 canonical node catalogue records from the original intake.
- The 17 first-implementation files, preserved unchanged with per-file hashes.
- A reproducible embedded-payload extractor and audits of the displayed composite, selected relations, historical anchors and source differences.
- A review of the first implementation and Algebrica, with a concrete correction/extension sequence.
- A claim-article template that preserves claim association roles and distinguishes reading from evidence.
- All 89 subject vocabulary records, 4,663 artifact-reference rows and 1,026 separately namespaced source records.
- A structured audit with coverage counts, reconciliation issues and evidence limits.
- A passage JSON Schema, reusable Markdown template and noncanonical inner-mixing example.
- Three inspected derivation documents with pinned provenance and a copy of the retrieved repository instructions.
- Exact arithmetic checks for the two illustrative counterexamples.
- A first-slice implementation prompt and a package validation report.

Validation covers parsing, record identity, joins, source statuses, package integrity, example-schema conformance, reproducible embedded-payload reconstruction and exported relation consistency. It does not establish the truth of the corpus, validate every passage, or independently certify that the displayed composite equals the full canonical DAG at its labelled edition.

The architecture's controlling rule is: **every passage carries its terms, its evidence and its residual; every use names the instance to which they apply.** That makes the map extendible while preserving the distinctions your project is trying to earn.

```
