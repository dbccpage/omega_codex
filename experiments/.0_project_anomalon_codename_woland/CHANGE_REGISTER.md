# Change register — CODA pass over the foundation question

**Pass:** CODA I (ANA-100-CODA, ANA-101-CODA-A, ANA-102-CODA-Q, ANA-103-CODA-CS-Q, ANA-104-CODA-CS)
**Target:** `the_anomalon_project_foundation_question.md`
**Base read at:** live main `771b2ebc224ea4cc260999410208d853e473ddef` (document 54,671 B, unchanged in size from pin `8b945536`)
**AuthorityEffect: None.**

Discipline of this register: every change made to the document appears below with its reason for and the strongest reasons against I could construct. A change whose AGAINST list I judge stronger than its FOR is **WITHHELD**: it does not appear in the document and is recorded here only. Statuses quoted from CODA are the CODA ledgers' own labels; the five ledgers do not share one status vocabulary (ANA-100 uses `PROVED_LOCAL` / `PROVED_PROSE` / `FINITE_COMPUTATION` / `DECLARED_POLICY` / `HISTORICAL_REPORT` / `CITED_BOUNDARY` / `OPEN`; ANA-101 uses `LEAN-PROVED` / `PROSE PROOF / FINITE CHECKS` / `DEFINITION` / `NOT A THEOREM`; ANA-102/104 use `Mechanized` with per-declaration axiom lists; ANA-103 uses `VERIFIED` and compound labels). No label was translated into another paper's vocabulary.

**Verification actually performed in this pass:** all five papers, all five claim ledgers, and all five change logs read in full at live main; ANA-100 `lean4/Foundations.lean` and ANA-104 `lean4/Algebra.lean` opened and their declarations checked against the ledgers' names; ANA-100 `lean4/axiom_report.txt` read; lean-toolchain files read for all five packages. **Not performed:** no Lean build, no `#print axioms` rerun, no Python test run, no inspection of ANA-101/102/103 Lean sources beyond listings. Every CODA status below is therefore *ledger-stated*, not *re-established*.

---

## C-1 — ADOPTED: new appendix subsection "What the CODA papers add" (table D0–D4 + closing paragraph)

**Location:** Technical notes and evidence, immediately after the [R] paragraph of "What the COGOPS papers add" and before "Checked connection between Omega and the Symbol Game".
**Change:** A five-row table in the exact format of the existing COGOPS table — one row per CODA paper, each row stating what bears on the foundation and where it stops, with paper and ledger links pinned at live main — preceded by an attribution paragraph and followed by a short "known / owed" closing paragraph.

**REASON FOR:**
- The document already has an established mechanism for exactly this: the COGOPS table (C0–C8) accumulates a component family's bearing on the foundation question with per-source stopping points. CODA is the estate's obstruction/descent/authority calculus; the foundation question is about which distinctions a demand forces and which a presentation imposes. Omitting CODA leaves the document's evidence base missing the one family whose subject is the document's own central noun.
- CODA's unified paper explicitly positions itself relative to this foundation: it assigns the report-collision obstruction to `Aleph.Obstruction.O`, cites the same Aleph owners (FiberDescent, FiberWidth, Refinement.Joint) the foundation review used, and fences its claims in the same style. The two documents are already in conversation; the foundation document simply had not recorded its side.
- Jeremy's stated purpose for the exercise: the foundation document is to accumulate, component by component, what is known (KWIK) and what is owed (KWIO). CODA's ledgers are unusually explicit about both.

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **Freshness.** Each CODA package carries a 2026-12-15 "Aleph alignment fence" entry stating that source prose was aligned in place, that "the deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source," and that cited declarations "were opened and not recompiled." A foundation-document row that reads a CODA ledger status as current fact imports a status whose own package warns its receipts are stale. *Mitigation taken:* the subsection's attribution paragraph states this fence verbatim in substance. The risk is reduced, not eliminated: a reader who skips the paragraph still over-trusts the rows.
2. **No independent re-verification in this pass.** The COGOPS table's [R] note distinguishes source-reported results from independently reproduced ones. For CODA, *nothing* was reproduced: no build at the packages' pinned toolchains (4.33.0 / 4.34.0-rc1 — neither is the 4.35.0 the foundation review used), no test run. The rows therefore rest entirely on ledger self-report. Counterexample to "the ledgers are reliable narrators": ANA-102's own ledger records that its predecessor implementation "took completion, density, bijectivity and enclosure bounds as structure fields or hypotheses" and that "an empty axiom report did not establish those claims, because the conclusions had already been assumed." A CODA ledger has been wrong in exactly the way this pass cannot detect.
3. **Vocabulary collision.** CODA-19 (ANA-100 §1) fixes *residual* and *defect* as terms distinct from the witnessed relation and warns the several obstruction senses "are related and not interchangeable." The foundation document uses *residual* loosely (e.g. the Lift–Forget round-trip residual in the wider programme). A summary table, however careful, increases the chance a later reader merges the vocabularies — the precise failure CODA-19 exists to prevent.
4. **Pin drift.** The COGOPS rows link at a fixed historical pin (`f0d7eb89`). This pass links at live main `771b2ebc`, which was live only at the moment of writing; the atlas renumbering wave of the same evening (ANA-050→001, ANA-052→003, COGOPS 006→011) shows these paths move. If ANA-100-CODA is renumbered, every D-row link rots at once, and the foundation document — whose value is being a stable accumulation point — inherits the rot.
5. **Asymmetry of depth.** The COGOPS rows rest on a claim-by-claim review of fourteen sources (review_000). This CODA pass read five papers and their ledgers but did not read the CODA source corpus (the historical design/foundation/discipline manuscripts and six recovery notes ANA-100 consolidates), nor the `docs/` contract corpus in ANA-100, nor ANA-101's `docs/lean_claim_map.md`. The rows summarize a consolidation's self-description, not the underlying evidence — one level further from the metal than the COGOPS rows sit.

**Judgment:** FOR survives, because the alternative — the foundation document never mentioning the obstruction calculus family at all — is a larger inaccuracy than the fenced, attributed, status-quoting table; and every AGAINST item except (2) is answered inside the change itself (attribution paragraph, source-vocabulary statuses, stopping points per row). Item (2) stands as a named debt, carried into the closing paragraph's "owed" list in general form and into NEXT_AI_PROMPT.md as an explicit repair task.

---

## C-2 — ADOPTED (narrowed): the six-senses obstruction warning

**Location:** Attribution paragraph of the new subsection.
**Change:** States that CODA separates at least six objects called "obstruction" (witnessed report collision; repair-menu exhaustion; linear residual class; raw closure failure; repaired closure; operational refusal), that they are not interchangeable, that this document's obstruction is the first, and that CODA assigns its ownership to `Aleph.Obstruction.O`.

**REASON FOR:**
- ANA-100 §2.0 contains exactly this table, with owners, and §2.1 adds the directed-relation counterexample (`directed_not_obstruction_relation`): an arbitrary irreflexive relation need not be the obstruction relation of any report and demand. The foundation document's central term is therefore ambiguous across the estate in a way a reader cannot discover from the foundation document alone.
- The narrowing matters for this pass itself: D0's row reports FOC residuals and exhaustion results. Without the warning, a reader will naturally read CODA-05's quotient class as a statement about report collisions. It is not.

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **The table's full form cites unreviewed papers.** ANA-100's §2.0 table assigns the linear-residual sense to "ANA-108 and ANA-101," raw closure failure to ANA-110, repaired closure to ANA-108, operational refusal to "ANA-107 and ANA-109." ANA-107/108/109/110 were not read in this pass (they are the *next* pass). The adopted change therefore lists the six senses in prose without the per-sense owner attributions for the unreviewed ones — but even the prose list takes ANA-100's word that those senses exist as described. If ANA-110's Γ₂ is not in fact a raw-closure-failure measure, the warning propagates an error while performing caution.
2. **Ownership not independently censused.** "Reusable ownership stays in `fm/lean/Aleph`" is ANA-100's assertion. This pass confirmed `Coda.witnessed_distinct` etc. exist in ANA-100's own Lean root and that ANA-104 cites `Aleph.Discovery.FiberDescent` — it did not census `fm/lean/Aleph` for an `Obstruction` module with an `O` relation and an `O_symm` lemma. If that module's actual statement differs (e.g. `O` is defined for a fixed demand type only), the foundation document now repeats a pointer that does not resolve as stated.
3. **The foundation document may not need the warning.** Its own usage is disciplined: "projection obstruction" is defined once (§"What the system must preserve") as the incompatible-answers pair. A reader who never leaves the document is never confused. The warning defends against cross-document reading — real, but a different audience than the document's primary one, and it costs the document a paragraph of another paper's taxonomy.

**Judgment:** FOR survives in the narrowed prose form. The full six-row table with owners was **not** imported (see W-3).

---

## C-3 — ADOPTED: the ε-decoder price, in the body

**Location:** §"What the system must preserve", after "For approximate representations, carry forward earlier uncertainty and account for the error introduced at each change in comparable units."
**Change (added text):** "One form of that accounting is exact. If a decoder that reads only the report stays within ε of the answer everywhere, two cases sharing a report have answers at most 2ε apart, so any colliding pair forces ε to be at least half its answer distance. At zero error the bound gives distance zero, which is equality only where the answer space separates points at distance zero. [D3]"

**REASON FOR:**
- The foundation sentence it extends names an obligation (account for approximation error in comparable units) and gives no instance of such an accounting anywhere in the document. CSQ-T2 (`Coda.CSQ.approximate_collision_bound`) is precisely that accounting for the report/decoder setting the document uses, and CSQ-C1 rearranges it into a lower bound: approximation has a *forced* price, not merely an incurred one — the same shape as the document's other load-bearing results (a bound, then a construction or witness meeting it).
- The separation caveat is not decoration: ANA-103's ledger carries a dedicated countermodel claim (CSQ-T2-CNT) showing that in an indiscrete pseudometric, ε = 0 does **not** yield equality. The document's exact-case reasoning silently assumes separated answers; the added sentence marks the assumption at the exact point it first matters.

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **Imported structure the document deliberately lacks.** CSQ-T2 requires a pseudometric on the answer type. The foundation document's contract is stated for exact observations, checkers and refusals; it nowhere supplies a metric on answers, and its §"When several answers would be right" treats answer sets, not answer distances. Inserting a metric bound into a metric-free contract can be read as quietly assuming the metric exists — the document's own founding move is to charge for every such assumption ("Assuming a reader, a persistent object, a comparison… can silently supply part of the answer"). The change charges nothing and names no supplier of the pseudometric.
2. **Evidence class is thinner than its neighbours.** The surrounding body results cite Lean checked in the foundation review itself (notes 1–7, 9, 11). CSQ-T2 was not recompiled in this pass; its package pins Lean 4.34.0-rc1, a release candidate, and its ledger's `VERIFIED` label is that package's own vocabulary. A reader comparing [5] and [D3] will assign them similar weight; they do not have it.
3. **The bound is about decoders, not representations.** CSQ-T2 bounds the *query's* variation on a fibre given an ε-decoder. The foundation sentence is about *memory updates* under change (the Uₐ/m/Fₐ contract immediately above). The analogy (approximation error ↔ update error) is suggestive, not identical: nothing in CSQ-T2 says the error "carried forward" through a sequence of changes stays ≤ 2ε per step, and a careless reader will compound it linearly without warrant. ANA-103 §3 (CSQ-T3) is about Lipschitz queries, a different hypothesis, and even it is only an abstract Lean schema with a prose specialization per its own ledger.
4. **ε is in answer-distance units; the document's costs are reads, questions and budget.** "Comparable units" in the document means the error must be accounted in the same currency as the change that introduced it. The 2ε bound does not convert answer distance into the document's currencies. The change could be read as discharging an obligation it only renames.

**Judgment:** FOR survives, narrowly, because the added text states only the theorem and its separation caveat, attributes it ([D3]), and does not claim the update-compounding or currency-conversion readings items (3)–(4) warn against. Items (1) and (2) are genuine and unrepaired; they are recorded here and assigned to the next AI in NEXT_AI_PROMPT.md.

---

## C-4 — ADOPTED: choice is construction-dependent, in the body

**Location:** §"What the system must preserve", after "Even the existence proof for a decoder on realized reports in `SymbolGame.lean` uses classical choice. The file separately shows how to decode given a way to recover a representative. [5]"
**Change (added text):** "The price depends on the construction. CODA's bridge paper builds the factor on the realized image from explicit witnesses and pays no choice; choice enters there only when a factor must also assign answers to labels no case realizes, and then only from a nonempty target. CODA's unified paper, using a subtype image, pays `Classical.choice` for the factor itself. [D0, D3]"

**REASON FOR:**
- The foundation sentence, read alone, invites the inference that realized-image decoding intrinsically costs classical choice. Two CODA mechanizations of the same theorem separate the variables: ANA-103's `ImagePoint` (a value bundled with an explicit witness and a profile-equality proof) makes the factor choice-free (`Coda.CSQ.exact_on_image`); ANA-100's subtype image pays `Classical.choice` for `image_factor_spec`/`image_factor_iff` (its own axiom report, read in this pass). The document's whole discipline is pricing assumptions at the point of use; a price that varies with construction is exactly the kind of fact it exists to record.
- CSQ-T5 also sharpens *where* the cost truly lives: the empty-source counterexample (fibre constancy on `Empty`, no map `Unit → Empty`) shows the obstruction to a total factor is not choice but the absence of values at unused labels; choice only papers over it when the target is inhabited (`total_factor_of_inhabited`).

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **It does not correct the sentence it follows, and may be misread as doing so.** The `SymbolGame.lean` decoder proof still uses classical choice; nothing in CODA recompiles or repairs that file. A reader skimming will take the addition as "the choice cost was an artifact, now resolved," when the true statement is "a different package, with a different carrier, avoids it." The foundation document's claim about its own reviewed file stands untouched — the change is an addition, and its placement risks implying a retraction that never happened.
2. **The two "same theorems" are not literally the same statement.** ANA-100's factor is a (noncomputable) function on a subtype; ANA-103's is a structure bundling witness and proof, whose "factor" is evaluated at supplied points (`evaluate_factored` requires a supplied factor and checks agreement at that witness, per the CS-Q ledger's runtime notes). Whether the witnessed-image construction yields a *function* with the same universal property, rather than a checked lookup, is a real mathematical question the change's phrasing ("builds the factor") glosses over.
3. **Cross-package axiom claims are ledger-stated here.** ANA-103's axiom posture for `exact_on_image` is taken from its paper text ("This direct witness proof uses no choice"); this pass did not open ANA-103's `Algebra.lean` or its `axiom_report.txt`. ANA-100's side *was* verified against its axiom report. The change therefore rests one of its two legs on an unexamined report.
4. **Aleph already owns a third statement.** ANA-103 §5 itself cites `Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report` and notes "The statement was opened and not recompiled. It is not the same construction as this paper's witnessed image point." So the estate has at least three factor constructions with three price tags; the change names two. A foundation reader could conclude the pricing question is settled between two options when the document's own canonical owner (Aleph) carries a third, unexamined in this pass.

**Judgment:** FOR survives as an addition (not a correction), with the wording kept comparative ("the price depends on the construction") rather than decisive. Items (2)–(4) are assigned to the next AI.

---

## C-5 — ADOPTED (as row content + closing sentence): the continuum boundary and the Mathlib fence

**Location:** D2 row of the new table, and the closing paragraph ("The continuum results (D2) are admitted mathematics with a Mathlib dependency; they bound what finite shadows can decide and derive nothing from the witnessed-difference starting point.").
**Change:** Records that CODA-Q's completion/enclosure theorems are Mathlib-wrapping analytic mathematics (axioms `propext`, `Classical.choice`, `Quot.sound` per its ledger), that enclosure is a bound rather than an identification, and that none of it is derived from witnessed difference.

**REASON FOR:**
- ANA-102 is emphatic and repeated on this point: "The name CODA-Q does not import a quantum interpretation"; "Mathlib completion wrappers used by this paper stay external analytic mathematics until a separate ownership audit says otherwise"; its change log's alignment fence repeats "Aleph Completion.lean is not metric completion." If the foundation document cites CODA at all, the one thing it must not do is let a reader file Q's completion theorems under the Aleph core-only discipline the document's technical notes describe (notes 1–7: Lean core, 4.35.0). The change is the fence, stated at the point of citation.
- The enclosure/identification distinction is the continuum form of the document's own report/answer distinction (a bound on the answer is not the answer), and ANA-100's CODA-09 sampling collision — identical finite samples, integrals differing by exactly 1/84 — is the sharpest finite statement in the five papers of what a shadow cannot decide. The foundation question is about what survives reduction; this is a proved case of what does not.

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **Fencing against a claim nobody made.** The foundation document never asserts a continuum derivation, never cites Mathlib results as Aleph evidence, and its AlephIR sections are about finite artifacts. Adding a prominent "derives nothing" sentence defends a border the document does not cross; repeated across future passes (OR, MUR, FDA, GTLA, LGGR…), this habit bloats the document with negations and dilutes the fences that guard real claims.
2. **The bearing is analogical, not formal.** Q-T1–T5 are standard analysis (the paper cites Bourbaki/Rudin/Tao). Their connection to the foundation question is a moral — names and bounds are not answers — already carried by the document's native examples (the bridge bit, the three-case common-answer example) with checked Lean behind them. Importing the moral from Mathlib-wrapped standard theorems adds citation weight without adding evidence, and could be read as the project claiming completion theory as part of its results. The row does say "admitted mathematics"; whether a skimming reader retains that qualifier is doubtful.
3. **The 1/84 example is PROVED_PROSE on its analytic half.** ANA-100's ledger: CODA-09's positivity/integration argument "is not mechanized here"; the Python replay checks one polynomial instance. The closing paragraph of the new subsection does not repeat the 1/84 figure (deliberately), but the D0 row reports CODA-09 as `PROVED_PROSE`, and a reader following it may still take the general sampling claim as machine-checked. It is not, in that package.
4. **Version skew inside the citation.** ANA-102 is v3.1.1, its ledger "canonical version: 3.1.1," yet its architecture table and §5 lean on CS/CS-Q results stated in papers whose versions moved independently (CS v1.2, CS-Q v3.0.1). The D2 row cites the package as a unit; the unit's internal cross-references are not version-locked to each other in any manifest this pass examined (ANA-102 has SHA256SUMS/MANIFEST, unchecked in this pass).

**Judgment:** FOR survives for the fence (item: the Mathlib fact is exactly the kind of silent-supply the document exists to expose, and silence about it while citing CODA would be worse), but the AGAINST items cap how much weight the row may carry: it reports posture, not results. No Q theorem statement was imported into the body of the foundation document. That restraint is part of this change's definition.

---

## C-6 — ADOPTED (as row content): class / representative / magnitude are three things (A-T9)

**Location:** D1 row of the new table.
**Change:** Reports A-T9's retention statement and its retained regression — under `im C = im d₀`, positivity of the quotient distance, nonvanishing of the projection residual, and equality of leftover classes coincide, yet the canonical representative need not attain the minimum (norm 3 against distance 1) — glossed as "the canonical leftover is not the cheapest repair."

**REASON FOR:**
- The foundation document's irreducibility section already insists that fewest distinctions, shortest description and least work "can give three different answers," and that a *cheapest* claim needs a specified charge. A-T9 is a concrete, retained counterexample to the natural conflation (the leftover the construction hands you = the cheapest leftover), produced by CODA's own review history: the earlier A-T9 was *withdrawn* for omitting the `im C = im d₀` hypothesis, with the counterexample (`V = W = ℚ`, `C = I`, `d₀ = d₁ = 0`, `x = 1`: distance 1, residual 0) preserved in the paper. A claim that survived its own refutation, with the refutation kept on record, is the strongest kind of evidence this estate produces.
- It bears directly on the document's repair sections: "a repair must get it from somewhere" is about distinctions; A-T9 adds that even when the repair space is fully declared, the *named* residual and the *optimal* residual are different objects with different prices.

**REASONS AGAINST / COUNTEREXAMPLES:**
1. **Weakest evidence class in the set.** A-T9's own ledger row: "No single Lean declaration; PROSE PROOF / FINITE CHECKS." The foundation document's body results are Lean-cited; the D1 row quotes the ledger label, but the gloss sentence ("so the canonical leftover is not the cheapest repair") is stated in the foundation document's flat declarative voice, one level stronger than its evidence.
2. **Scope transfer.** A-T9 lives in finite rational coordinate spaces with the coordinate ℓ¹ norm. The foundation document's reports are arbitrary retained records under arbitrary protected questions. The *moral* transfers (representative ≠ optimum); no theorem does. A reader who cites the foundation document for "the canonical residual need not be minimal" in a non-linear, non-finite, or non-ℓ¹ setting is over-claiming, and the row does not fence the transfer.
3. **The regression is one example, chosen by the claimant.** `C(a,b) = (a+2b, 0)`, `x = (0,1)` gives ‖x − Cx‖₁ = 3 vs Φ₁ = 1 — verified arithmetically in this pass from the paper's own numbers, but it is the paper's chosen witness, and the finite checks (`test_a_t9_retention.py`, 40 seeded instances per the change log) were not run. A hostile reading: the gap is an artifact of a skewed projection (the (a+2b) shear), and for orthogonal projections in ℓ² the representative *is* the minimum — the row does not say the phenomenon is ℓ¹/projection-dependent, though the paper's framing implies it.
4. **Redundancy with D0.** ANA-100's CODA-05/06 already separate the quotient class from any particular repair and price the optimum via a dual certificate. D1's point is narrower (the *section* representative vs the optimum) but a reader may experience the two rows as saying the same thing twice, weakening both.

**Judgment:** FOR survives at row scope only. It was **not** promoted into the body of the foundation document, and the gloss is confined to the row. Items (1) and (3) are assigned to the next AI (run the retention tests; state the ℓ¹/shear dependence explicitly or find the general statement).

---

## W-1 — WITHHELD: defining "anomalon" in the foundation document from CODA

**Proposed change:** Add to the foundation document a statement of what an anomalon is, drawn from CODA: ANA-100's mechanism inventory ("`OPEN`: Unrepresented distinctions or unmodeled state transitions exceeding the declared finite repair grammar") and/or ANA-101's `ClosedResidual` terminal state.
**REASON FOR (as constructed):** The project is named Anomalon; its foundation document never defines the word; CODA is the family that uses it as a technical term, and ANA-101 §5.1/§6 gives it a precise finite meaning (d₁x = 0 with positive quotient distance against the declared repair subspace).
**REASONS AGAINST (stronger):**
1. The two candidate definitions contradict each other in scope: ANA-100's inventory entry is an OPEN placeholder for *unrepresented* distinctions (things outside the grammar entirely), while ANA-101's `ClosedResidual` is a fully *represented* cochain state inside the grammar. An unrepresented distinction cannot be a classified cochain state. Importing either one as "the" definition falsifies the other.
2. ANA-101 itself fences its usage: "'Anomalon' is a project-specific name strictly denoting the `ClosedResidual` terminal state… It is not a synonym for every vector x − Cx, nor for every nonzero residual." ANA-100 §8.1 adds that "a 'surviving anomalon' requires explicit closure, observer, and nonvanishing hypotheses. No existence axiom for anomalons is used by the local proofs" — while its own historical ledgers record a declared `anomalon_exists` axiom in the source material (§10.2). The term's evidentiary ground is contested *inside* CODA.
3. The foundation document uses "Anomalon" as the project name throughout, a third sense. Freezing any one technical sense into the foundation document now would retroactively colour every occurrence of the project name — a naming decision of exactly the kind Jeremy has repeatedly reserved to himself (cf. the Aleph/AlephIR and ANA-003 rulings in this same evening's work).
**Disposition:** WITHHELD. The D1 row records ANA-101's narrow use, attributed and fenced, and nothing in the body defines the term.

## W-2 — WITHHELD: importing CODA's six authority policies (CODA-21–26) as constraints on the Retinue handover

**Proposed change:** Annotate the foundation document's "What the Retinue should hand over" section with CODA's coproduct separation, role non-impersonation, authority gap, non-generation, register, and verification-limits policies as established constraints.
**REASON FOR (as constructed):** The handover section discusses exactly the evidence/grant boundary the policies formalize ("Permission to use the result is a separate decision"), and ANA-100 states the six policies as a unified set with Lean-side local models for some (CODA-11's `standing_requires_grant`, `evidence_does_not_supply_grant` are axiom-free).
**REASONS AGAINST (stronger):**
1. Every one of CODA-21–26 is `DECLARED_POLICY` in ANA-100's own ledger: "An adopted rule or organizational choice; any formal result proves only properties of the declared model." The paper itself adds, of Policy 8.4, "this section supplies no proof that an implementation enforces it." Placing them in the foundation document's handover section — which, though labelled a proposal, sits among checked results — would promote adopted rules to the appearance of established constraints. That is the precise promotion the estate's discipline (and this register) exists to block.
2. The seven-guards trap: Policy 8.3's FDA guards g₁–g₇, the finite CODA application's different seven-check firewall, and Aleph's `SevenGuards` record are three distinct records that "sharing the number seven does not identify" (ANA-100's own words). Any summary short enough for the foundation document will blur them; a summary long enough not to is a paper, not an annotation.
3. The foundation document's handover claims are deliberately modest ("This is a proposed use of the council work in the Retinue. The two role systems have different histories."). Bolting a six-policy apparatus onto them changes the section's claim type without new evidence about the Retinue itself.
**Disposition:** WITHHELD. The D0 row states the policies' existence and their `DECLARED_POLICY` class in one clause, which is all the evidence supports.

## W-3 — WITHHELD: importing ANA-100 §2.0's obstruction-ownership table in full

**Proposed change:** Reproduce the six-row table (meaning / mathematical type / owner) in the foundation document.
**REASON FOR (as constructed):** It is the estate's only explicit disambiguation of its central term, with owners — exactly what a foundation document should carry.
**REASONS AGAINST (stronger):**
1. Four of its six rows are owned, per the table itself, by papers not read in this pass (ANA-107, ANA-108, ANA-110) or by ANA-101 in a sense (linear residual) that ANA-101's own text complicates. This pass cannot vouch for the table's accuracy beyond the report-collision row; the next pass (ANA-105–109) and the pass after (returning to CODA for correctness) are the places to earn it.
2. One row is already unstable: the table gives repaired closure as "ANA-108 Γ₂([d₁x])" while ANA-100's own mechanism inventory defines Γ₂ via its FOC packet — the two Γ₂'s (raw `‖d₁h‖₁` vs repaired min) are distinguished *inside* ANA-100 only by a paragraph (§2.0) whose notation the table compresses. Reproducing the compression reproduces the ambiguity.
**Disposition:** WITHHELD in full-table form; the prose warning (C-2) carries what this pass can stand behind.

## W-4 — WITHHELD: any correction to the foundation document "because CODA contradicts it"

**Finding:** No direct contradiction between the five CODA papers and the foundation document was found in this pass. The near-misses, examined and rejected as contradictions:
1. *Choice in the decoder proof.* Foundation: the `SymbolGame.lean` existence proof uses classical choice. ANA-100: its image factor also uses `Classical.choice`. ANA-103: a witnessed construction avoids it. These are three statements about three constructions; none falsifies another. (Handled as addition C-4, not correction.)
2. *The joint report as "least refinement."* ANA-100 §2.1 calls `J(x) = (π(x), N(x))` "the least refinement that keeps both," citing `Aleph.Refinement.Joint`. The foundation document warns that claiming a *least* presentation requires showing every adequate alternative preserves its distinctions. J's leastness is within the class of refinements that keep both π and N — a stated class — so the document's condition is met in form; but this pass did not open `Aleph.Refinement.Joint` to confirm the proved statement matches the prose. Recorded as an open check, not a contradiction.
3. *Acronym expansion.* ANA-101 and ANA-104 headers expand CODA with "Authorization"; ANA-100's CODA-19 fixes "Authority" as author-fixed and records earlier expansions as withdrawn; ANA-102/103 use "Authority." This is an inconsistency *inside* CODA, not between CODA and the foundation document (which never expands the acronym). The new subsection records it without normalizing — normalizing CODA's headers is CODA-pass work, not foundation-document work.
4. *Layer counts.* ANA-101's architecture table lists nine rows (FOC…GTLA) while calling them "eight operational layers"; ANA-100's Definition 8.1 counts eight components with GTLA as architecture, not a component. Internal CODA inconsistency; the foundation document makes no layer-count claim. Noted here so the return-to-CODA pass picks it up.
**Disposition:** No corrective change made. Items 2–4 are debts recorded for the chain.

---

## Counts

- Changes adopted into the document: **4** (C-1, C-2, C-3, C-4) plus **2** adopted at row scope only (C-5, C-6) — 6 adopted, of which 2 touch the body text (C-3, C-4), 1 adds the appendix subsection (C-1, carrying C-2, C-5, C-6).
- Changes withheld: **4** (W-1, W-2, W-3, W-4 — W-4 being the null correction, recorded as a finding).
- Counterexamples / reasons against raised: **25** across the adopted changes (C-1: 5, C-2: 3, C-3: 4, C-4: 4, C-5: 4, C-6: 4, plus the narrowing note in C-2) and **8** across the withheld items (W-1: 3, W-2: 3, W-3: 2, W-4: 4 near-misses examined) — **33** total entries, of which the unrepaired ones are enumerated in NEXT_AI_PROMPT.md.
- Document size: 54,671 B → the staged revision adds the CODA subsection (≈5.9 KB) and two body sentences; no existing text was deleted or rewritten.
