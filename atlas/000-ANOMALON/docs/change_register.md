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

---

## CODA pass II — ANA-105 through ANA-109 and review of pass I

**Revision checked** `4ff2c8c5ef9343ca5ea2f6500b9482a901cc1abb` on PR #1785. The `atlas` and `fm/lean` trees match the foundation links at `771b2ebc224ea4cc260999410208d853e473ddef`. The foundation document is the only accumulation point. No paper, deposited artifact, implementation or ownership assignment changed. **AuthorityEffect: None.**

Read the five complete manuscripts (including ANA-109's `coda_gtla_monograph.md`), their `paper_claim_ledger.md` and `paper_change_log.md`, and the cited implementations for the claims below. ANA-110 was opened for its terminology, §1.3 and ledger E1–E6 only. The review of earlier CODA work is targeted. The local atlas packet query could not reach PostgreSQL. The source references here come directly from the pinned Git trees.

### Evidence from this pass

Ledger labels in D0–D9 are quotations from each package. The following checks are independent of those labels. For each complete build, from the package's `lean4/` directory, ran `lean --version`, `lake build`, then `lake env lean Census.lean`. Compared the named axiom lines with `axiom_report.txt` ignoring ordering and whitespace. All eight matched. ANA-100's separate `lake env lean AxiomAudit.lean` also passed. A count covers the listed declarations only. The tests below used Python 3.12 and `python -m pytest -q` with the indicated paths relative to each package's `code/tests/` (ANA-100 run from `code/`, the others from the package root).

| Package | Fresh Lean result | Fresh Python result |
| --- | --- | --- |
| ANA-100 | 4.33.0, 20. Both image factor specification and equivalence use `Classical.choice`, uniqueness uses `Quot.sound`, 17 have no dependencies. | `test_coda_core.py` had 51 passes and one failure in `test_evidence_without_grant_and_actual_legacy_counterexample`. See II-2. |
| ANA-101 | 4.34.0-rc1, 73. `Coda.A.quotient_universal` uses `Quot.sound`. No single A-T9 declaration. | `test_a_t9_retention.py` 3 passed, including 40 seeded compatible cases and the unrelated projection regression. |
| ANA-102 | 4.34.0-rc1, source and ledger only. | No run. |
| ANA-103 | 4.34.0-rc1, 80. 75 without dependencies. See II-4 and II-5. | Entire `code/tests` 103 passed. |
| ANA-104 | 4.34.0-rc1, 35. Of CS-T1–T5 only `family_observation` uses an axiom, `Quot.sound`. | No run. |
| ANA-105 | 4.34.0-rc1, 25. OR-T1–T3 and the empty-support implication have no dependencies. | `test_coda_or.py` 15 passed. |
| ANA-106 | 4.34.0-rc1, 43. Composition, pasting, collision transport, concrete no-terminal example and Boolean sum laws have no dependencies. | `test_coda_mur.py` 36 and `test_mur_finite_contract.py` 10 passed. |
| ANA-107 | 4.34.0-rc1, 16. T5/T6 use `propext`. T2, C1, T7 and T8 have no dependencies. | `test_coda_fda.py` 18 and `test_fda_pipeline_integration.py` 41 passed. |
| ANA-108 | 4.34.0-rc1. Stopped the optional full build during the Mathlib clone. Ran `lean TerminalCompleteness.lean` and `lean L20AKernel.lean` directly. All 7 and 5 respective axiom queries reported none. | `test_finite_obstruction.py` 18 and `test_foc_conformance.py` 8 passed. |
| ANA-109 | 4.34.0-rc1, 21. T1–T5 have no dependencies, the T6–T10 evaluator and disjointness results use `propext`. | `test_coda_gtla.py` 35 and `test_review_regressions.py` 55 passed. |

In `fm/lean`, Lean 4.35.0, ran `lake build 'Aleph.«0.2.1.3.1.FiberWidth»' 'Aleph.«0.0.0.0.4.Refinement»'`. All 16 jobs completed, with deprecation warnings. This included `FiberDescent` and the obstruction owner. The axiom outputs below are from this run. Rechecking an owner does not imply that a bridge to CODA was compiled.

### Pass-I dispositions

The individual numbers control. The pass-I counts paragraph adds a narrowing note to the 24 numbered objections under C-1…C-6 and discusses W-4 separately. All 24 and the four W-4 near-misses are addressed here. W-1–W-3 are reconsidered below. Exact before/after quotations for narrowing follow the decisions.

| Item | Disposition | Why, or what would settle it |
| --- | --- | --- |
| C-1(1) | STILL OPEN | Compared each main Markdown file against its entry in `MANIFEST.sha256` for ANA-102–109. All eight differ. A fresh source build cannot repair deposit identity. Need versioned reconciliations for the aligned sources, including missing provenance for 100/101. Preserve historical deposits. |
| C-1(2) | REPAIRED — by evidence | The absence of any replay is repaired by the table above. The CODA-12 historical check failed and D0 now says so. II-2 and II-10 retain the independent gaps. |
| C-1(3) | REPAIRED — by evidence | CODA-19 and ANA-100 §2.0 distinguish witnessed relation, leftover and diagnostic. D1 specifies the image, D8 the two quotient spaces, D9 the program branch. Nothing identifies a Lift–Forget round trip with a linear quotient. |
| C-1(4) | REPAIRED — by evidence | Compared both Git revisions and resolved each paper and ledger at the full base SHA. Renumbering a later branch leaves those tree entries intact. Long-term availability still depends on the host retaining the objects. |
| C-1(5) | STILL OPEN | Read ANA-101's claim map and sampled ANA-100's contracts and normal forms. That does not recover the seventeen historical sources. Need the source inventory, exact transcripts and claim-by-claim checks. Neither the manifest nor the archived CD-12 file exists in this tree. |
| C-2(1) | REPAIRED — by evidence | See II-3 and II-10. ANA-110's notation and §1.3 explicitly use raw closure. ANA-108 §6 allows a second repair. FDA-C1 and GTLA-T9 are about outcomes. |
| C-2(2) | REPAIRED — by evidence | Censused `O` and `O_symm` under `fm/lean/Aleph`. In `0.0.0.0.3.Obstruction.lean` lines 48–49 and 157–159, arbitrary types X, R, Q give `pi a = pi b ∧ need a ≠ need b`. Symmetry has no axiom dependencies. The separate `AlephCore.Kernel` namespace does not change the cited name. |
| C-2(3) | REPAIRED — by evidence | D8 and D9 now present an actual ambiguity within the appendix. One scalar example yields two outcomes. It earns the warning even for a reader who follows no links. |
| C-3(1) | REPAIRED — by narrowing | II-4 requires the task to supply the answer pseudometric. `atlas/ANA-004-SYMBOLGAME/lean/SymbolGame.lean` lines 12395–12414 supply only nonnegativity in `QMetric` and a Boolean example. The interface lacks symmetry and a triangle law. |
| C-3(2) | REPAIRED — by evidence | Rechecked `Coda.CSQ.approximate_collision_bound`, `metric_zero_error_implies_equality` and `pseudometric_zero_error_does_not_imply_equality` on 4.34.0-rc1. All three report no axiom dependencies. |
| C-3(3) | REPAIRED — by narrowing | II-4 restricts the estimate to a single readout. MUR adds recorded charges. CSQ-T3 takes a supplied monotone scale. Neither gives an update recurrence. |
| C-3(4) | REPAIRED — by narrowing | II-4 names answer-distance units and leaves conversions owed. A rescaling of distance changes ε without changing the number of probes. |
| C-4(1) | REPAIRED — by evidence | Opened `SymbolGame.lean` lines 235–259. `unique_realized_decoder_iff` selects by `Classical.choose`. `decode_with_section_correct` takes a section and its right-inverse law. Left the review's sentence intact. |
| C-4(2) | REPAIRED — by evidence | ANA-103 `lean4/Algebra.lean` lines 32–78 gives an actual function, agreement on injected points, invariance under equal values and function uniqueness. This is the corresponding recovery property on a different carrier. No witness selector on the bare subtype follows. |
| C-4(3) | REPAIRED — by evidence | Both stored and fresh axiom reports agree for ANA-100 and 103. See II-5 for the distinction between existence, uniqueness and totalization. |
| C-4(4) | REPAIRED — by evidence | Rebuilt `Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report`. Its exact right side is `Recoverable p q ∧ (Nonempty R → Nonempty Q)`, with `propext`, `Classical.choice`, `Quot.sound` for the equivalence. |
| C-5(1) | REPAIRED — by evidence | ANA-102 `lean4/Algebra.lean` directly imports Mathlib completion, rational instances and real square roots. This dependency is needed to interpret D2's ledger. |
| C-5(2) | REPAIRED — by narrowing | II-6 replaces the broad claim about finite shadows with the actual analytic scope. Q-T4 bounds error and does not require strict inequality between the value and midpoint. |
| C-5(3) | REPAIRED — by evidence | `test_sample_collision_has_exact_positive_area_difference` passed. `code/coda_core.py::sample_collision` squares u(u−1/2)(u−1) with u=x/10 and integrates coefficients using `Fraction`. Equal values at 0,5,10, difference 1/84. Only that example is used. |
| C-5(4) | STILL OPEN | The common Git pin fixes the versions read together. It does not establish release compatibility. Need a matched version map for Q 3.1.1, CS 1.2 and CS-Q 3.0.1 with verified artifacts and cross-package interfaces. No such check was made by the standalone builds. |
| C-6(1) | REPAIRED — by narrowing | II-7 keeps the A-T9 ledger class and stated rational terms. The three tests do not turn the result into a Lean theorem. |
| C-6(2) | REPAIRED — by narrowing | II-7 confines the example and the closing sentence to projection representatives under ℓ¹. No implication for arbitrary stored records. |
| C-6(3) | REPAIRED — by evidence | Independently checked both projections with `is_projection`, `residual` and `LinearRepairProblem.quotient_l1_distance`. Details in II-7. The random test alone does not check the quoted shear. |
| C-6(4) | REPAIRED — by evidence | D0's matching primal and dual certify an optimum. D1 varies the projection while holding the optimization problem fixed. The second test distinguishes the two claims. |
| W-4(1) | REPAIRED — by evidence | The three constructions in C-4 and the separate Symbol Game proof can coexist. ANA-103's total proof does contradict the pass-I account of where choice is used. Corrected in II-5. |
| W-4(2) | REPAIRED — by evidence | `0.0.0.0.4.Refinement.lean` lines 33–62, `joint_adequate`, `joint_eq_iff`, `joint_least`, all without axiom dependencies. See II-12 for the precise class. |
| W-4(3) | STILL OPEN | The headers of 101, 104, 105 and 106 all print “Authorization”. CODA-19 fixes “Authority”. The return pass needs a logged source resolution preserving the historical forms. This pass has no remit to change paper headers. |
| W-4(4) | STILL OPEN | 101, 104–106 and the GTLA monograph still number GTLA as row nine under eight-layer language. 107 and 108 explicitly call the table runtime order. Need the return pass to reconcile the table captions with ANA-100 Definition 8.1. |

### Decisions on the foundation text

**II-1 — ADOPTED, attribution and replay note, D4.** **REASON FOR** — Five papers have become ten. The previous account of unrun checks would misdescribe this addition. D4 separates ANA-104's citation from the fresh Aleph dependency build and records CS-T5's axiom-free mechanization of the declared terminalizer check. **REASONS AGAINST** — A successful census may miss declarations and cannot expose every circular premise. The source pin differs from the review pin. No current build updates an old archive. Keep the pins and partial runs explicit. The review of D2 is source-only.

**II-2 — ADOPTED, D0 scope and failed replay.** **REASON FOR** — `Boundaries.lean::transport_factor` consumes a square and a target factor, while CODA-08 is the Boolean triangle. Neither is a tie theorem. The 20 checks span the package. CODA-09 has the one replay described above. The CD-12 test failure requires a downgrade. **REASONS AGAINST** — Missing inputs do not refute the counterexample. In the current `code/coda_discipline_core.py` lines 263–331, e and g have the same endpoints, one middle point and identical legs (0,). The checker counts distinct dictionary keys. The current `test_coda_discipline.py::test_cd12_faithful_groupoid_embedding_and_two_level_cost` checks that count and costs, with no call to the archived audit. `audit_legacy_embedding.py` first needs `source_manifest.json` and then `docs/source_archive/coda_discipline_core.py.txt`. Both are absent. Retain the ledger's `FINITE_COMPUTATION` attribution, source inspection and Lean `constant_map_not_injective` separately. GTLA's finite regular action does not settle CODA-17.

**II-3 — ADOPTED, qualified owners and closure example.** **REASON FOR** — C-2 and W-3 now have direct corroboration from the owners. **REASONS AGAINST** — Copying ANA-100 §2.0 would erase the weights and could turn exhaustion into a fixed global predicate. ANA-110's notation is unweighted on C². A general exact sequence connecting the kernels remains a proposal in ANA-108. Keep the six senses in prose and compute a single separating example. W-3's verbatim table stays **WITHHELD**.

**II-4 — ADOPTED, decoder bound and D3.** **REASON FOR** — The checked conclusion is ε + ε using symmetry, triangle, monotonic addition and transitivity. Division by two belongs to the real-valued reading. **REASONS AGAINST** — An indiscrete pseudometric hides every difference. A decoder need not attain the lower bound. The estimate does not cover set-valued successes, update stability or cost conversion. Keep only the supplied-distance example. The closing phrase “an exact price” is withdrawn because a lower bound alone gives no optimal construction.

**II-5 — ADOPTED, choice paragraph and D3 extension.** **REASON FOR** — ANA-100 `Foundations.lean` selects a witness from an existential. ANA-103 `exact_on_image` uses `fun pt => q pt.witness` without axiom dependencies. Its `image_factor_unique` uses `Quot.sound`. Lines 218–228 of `Algebra.lean` use `Classical.choose hz` on a realized label and `default` off the image, the reverse of the implication in the old gloss. The proof takes `[Inhabited Y]` and uses `propext`, `Classical.choice`, `Quot.sound`. **REASONS AGAINST** — A witness may already contain the answer. Existence of this function does not yield a procedure to recover a witness. Aleph states a logical condition on existence, without assigning a computational cost or showing choice indispensable. Do not transfer these dependencies to every decoder.

**II-6 — ADOPTED, D2 and closing scope.** **REASON FOR** — Q-T1–T3 concern completion and extension. Q-T4/T5 use real inequalities and bisection. At lo = 0, x = 1, hi = 2 the midpoint equals x, contradicting “never”. **REASONS AGAINST** — The old language may mean that an enclosure does not identify the value. That valid point survives the correction. An independent analytic replay and the compatibility check in C-5(4) remain outside the evidence.

**II-7 — ADOPTED, D1 and closing scope.** **REASON FOR** — In rational coordinates take d₀ = (1,0)ᵀ, x = (0,1) and C(a,b) = (a+kb,0). At k = 2 and 0 the residuals are (−2,1) and (0,1), respectively. Both problems minimize |t|+1 at t = 0. **REASONS AGAINST** — The second projection attains the minimum. Dropping image equality permits C = I and d₀ = 0, with zero residual at x = 1 but distance 1. No claim about other norms, all optimizers or persistent registration survives those controls.

**II-8 — ADOPTED, D5.** **REASON FOR** — ANA-105 `Algebra.lean` constructs a triple and checks uniqueness by its projections. `gluing_requires_overlap` and `incompatible_countermodel` supply necessity and the Boolean failure. **REASONS AGAINST** — Three constraints x=y, y=z, z≠x can each have solutions with no common assignment. That is a different problem from joining two supplied pairs. `D01D02Records.lean::HasAuthority` includes target binding, a supporting arrow and local flags. `L02SupportSieve.lean` exposes the old target mismatch. `code/coda_or_core.py::evaluate_comparison_authority` normally requires *all* sources to support, stricter than one. OR-T8 defines the assumption as False. None of this discharges GTOR-21 or establishes impossibility. Keep authorized cover gluing open.

**II-9 — ADOPTED, D6 and the two-case replay in the body.** **REASON FOR** — `Algebra.lean::collision_transports` transports equality. `T01CertificatePasting.lean` composes squares. With a change of question, check whether the target demand still separates the pair (ANA-106 §3 prose). A constant target demand loses that inequality even with the identity state map. **REASONS AGAINST** — No failure of the new, weaker task follows. Global injectivity of an answer translation would suffice but is unnecessary. `L02TerminalNonBypass.lean` has a commuting Bool-to-Unit example with no terminal. In `T03T04T05LossNoCreation.lean`, `lossy_no_creation` projects `noThirdAuthoritySource`. `T04LossAlgebra.lean` takes associativity as a field, whereas `loss_sum_assoc` checks the Boolean instance. `code/coda_mur_core.py` adds rational masses, checks a finite carrier and cannot identify a repeated charge with newly lost information. Withhold an additive error law.

**II-10 — ADOPTED, D7 and D8, separate sources.**

- **D7 REASON FOR** — `GtfdaAuthorityCore.lean` indexes `Authority` by a packet and path. A missing supplied packet is `none`. `FDA.lean::standing_sound` requires two soundness hypotheses. Its unit countermodel makes verification and the recorded grant true while truth is false. **REASONS AGAINST** — A packet with empty carrier exists, so `uniform_non_creation` has an impossible premise. The Lean record does not enforce finite enumeration or derive its propositions from Python. `coda_fda_core.py` accepts attestations. The separate `coda_fda_pipeline.py` checks bound candidates, stage snapshots and two runs. Agreement cannot exclude a transient change or validate the verifier's meaning. No automatic embedding of operational into regime standing was found.
- **D8 REASON FOR** — ANA-108 §2 and `code/foc_core/diagnosis.py::diagnose` price both repair images. A feasible annihilator alone can miss a direction. At A = e₁, x = e₃, z = e₂ it pairs to zero but the distance is 1. Require equal feasible primal and dual objectives. D8 distinguishes the real strong-duality statement from the exact rational scope of the Python certificate. **REASONS AGAINST** — `TerminalCompleteness.lean` case-splits on image membership and `d1 x = z2`. A repaired reading requires instantiating the latter in the second quotient. `L20AKernel.lean::FOCSep` supplies positive definiteness twice, kernel identification and preservation of zero (P1–P4). `FOC.lean::separator_exists` gives nonzero pairing, without a coordinate box or an optimal objective. Real compactness does not certify rational attainment. A replay showing no improvement rules it out only on that list. The full Mathlib build, a mechanized numerical LP theorem and the general raw-to-repaired bridge remain separate debts.

**II-11 — ADOPTED, D9.** **REASON FOR** — `T02MasterNormalForm.lean` reads supplied flags and natural distances. `T03AuthorityFirewall.lean::observation_collision_distinct_authority` exhibits equal distance pairs with opposite `IsAuth` outcomes. This instantiates the pattern of `Aleph.Obstruction.O` on the indicated report and demand by inspection. The Python implementation also exposes a concrete limit on the monograph's claim about the second distance. **REASONS AGAINST** — The Lean theorem never computes the distances or authenticates a licence. Python's `ProblemInstance` can construct an unauthenticated token from a Boolean. The GTLA-06 ledger language about a verified external seal needs review against §5.1. `T01SpanPullback.lean` gets subadditivity by defining the cost as the sum. The copy of `A.lean` is vendored. None of these supplies a composition theorem for the architecture or a second owner for the companion results.

**Exact replay for II-3, II-10 and II-11.** Run each block with the named package's `code/` on the import path, in separate interpreters. These are observations of the pinned implementations. ANA-110's raw value follows directly from its definition. The absent a₂ field is the reason the second evaluator cannot express the same repair terms.

```python
# ANA-108
from sympy import Matrix
from finite_obstruction import FiniteObstructionPacket, diagnose
p = FiniteObstructionPacket.create(d0=Matrix.zeros(1, 0), d1=[[1]],
                                   a2=[[1]], w1=[1], w2=[1])
r = diagnose(p, [1])
assert (r.phi1.value, r.gamma2.value) == (1, 0)
assert r.gamma2.repair == Matrix([-1])
assert r.phi1.duality_gap == r.gamma2.duality_gap == 0
assert r.diagnostic.value == "CoherentResidual"
```

```python
# ANA-109
from sympy import Matrix, Rational
from coda_gtla_core import ProblemInstance, execute_master_normal_form, TerminalKind
p = ProblemInstance("example", "data", ("c",), (0,), (0,), {0: 0},
                    {"U": (Rational(0),)}, {("U", "U"): True},
                    Matrix.zeros(1, 0), Matrix([[1]]), Matrix([1]))
t = execute_master_normal_form(p).terminal_outcome
assert (t.phi1_distance, t.gamma2_distance) == (1, 1)
assert t.kind == TerminalKind.REFUSED
```

**II-12 — ADOPTED, least joint report in the appendix.** **REASON FOR** — With total readers for both coordinates, `joint_least` supplies exactly the pairwise implication in the foundation test. **REASONS AGAINST** — A constant demand needs no distinction even when the old report distinguishes every case. Requiring both readers changes that comparison. The theorem gives neither a least program nor an efficient way to obtain the answer. Keep it out of the general learning contract.

**II-13 — WITHHELD, promote a global definition of “anomalon” (W-1).** **REASON FOR** — A single term would simplify the project introduction. **REASONS AGAINST** — ANA-101's classified closed leftover, the unrepresented cases in ANA-100's inventory and the `closedResidual` constructor carrying an identifier and distance in ANA-109 have different domains. The raw/repaired example defeats identification by notation. Preserve the attributed local uses pending the return pass.

**II-14 — WITHHELD, impose CODA-21–26 on the Retinue (W-2).** **REASON FOR** — There are executable checks for refusal and separate roles. **REASONS AGAINST** — No reviewed path implements the six policies for this handover. Each record below answers a different question.

| Source inspected | Checks in source order or by the source's own identifiers |
| --- | --- |
| ANA-107 FDA-D3, `code/coda_fda_core.py::derive_guards` | g₁ accepted, g₂ deterministic, g₃ zero residual mass, g₄ skeleton preserving, g₅ exhaustive, g₆ no pending lift, g₇ no refusal. When a valid packet is supplied g₅ checks candidate identifiers. |
| Historical finite CODA application firewall as described in ANA-107 `README.md` line 68 and ANA-100 `normal_forms/coda_nine_layer_stack_and_descent_foundations.md` §4 | Role separation, exact arithmetic, dual witness validation, cocycle consistency, authority gap, non-terminal budget, verification limits. These are textual specifications. The implementation at the historical ref cited in ANA-109 could not be fetched in this repository. |
| `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean::SevenGuards` | `replayHash`, `matchingReplay`, `terminalizer`, `exhaustive`, `zeroDefect`, `descentWitness`, `fresh`. No FDA adapter is established. |

There are at least three distinct specifications. Even a similarly named implementation need not be the historical app. In `omega_engine_applications/omega_codex_apps/codex_papers/domain/coda/halt_guards.py`, `SevenHaltGuards.evaluate` checks carrier, evidence size, dual flag, loss-ledger flag, licensed lift, budget and role split. Its CLI example supplies the flags. In `code/rust/wdp/coda/q/coda_stack.rs`, `SevenHaltGuards::verify` checks carrier, witness ID, lift licence, trace, budget and role inequality. Its seventh comment precedes `Ok(())`. These were read, not run. Do not cite either as evidence for the historical application or the FDA derivation. Resolving the historical source and the competing runtime names remains open.

### Exact wording of the narrowings

**II-4, C-3(1,3,4)**

Before

> One form of that accounting is exact. If a decoder that reads only the report stays within ε of the answer everywhere, two cases sharing a report have answers at most 2ε apart, so any colliding pair forces ε to be at least half its answer distance. At zero error the bound gives distance zero, which is equality only where the answer space separates points at distance zero. [D3]

After

> For a single readout, suppose the task supplies a pseudometric on answers. If one report-only decoder stays within ε of the answer everywhere, two cases sharing a report have answers at most ε + ε apart. With real distances, half their distance is a lower bound on the uniform error. At zero error we can infer equality only if distance zero separates answers. This prices one decoder in answer-distance units. We still owe a rule for propagating error through updates and any conversion to reads, questions or budget. [D3]

**II-5, C-4**

Before

> The price depends on the construction. CODA's bridge paper builds the factor on the realized image from explicit witnesses and pays no choice; choice enters there only when a factor must also assign answers to labels no case realizes, and then only from a nonempty target. CODA's unified paper, using a subtype image, pays `Classical.choice` for the factor itself. [D0, D3]

After

> The price depends on what the decoder receives. The subtype used in the unified CODA paper records that a witness exists. Its decoder uses `Classical.choice` to select one. Give the decoder a point with the witness attached and it can simply read the query there. Fibre constancy makes that answer independent of the witness. This second construction supplies no way to obtain a witness from a bare label. [D0, D3]
>
> What if the decoder must answer even on unused labels? For report type R and answer type Q, Aleph's `FiberWidth` gives the exact additional condition beyond recovery on realized reports. If R has an element, Q must have one too. With no cases, one label and no possible answers, fibre constancy holds and a total decoder is impossible. The Aleph equivalence uses `propext`, `Classical.choice` and `Quot.sound` (Lean 4.35.0, [rechecked](https://github.com/dbccpage/omega_codex/blob/771b2ebc224ea4cc260999410208d853e473ddef/fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean)).

**II-5, D3**

Before

> a total factor on unused labels needs a section or, from an inhabited target, choice (CSQ-T5).

After

> the function on `ImagePoint` respects equal profile values. Its uniqueness uses `Quot.sound`. The total construction (CSQ-T5, `VERIFIED`) uses choice for realized labels and a supplied default elsewhere.

**II-6, D2**

Before

> a returned midpoint is never the enclosed number.

After

> The midpoint can equal the enclosed number, but the half-width bound alone does not establish equality.

**II-6, C-5(2)**

Before

> they bound what finite shadows can decide and derive nothing from the witnessed-difference starting point.

After

> they give completion and enclosure results under supplied analytic assumptions. A finite sample collision is a separate argument (D0).

**II-7, C-6(1,2)**

Before

> ties them only under `im C = im d₀`, and its retained regression has a representative of norm 3 where the quotient distance is 1, so the canonical leftover is not the cheapest repair.

After

> concerns finite rational coordinates with the ℓ¹ norm. For C² = C and `im C = im d₀`, positive distance is equivalent to x − Cx being nonzero. Subtracting d₀f preserves both. At x = (0,1), C(a,b) = (a+2b,0) gives norm 3 against distance 1. With C(a,b) = (a,0) the norm is 1 for the same repair image. Pass II checked both examples.
