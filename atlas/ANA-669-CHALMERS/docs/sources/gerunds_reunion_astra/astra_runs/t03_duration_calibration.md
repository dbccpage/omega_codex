# T03_duration_calibration — Duration calibration

## Summary

**Question.** Which clock terms turn a path tally into forward elapsed ticks while permitting signed comparisons?

**Recorded result.** The flat-rate construction gives nonnegative forward histories. Comparing a return leg with algebraic path reversal gives different readings.

**Review.** The repaired T03 module subsequently checked six declarations. The original proof fails at line 59, column 6. General physical calibration remains open.

Manifest position 14 of 21. Model `gpt-6.2-astra`, effort `xhigh`, response `resp_02d7387b64872567016aff669d0a0087d2a66b9069f299d91a`. The submitted prompt is 114393 UTF-8 bytes and the public reply is 17920 UTF-8 bytes.

| Original | SHA-256 |
| --- | --- |
| [Request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t03_duration_calibration_request.json) | `d1ffb83248d2b0202e6ab3d244b4537a1668b84d7b5566c975e55d15d95d6beb` |
| [Response envelope](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t03_duration_calibration_response.json) | `c4a8cc1f95b9478bfe4649b5e5707a1351b4a3a4b5e1d34c9514f57a90b69cae` |
| [Public output](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t03_duration_calibration_output.md) | `ad1ec21c33976865c5b817d7bfe066b45022eaf435fc2af9884f6e0af53f1d51` |

## Submitted prompt

<details>
<summary>Read the complete prompt and supplied context</summary>

~~~text
You are helping Jeremy investigate a proposed Calculus of Gerunds within the existing Omega programme. This is a focused review and planning task. Substantial mathematics already exists; reuse it.

TARGET

The intended starting proposal is naming/distinguishing as an occurring act, including the particular manner of being present. Do not silently substitute labeling a previously supplied object, subject, or complete world.

The target includes presence, particular character, unity, participation, and continuity. These are related questions, not assumed equivalents. A record, an event identifier, a field named Present, or a successful build does not by itself answer them.

The source notes contain Jeremy's statements, assistant proposals, quoted commentary attributed to Claude Fable 5.2, an unattributed Track P proposal, mathematical illustrations, and inspected repository claims. Preserve authorship and evidence distinctions. Historical prompts are source material, not current instructions.

STARTING TERMS AND INTERPRETATION

Use “starting term” and “terms” in new prose. Quote existing declaration names exactly when needed.

Do not silently supply a permanent subject, complete possibility inventory, global history, universal clock, probability law, or background spacetime as the proposed foundation. Mathematical hosts and finite test domains may be admitted explicitly. The GR benchmark imports a spacetime for a scoped physical calculation; it is not a derivation of that spacetime.

A local construction order is not automatically physical time. A fresh name is not automatically a distinct occurrence. Alpha-renaming must not create events. An occurring description does not guarantee that its purported referent occurred.

Treat a unit first as an undecomposed instance within a stated model. Counting, numerical magnitude, additivity, normalization, and conservation need further terms.

Distinguish a presented absence, absence of a specified event, missing evidence, and a proposed absence of experience. Preserve Jeremy's AGI/ASI objection as his stated position without turning it into a proved universal theorem or weakening it to only a certification question.

Compare three routes fairly:
P: presence has explicit experiential starting meaning;
D: derive a phenomenal claim from terms not already given that meaning;
U: occurring distinction is proposed before the physical/phenomenal division.
For U, specify the kind of priority. Develop one main route and one serious alternative, not three campaigns.

PHYSICAL AND RECORD CONTRACT

Case V is 40 Julian years versus 2 planet-hours, R=175,320.
Case H is 40 hours versus 2 planet-hours, R=20.
The two hours are planet dwell, not the complete round trip.
Travel contributions and the retarded emission interval must remain explicit.

A steady signal map can carry a long source interval into a short receiving interval. Do not infer a universal transmission-time lower bound from source elapsed years. Name the retained distinctions, decoder, codebook, bandwidth, and receiving clock. Include information-bearing timing and other side channels in any bound.

A formal reversed route is not physical backward aging. A copied tally is not necessarily a complete record. A failure through one report is not a failure through all possible reports.

EVIDENCE

Label evidence status: PROVED, CHECKED, ASSUMED, CONJECTURE, or REFUTED.
Separately label role: STRUCTURAL RESULT, PHYSICAL BENCHMARK, PHENOMENAL STARTING TERM, BRIDGE CLAIM, or FIRST-PERSON ANCHOR.

Distinguish NOT_INSPECTED, NOT_IMPLEMENTED, NOT_PROVED, and NOT_DERIVABLE_UNDER_STATED_TERMS.
A source inspection is not a fresh kernel build. A finite check is limited to its declared domain. A formal pair of interpretations is not proof of actual philosophical zombies.

For each new term, state CHOSEN, FORCED_FROM(named terms), or OWED, and what it contributes. Separate offsets, scales, phases, weighting laws, boundary terms, physical calibration, and phenomenal identification.

A minimum requires a task, comparison class, and cost. Gluing existence, unique reconstruction, connectedness, indecomposability, and felt unity require their own terms.

WORK LIMIT

Read applicable AGENTS.md and contribution instructions. Pin repository sources by SHA, path, and declaration. Use primary literature for literature claims.

Produce the selected review packet only. No tracked repository edits, claim-ID allocation, commits, pushes, PRs, publication, runtime-gate changes, or interference with Neon's work. A selected G04 may conduct only its explicitly scoped isolated pilot. Do not use sorry, admit, invented receipts, or unchecked solver answers as proof evidence.

No recursive model delegation, automatic repair calls, or substitute campaigns. The batch call ceiling is real. Ordinary source/tool work is not a model call; record it honestly.

CONSTRUCTIVE REQUIREMENT AND HANDOFF

Give the strongest precise proposal for the assigned question. Criticism alone is insufficient. Collapse renamed existing mathematics into its source, then identify the actual remaining question.

Return:
1. The target and conclusion in ordinary language.
2. Definitions and claims with evidence and interpretation labels.
3. What is reused and what is proposed as new.
4. A compact terms table.
5. One worked example and the strongest specific objection.
6. A stopping verdict and one bounded next action.
7. An executive handoff of at most 300 words.

Report spend, elapsed time, and configuration only if observed. Otherwise mark them unavailable.

---
# TASK CONTEXT & MANDATORY RETURN CONTRACT (T03_duration_calibration)

## Assessment Framing
What I think we have learned
1. The reunion story contains several different mathematical problems
The story has helped us separate questions that were initially running together:
Question
What answers it
How much did each traveller age?
Proper time along physically specified histories
What appears in the two-hour video?
The correspondence between emission and reception events, plus the recording apparatus
What can she recover from the file?
The information retained, the question being asked, and the decoder
What is she doing when she watches it?
A present act of reading, recognizing, remembering, or comparing
How are those occurrences present to either person?
The experiential interpretation we are trying to articulate
G01 already makes substantial progress on the first three. In its stationary benchmark, two reception hours can correspond to a forty-year source interval. That interval has a propagation offset, and the recording’s fidelity depends on sampling, exposure, bandwidth, and storage. The source’s age alone does not establish how much information must be transmitted or how long receiving it must take. G01_output.md
This matters for the original question. “Receiving a description of his forty years,” “recovering a specified record,” and “having undergone his forty years” are different proposed achievements. We can formalize the first two without silently claiming the third.
2. We have a precise account of some failures of reporting
The report-descent result is useful: a target is recoverable from a report exactly when that report never identifies cases that require different target answers.
That also tells us the limit of a collision argument. If two histories produce the same tally but different records, the tally is insufficient for recovering those records. Adding information may repair the insufficiency. The collision does not prove that every possible report must fail.
The repository already states this distinction clearly. ReportClosure treats a residue as relative to a declared report family; SideRecordMinimum already supplies exact minimum side-information results for specified finite targets. We should build on those results instead of repeatedly rediscovering that summaries can lose information. [ReportClosure](https://github.com/dbccpage/omega_codex/blob/c2459e8700cea40e0d9287dcf48fd0f267dbc50c/lean4/Reasoning/ReportClosure.lean), [SideRecordMinimum](https://github.com/dbccpage/omega_codex/blob/c2459e8700cea40e0d9287dcf48fd0f267dbc50c/lean4/SideRecordMinimum.lean)
3. Bell introduces a different kind of obstruction
G09’s two fixtures have the same full support and the same single-wing marginals. One has a common nonnegative local completion; the other does not.
Even delivering every probability cell correctly leaves that incompatibility intact. It is therefore different from a report that omitted information. This is an important conceptual gain: an information deficit and an incompatibility among fully specified local descriptions need different explanations. G09_bell_marginal_integration_output.md
It is also a warning about the larger unification ambition. Path dependence, failed decoding, and Bell incompatibility can share mathematical patterns. Establishing a common pattern does not yet establish that they are the same physical or experiential phenomenon.
4. The presence proposal now has a possible way to fail
The most valuable feature of G06 is the distinction between:
the centre looking lighter than its foil;
the centre’s paleness itself being conspicuous;
the centre’s outline being conspicuous while the surface still looks lighter.
If the proposed rule says that apparent lightness forces paleness to be what stands out, the outline-only case is a possible countercase. G06 correctly keeps it inside the entry conditions. That gives the proposal content beyond a definition.
The notes have not established that a person actually experienced that countercase. They have established what would need to be distinguished. G06_followup_output.md
Your broader target remains larger than this visual example: naming, remembering, reading, participating, and being Jeremy. The next work should return to those occurring activities.
5. We should preserve the conditional mathematics while investigating its interpretation
I would refine the team’s blanket downgrade of G02/G03.
Component
My assessment
Pointed-pair parity, reindexing, and composition
Valid conditional mathematics
Recovery from enriched reports under faithful source-link and articulation premises
Valid conditional mathematics
Whether a particular exercise satisfies the figure/foil starting meaning
A supplied or investigated experiential premise
Whether shade order determines what is conspicuous
Open bridge conjecture
Whether this constitutes a general calculus of presence
Unestablished
Our earlier “accepted” shorthand was too broad if understood as accepting the entire experiential interpretation. But Jeremy’s card test is not a prerequisite for the XOR theorem to be mathematically correct.
Likewise, adding a source-attestation field does not make the attestation true. Yet the failure of a fixed, sparse report does not prove that no two-party testimony could ever help without an outside observer. The source-level conclusion remains conditional on clearly stated fidelity premises. That is already the careful position in the full G03 addendum. G03_addendum_output.md
6. The audit improved our ability to trust results, within its scope
The team records successful isolated Lean checks for G09, arbitrary-denominator rational exclusion, the repaired phase adapter, and N4. It also identifies uncompleted N2/N3 builds and unexecuted Rust and mutation suites. Those distinctions are valuable.
Group 7 revealed a different problem: its two enriched report keys were distinct, so any supplied target values would admit a decoder. That is a true but uninformative fact. It does not test whether the predicted sign was computed correctly.
The rubric’s PASS certifies its stated review, preservation, traceability, and reporting requirements. It does not establish the physical or phenomenal interpretations. FINAL_TEAM_REPORT.md, 12_rubric_audit_report.md
One smaller correction: the earlier Python checker does exist in the review bundle here. Its absence from Gemini’s checkout is a handoff/path issue, rather than evidence that the analysis artifact was invented. I documented its location and rechecked hash in the new assessment.

## Execution & Return Protocol
How I would run the next round
I would begin with three bounded tasks:
First task
Why now
1 — Occurrence substitution
Establishes whether we have the beginnings of a calculus of occurring activities
3 — Duration calibration
Connects signed path mathematics to a physically interpreted quantity
6 — Quantum table and exact costs
Connects existing modules through an explicit result with short, checkable witnesses
Prepare target 10’s contrasts alongside them.
Then proceed to continuation preservation, quantum-clock readout, the scalar extension, and loss channels. Full Bell completeness and extreme curved scheduling can follow when there is a defined consumer for their results.
Before an implementation becomes a dependency, apply the verification gate: corrected functional tests, exact source and checker hashes, preserved proof text, actual build output, and the relevant branch tests. That work should support the derivations without consuming the entire research agenda.
Each Astra task should return:
The existing result it reused.
The precise missing connection.
The exact statement and inputs.
A proof or counterexample.
Actual verification evidence.
The remaining interpretive obligation.
The question I would now organize the project around is: what does an occurring distinction preserve, change, and permit next—and can any law of those operations constrain an independently identifiable way the occurrence is present?
That keeps your original concern at the centre. It also gives the mathematical work a concrete job: establish each connection, expose the assumptions it needs, and tell us exactly where the proposed explanation of presence begins to have independent content.

**Additional Strict Requirements for This Tools-Disabled Astra Call:**
1. Follow `AGENTS.md` Terms & Proof Policy strictly: use "terms" and "receipt"; never use forbidden Terms words (`presupposition`, `known condition`, `first principles`, `transcendental`) or inflated hype claims (`proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `true intelligence`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`).
2. Because tools and shell execution are disabled in this API call, report any Lean/Rust build or command execution status honestly as `NOT RUN`. Supply Lean 4.33 core-only code (no Mathlib, no `sorry`, no `admit`, no new axioms asserting results) and exact integer/rational arithmetic where applicable.
3. Structure your response clearly around the six required return items:
   - **1. Existing result reused**
   - **2. Precise missing connection**
   - **3. Exact statement and inputs (with explicit `Terms`)**
   - **4. Proof or counterexample (meeting the Completion criterion and respecting the Stop condition)**
   - **5. Actual verification evidence (what is checked on supplied sources / exact arithmetic on paper vs `NOT RUN` for kernel/Rust builds)**
   - **6. Remaining interpretive obligation**

---
# ASSIGNED TARGET (T03_duration_calibration)

3. A calibrated interface between positive duration and signed comparison
Central question: What licenses interpreting a tally as elapsed time?
A physical future-directed history accumulates nonnegative duration:
\[ \tau(p\cdot q)=\tau(p)+\tau(q), \qquad \tau(p)\ge0. \]A comparison between two histories can be signed:
\[ \Delta\tau(p,q)=\tau(p)-\tau(q). \]The formal inverse in a comparison loop has negative tally. A physical return journey contributes additional positive proper time. The existing graph mathematics needs an explicit mapping that respects this distinction.
A small exact control is sufficient to begin:
Set \(c=1\).
The reference clock remains stationary for ten coordinate units.
The traveller moves at \(3/5\) for five units, turns, and returns at the same speed for five.
Each idealized inertial leg contributes four proper units.
The traveller accumulates eight; the reference accumulates ten.
The return contributes \(+4\).
Completion criterion: A typed calibration, additive subdivision consistency, and a mapping from the two physical histories to their signed comparison.
Stop condition: Relabelling edge weights “seconds” is insufficient. Formalizing all of differential geometry is unnecessary for this bounded benchmark.
This is a useful step toward closing the physical-calibration obligation while keeping the metric and clock interpretation explicit.

---
# SUPPLIED SOURCES & PINNED REPOSITORY EXCERPTS

Pinned `origin/main` SHA: `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`
Pinned local N3 SHA (read-only local branch `w2/t1c-reasoning-refinement`): `c3704b8b25726fa76f0a38dc76125383991a94d9`

## Repository Governance (`AGENTS.md` at `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`)
```markdown
# Working on Omega Codex

This repository is the home for the user's Genesis-to-Cosmos reconstruction.

## Terms (read this first)

A result has force only **on terms**: what must hold between the parties for it to count, as in the terms of an agreement. Terms obtain only between the parties. There is no outside viewer, and the list of terms may stay open.

- **Example:** two observers judge two sandcastles. What each can tell apart, the record each keeps, and how they hand it over must match on both sheets; those shared rows are the terms. If their rules for "better" differ, they did not disagree, they were not on the same terms.
- **In code:** the type is `Terms`. The link that supplies terms to a result is `supplies_terms`, and `holds_on` is the list of terms on each node.
- **Receipt** keeps its meaning: the record of what was checked against the terms.
- **Wording:** "terms" replaces "admission". Do not use presupposition, known condition, or any word that claims certainty, knowledge, axiom, first principles or transcendental for this idea.
- Existing code and DAG names that still say "admission" stay as they are until their own rename PR.

Decided by Jeremy, 2026-11-17. This section is the same in all four repos (omega_codex, theory_of_finite_quantum_mechanics, proposal_fidelity_protocol_pfp, anomalon).

## Scope and review

- Work in small, reviewable slices. For each reconstruction slice, document the source, assumptions, intended result, checks, and unresolved questions.
- Continue autonomously across slices within the user's authorized objective. Routine in-scope implementation, verification, and repairs proceed without separate approval. Ask when the next step requires a material change of scope, an unresolved choice that changes the claim, or approval the user explicitly reserved.
- Complete each slice's implementation and checks, report the actual results, and follow the user's instructions for commits, PRs, and review.
- Do not contact the friend or delegate their review to an agent.
- Commit/push/PR work must remain within the user's authorized scope. Do not merge without an explicit instruction.

## Preservation and reconstruction

- Do not delete existing repository files or perform cleanup sweeps.
- Keep the historical evidence and manifests unchanged.
- Do not bulk-copy old Genesis repositories or create a large import that later needs to be dismantled.
- Treat legacy repositories as read-only references. Record the exact source revision and what is reconstructed, adapted, or left unresolved.
- Reconstruct the smallest useful piece within the authorized scope with explicit dependencies. Preserve differences between the legacy claim and the new claim.
- Keep formal distinction, structural obstruction, an operational specification, and performed witnessing separate.
- A lower bound or minimum must state its task, comparison class, and cost measure.

## Verification and communication

- The repository is Rust and Lean only; it holds no Python. Use the pinned Lean toolchain and the Rust workspace in `code/rust` (`cargo test --offline --workspace`, `lake build`); see CONTRIBUTING.md for the check commands.
- Build the current slice and run the relevant existing checks. Do not silently expand to legacy-project builds or download large dependencies.
- Report the actual theorem statements and axiom dependencies. Do not infer general mathematical, physical, or publication claims from passing checks.
- Give concise progress updates during sustained work. Surface substantive design choices before committing to them.
- Start from CONTRIBUTING.md for commands and the next proposed slice.
```

## Supplied Local Experiment Documents
### `experiments/gerunds_reunion_astra/G01_output.md`
````markdown
# G01 — Reunion, camera, and gerund contract

**Conclusion.** The man stays on Ship 1. In case V, light emitted during forty years of his life can reach the planet camera during two hours of her life. Which forty years depends on the light path; which distinctions survive depends on the recorder. Even a record that answers every question in a specified task does not, by that result, establish what it was like to be there, or what it is like to read the record now.

Jeremy’s starting proposal is **naming as the occurring act of distinguishing**, including its particular manner of being present. It is not “give me Jeremy, an object, and a world; now apply a label.” His concern with sitting and being Jeremy is a **FIRST-PERSON ANCHOR**, not evidence for a clock law. Presence, particular character, participating in an act, the unity of that act, and continuity with another act are distinct targets. At reunion the large-scale arrangement can return without the complete state returning. Matching DNA answers a comparison about DNA, not all five questions.

**Provenance.** The target, reunion, and grant that the instrument can image the man are Jeremy’s. The bound-handle syntax, quotation/reading distinction, and “two ledgers” are assistant proposals, not Jeremy’s axioms. The approximately 1.4 orbital comparison comes from commentary attributed in the notes to Claude Fable 5.2; its valid scope is given below. The historical Track P proposal is unattributed. The route choice below is a recommendation for this packet, not an attribution. The finite examples and GR calculations are models, not reports of experiments performed on the travellers.

## Terms and source audit

Repository pin for every path below: [`dbccpage/omega_codex` at `40baab7b09c37182eba90b447afddadae48c2daa`](https://github.com/dbccpage/omega_codex/tree/40baab7b09c37182eba90b447afddadae48c2daa). I inspected the **supplied pinned excerpts and ledger entries**. `CHECKED` in the source rows means checked against that text. The statements are given mathematically; where only a module header describes a theorem, this is not a transcription of an unseen Lean signature or a fresh verification of its proof. The full files, omitted dependencies, `AGENTS.md`, and contribution instructions were not accessible for independent inspection here: **NOT_INSPECTED**. No current-branch or fresh kernel-build claim is made.

In the table, **S** = STRUCTURAL RESULT, **B** = PHYSICAL BENCHMARK, **L** = BRIDGE CLAIM, **P₀** = PHENOMENAL STARTING TERM. The evidence column is separate from the role. Structural conclusions are `FORCED_FROM` the named inputs and hypotheses of their row, not from the word *occurring*.

| Pinned path and declaration, or proposed term | Terms and contribution | Statement and usable scope | Evidence; role |
|---|---|---|---|
| `lean4/Reasoning/WalkHolonomy.lean`: `tally_append`, `tally_reverse`, `exact_iff_closed_zero`, `reunion_scream` | CHOSEN: `S0_lean_core_host`, finite directed graph, integer edge weights in **one** unit, formally oriented walks; reaching root for the exactness equivalence. | \(W(pq)=W(p)+W(q)\), \(W(p^{-1})=-W(p)\). With the root hypothesis, \(w(e)=\phi(\mathrm{tgt}\,e)-\phi(\mathrm{src}\,e)\) for some \(\phi\) iff every closed walk has zero tally. The fixture compares a weight-40 passage with weights \(1+1\): difference **38 common units**. Neither backward aging nor mixed-unit subtraction. | CHECKED; S |
| `lean4/Reasoning/ReportClosure.lean`: `closure_iff`, `residue_iff`, `copy_protocol`, `faithful_report`, `relative_offset`, `fresh_predicate_free` | CHOSEN: reports \(F:\mathrm{Fin}\,f\to\mathrm{Fin}\,n\to\mathrm{Fin}\,r\), integer readout \(a\); for the offset, link differences and reachability. Imports `Reasoning.WalkHolonomy`. | A joint decoder exists iff \((\forall j,\ F_jx=F_jy)\Rightarrow a(x)=a(y)\) for all records; a residue is a violating pair. A faithful copy answers its own readout. Potentials with the same differences differ by one constant on the part reached from the root; adding a constant does **not** cure nonzero closed tally. Terms independent of a fresh predicate admit empty and full expansions. | CHECKED; S |
| `lean4/Reasoning/ReportDescent.lean`: `descends_iff_fibre_constant`, `answers_iff_joint_descent`, `fibre_memory_bound` | CHOSEN: `Fin n`, \(q:\mathrm{Fin}\,n\to K\) with decidable equality on \(K\), \(a:\mathrm{Fin}\,n\to\mathbb Z\), and for joint recovery \(m:\mathrm{Fin}\,n\to\mathrm{Fin}\,k\). | \(a=d\circ q\) for some decoder iff equal reports imply equal readouts. Answering with memory is descent through \((q,m)\); \(j\) distinct readout values in one attained fibre require \(j\le k\). Failure is relative to **this** report and target. | CHECKED; S |
| `lean4/SideRecordMinimum.lean`: `side_record_iff`, `side_record_min`, `side_bits_iff`, `sideIndex`, `tableDecoder` | CHOSEN: finite **list** `X`, summary `C`, profile `s`, equality tests, unrestricted deterministic side encoder, shared lookup table. Cost: fixed side width only. The documented `Computation.BinaryCoding` dependency translates bounded integers to exact-width bits. | Exact decoding of `s x` from `C x` and the side record on all listed inputs is possible at width \(b\) iff `maxMult X C s` \(\le 2^b\); minimum `clog2 (maxMult X C s)`. Counts are of distinct profiles within a summary fibre. The source allows an empty list and duplicates. Encoder, codebook, summary, and verification costs are excluded. | CHECKED; S |
| `lean4/WitnessedDifference/SequentialRetention.lean`: `adequate_iff_proper`, `lookup_decodes`, `adequate_of_decoder`; `adequate_iff_decoder` named in R5 | CHOSEN: list `X`, present record `O₁`, later report `O₂`, query `q`, summary `τ` of `O₁` alone. | Adequacy means equal \((\tau O_1,O_2)\) implies equal query on `X`. Equivalently, `τ` separates every pair of record values in conflict (equal later report, different query); equivalently there is a decoder on the joint input correct on `X`. The later input need not have been available when summarising. The general chromatic-number minimum is an interpretation in the header, not claimed there as a Lean theorem. | CHECKED; S; full decoder signature NOT_INSPECTED |
| `lean4/OccurrenceLadder.lean`: `irrefl_iff_witnessed_by_id`, `EvModel`, `ObservableNow`, `WitnessedAt`, `reread_makes_observable_retroactively` | CHOSEN: relation and readout; in the event schema, `Event`, `src`, `dst`, `Occurred`, `Q`, record steps and receipts. | Irreflexivity is equivalent to separation by the identity readout. Readout-only runs need not record anything. Event-time witnessing reads the stored receipt; later separation can change present decodability without changing that receipt. Retaining only *that there was an event* does not retain which event or how many. These are distinctions in a supplied schema, not a requirement that all actual occurrences have one Lean representation. | CHECKED; S |
| `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`: `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty` | CHOSEN: local and global section types, restriction, sound obstruction, **and** completeness for gluing. | With completeness, absence of an obstruction witness yields global existence; soundness gives the converse. Existence is not unique reconstruction, connectedness, indecomposability, or felt unity. | CHECKED; S |
| `dag/next_owed.md`: `OWE-11003`; `OWE-11004` | OWED: respectively tally-to-time calibration, sign and rate law; and what would make a tally or predicate count phenomenally between the parties. | The first is supplied **for this physical benchmark** by metric and worldlines, not discharged in general. The second is an open interpretation, neither a theorem of presence nor a prohibition on proposing one. | CHECKED entries; B / L respectively |
| `dag/terms_ledger.md`: `S4_retention_state_bit` | CHOSEN host term; ledger records `OWE-03`, `SUPPLIED_HOST_TERMS`, `18`, `R1, R2, R3, R4, R5, R6`, `B-AUDIT`, `OPEN`. | A retention term is supplied. The final `OPEN` retirement-fate field is not its derivation status. No unit of experience follows. | CHECKED; S |
| Dwell and acquisition model | CHOSEN: metric, stationary endpoints, optical path, clock origins, units, exposure, sample schedule, encoding, timestamps and playback clock. Travel times are separate inputs. | Rate and retarded interval are FORCED_FROM(lapses, path, origins, receiving window); nominal sample count is FORCED_FROM(schedule, window). Storage fidelity and throughput are not fixed by \(R\). | ASSUMED inputs; B |
| Locally demonstrated distinguishing-*thus* | CHOSEN on route P: an exercise of distinguishing with its manner given in the exercise; a handle only for local reference. OWED: a rule for comparing particular manners across exercises. | Licenses a first-person use, not an inventory of experiencers or an algorithm that extracts the manner from a report. | ASSUMED; P₀. Proposed transfer: NOT_PROVED; L |

## Five material corrections to carry forward

### 1. Compare dwell with dwell, not dwell with round trip

**Authoritative case table.** Inputs are ASSUMED; numerical substitutions are CHECKED, role PHYSICAL BENCHMARK. A Julian year is \(365.25\) days. The last column is a *separate* ideal static example with **10 m proper radial separation**, not an extra fact about the story.

| Case | Planet dwell; corresponding stationary ship elapsed time | Dwell speedup \(R\); dwell difference in one unit | At 30 camera-fps: ship-time spacing; camera rate for 30 samples/ship-s | 10 m example: lower proper horizon height; lower hover acceleration |
|---|---|---|---|---|
| **V — video/reunion** | \(2\) h; \(40\) Julian yr \(=350{,}640\) h | \(175{,}320\); \(350{,}638\) h | \(5{,}844\) s \(=97.4\) min; \(5{,}259{,}600\) fps | \(\simeq57.0\,\mu\mathrm m;\ 1.58\times10^{21}\,\mathrm{m/s^2}\) |
| **H — distance** | \(2\) h; \(40\) h | \(20\); \(38\) h | \(2/3\) s; \(600\) fps | \(\simeq0.526\) m; \(1.71\times10^{17}\,\mathrm{m/s^2}\) |

For either row the reunion readings are \(2\,\mathrm h+T_P\) and \(R(2\,\mathrm h)+T_M\), where \(T_P,T_M\) are the respective proper-time contributions over the travel legs. Stipulating \(T_P=T_M=T'>0\) cancels travel in the **difference**, not in the **ratio**. Moreover, for a direct moving trip below the fixed upper ship in the static model,
\[
d\tau_{\rm traveller}=N(r)\sqrt{1-v_{\rm static}^2/c^2}\,dt,\qquad
d\tau_{\rm ship}=N_M\,dt .
\]
The former is strictly smaller over a nontrivial leg below the ship. Thus exact equal nonzero travel contributions for that itinerary are **REFUTED** within the benchmark. Nothing in the camera calculation requires them.

### 2. Specify the four camera events

**PROVED from the static benchmark; PHYSICAL BENCHMARK.** Write the stationary clocks as \(\tau_i(t)=N_i t+\beta_i\), \(i=M,P\). Choose planet reception edges \(A_1=P(t_1), A_2=P(t_2)\) with \(N_P(t_2-t_1)=7200\) s. Time translation of one fixed light path gives the same coordinate propagation time \(\mathcal T\) for both rays. Their ship emission events are **\(E_i=M(t_i-\mathcal T)\)**. The ship must be emitting and stationary over the *retarded* interval. Eliminating \(t\) gives
\[
\tau_M^{\rm emit}=R\,\tau_P^{\rm receive}
       +\underbrace{\beta_M-R\beta_P-N_M\mathcal T}_{\text{offset}},\qquad
R=N_M/N_P.
\]
In particular the represented source window in V is
\[
[\,\tau_M(t_1)-N_M\mathcal T,\ \tau_M(t_2)-N_M\mathcal T\,],
\]
of length forty Julian years. It is **not** necessarily the forty years starting at departure, nor can the last planet-side frame already show the later reunion. The offset selects the interval; the scale gives its length.

Successive wave crests obey the same map, so \(\nu_P/\nu_M=R\). A resolved live stream shows accelerated activity, not two hours of ordinary-rate life followed by a jump in age. Imaging is granted; watching attentively is not. Several fixed paths can yield differently delayed images with the same rate. With motion or changing paths one must solve the null correspondence along the actual worldlines: two final proper-time totals do not specify the function from reception time to emission time. The coordinate \(t\) is part of this GR calculation only.

### 3. Price the distinctions in the file, not the age of its subject

At 30 samples per planet-clock second over a half-open two-hour window there are **216,000 frames** in either case. Frame *spacing* on the ship is \(R/30\) seconds; an exposure of \(\epsilon\) camera-seconds integrates light from \(R\epsilon\) source-seconds. Short exposures can miss activity between samples; longer exposures can blend it. Spectral detection and conversion deal with the shifted light, not temporal aliasing. A design rate of \(30R\) camera-fps supplies 30 sample times per ship-second, **not** a guarantee of resolving every action. Encoding, losses, metadata and storage still matter.

If the stored timestamps schedule two hours, playback at that schedule takes two hours on the playback clock, even aboard Ship 1. A dense forty-year record sampled at 30 per ship-second and shown at 30 per playback-second would take forty years. Stretching the sparse file to that duration creates no missing observations. These are **FORCED_FROM** the respective acquisition and playback schedules, not two predictions for the same schedule.

**Worked recovery example — PROVED; STRUCTURAL RESULT.** Suppose the target is an ordered light/dark readout from three sampled frames, the finite test list is the eight bit triples, and only the count of light frames survives as summary. Count one could mean `001`, `010`, or `100`; count two also has three possibilities. For full ordered recovery the worst fibre therefore needs three side codes. One bit fails; two bits suffice: send the index in the shared lexicographic list for that count, and let the decoder look up `(count, index)`. For the count itself, zero side bits suffice. This is `side_bits_iff`, not a new gerund theorem. It is exact on the eight triples, not on everything the man did. Neither a copied count nor annual rings constitute a complete life record; rings need an annual calibration, while forty copied plants alone need not be forty sequential generations.

For an actual time bound, **choose** the recovery target, side information, encoder, shared codebook and decoder, and a channel with maximum usable throughput \(\mathcal B\) bits per **receiver-clock second**. If \(L\) bits must cross that channel for the task, \(T_{\rm receive}\ge L/\mathcal B\); for variable throughput require \(\int\mathcal B\,d\tau_P\ge L\). Include information-bearing arrival times, end signals, and other side channels in this accounting or explicitly disable them. A source stream of \(b\) bits per ship-second demands \(Rb\) bits per planet-second if received losslessly at the mapped rate. Source age alone sets neither \(L\) nor \(\mathcal B\). A universal forty-year receiving-time floor is **REFUTED** under the stated comparison class.

### 4. A small stationary gap has a support cost

**PROVED conditionally; PHYSICAL BENCHMARK.** Choose the Schwarzschild exterior, \(r_s=2GM/c^2\), static clocks on the same radial line at \(r_M>r_P>r_s\), and
\[
ds^2=-N^2c^2dt^2+N^{-2}dr^2+r^2d\Omega^2,\qquad N=\sqrt{1-r_s/r}.
\]
Here \(r\) is **areal radius**, defined by sphere area \(4\pi r^2\), not proper distance from a centre. \(r_M-r_P\) is a coordinate gap. Choose
\[
\ell(r)=\int_{r_s}^{r}\frac{dr'}{N(r')},\qquad
D_1=\ell_M-\ell_P .
\]
These are proper radial distances on the static slice. For \(D_2\), \(r_P\), \(r_P-r_s\), and \(\ell_P\) respectively mean areal radius, coordinate horizon excess, and proper horizon height. Distance to a *material surface* needs a surface and its geometry. A hovering point clock is not an ordinary orbiting planet.

The static observer’s proper acceleration is
\[
a=c^2\frac{d\ln N}{d\ell}=\frac{c^2r_s}{2r^2N}.
\]
Near the horizon, \(\ell\simeq2\sqrt{r_s(r-r_s)}\), so \(N\simeq\ell/(2r_s)\) and \(a\simeq c^2/\ell\). With **both** endpoints in that regime,
\[
\ell_P\simeq \frac{D_1}{R-1},\qquad a_P D_1\simeq (R-1)c^2 .
\]
These give the table’s 10 m values (about \(1.61\times10^{20}g\) in V and \(1.74\times10^{16}g\) in H). The upper clock here is **not** at infinity. A huge hole reduces tidal curvature near its horizon; it does not reduce \(c^2/\ell_P\) at fixed small proper height. Free fall removes the hover requirement by changing the experiment.

For the task “realise fixed \(R>1\),” among ideal static point-clock pairs with cost \(D_1\) and no support cap, the infimum is zero, not an attained positive minimum. If the stationary acceleration **throughout the comparison interval in space** is bounded by \(a_{\max}\), then exactly
\[
\ln R=\int_{\ell_P}^{\ell_M}a\,d\ell/c^2
\quad\Rightarrow\quad
D_1\ge c^2\ln R/a_{\max}.
\]
At \(1g\) these necessary bounds are about 11.70 light-years (V) and 2.90 light-years (H), not feasibility or optimality claims. Finite bodies, support and survival would change the comparison class.

For a **circular timelike geodesic** in this exterior, \(\Omega^2=GM/r^3\) and \(d\tau/dt=\sqrt{N^2-r^2\Omega^2/c^2}=\sqrt{1-3GM/(rc^2)}\). The stable branch ends at the marginal orbit \(r=6GM/c^2\). Thus the limiting **distant static clock / orbit clock** factor on that branch is \(\sqrt2\). It is not a limit on hovering pairs, arbitrary motion, or Kerr orbits.

### 5. Keep both terms in the everyday control

**PROVED to leading weak-field order; PHYSICAL BENCHMARK.** Relative to a seated, stationary reference in the nonrotating near-Earth approximation,
\[
\Delta\tau_J-\Delta\tau_W\simeq \frac1{c^2}\int
      [g\,\Delta h(t)-v(t)^2/2]\,dt .
\]
For a ballistic rise \(H=10\,\mathrm{ft}=3.048\,\mathrm m\) from and back to reference height, \(T=2\sqrt{2H/g}\). The trajectory has mean height \(2H/3\) and \(v^2/2=g(H-h)\). Hence the jump clock ends **ahead** by \(gHT/(3c^2)\simeq1.75\times10^{-16}\) s over \(T\simeq1.577\) s. The whole front-door story also needs the walking speeds, heights of the actual clocks, takeoff and landing profiles, reference motion and, for a more accurate calculation, Earth rotation and potential. The jump number is calculated, not measured. Primary experimental context for the two clock effects is [Chou et al., *Science* (2010)](https://doi.org/10.1126/science.1192720); for millimetre-scale redshift, [Bothwell et al., *Nature* (2022)](https://doi.org/10.1038/s41586-021-04349-7).

## What remains for a calculus

**Main route P — ASSUMED, PHENOMENAL STARTING TERM.** Start with *this distinguishing, thus*: the manner is given demonstratively **in exercising** the distinction, not selected from a previously supplied catalogue. Introduce a local handle with that exercise. A unit means one undecomposed instance for this model, not a quantity of experience. Use the following restriction: renaming the handle preserves the very same use; quotation can preserve its content but does not pass its first-person warrant to a reader. Reading, **if exercised**, can introduce a locally demonstrated distinguishing of its own. A new spelling cannot do that work. A literal report such as “he was in despair” can be read even if its claim is false.

This is a rule about what licenses a judgement, not a claim that unreported acts lack presence. It distinguishes four things even in a silent recording: a presentation of absence, absence of a specified event under a protocol, missing evidence, and the proposed absence of experience. None can stand for all the others. Local order of introduction is not physical time. No permanent subject, global history, probability law, or complete possibility inventory is needed. Clock offsets, rate scales and physical calibration above have distinct jobs; no common phase, weighting law, action boundary term or phenomenal identification was derived along with them.

**Serious alternative U — CONJECTURE, BRIDGE CLAIM.** Give occurring distinction **priority in the order of specification**, not temporal priority or established metaphysical precedence. Introduce the local exercise once; ask for two partial interpretations of that same exercise, one into retained distinctions and one into first-person articulations. Both must respect renaming; neither may identify exercises merely because their quotations coincide. U would improve on P if a rule of the undivided exercise constrained a *particular manner comparison* without simply importing the P starting meaning into the second interpretation. With only the first interpretation it is a record calculus.

**Route D** would instead define a candidate from non-experiential terms and justify precisely why its invariant identifies a phenomenal manner. It is not refuted in general. What is **NOT_DERIVABLE_UNDER_STATED_TERMS** is a determination of a wholly unconstrained fresh predicate from the old terms alone: on a nonempty test carrier its empty and full expansions agree on the old data. That formal pair is not evidence of actual philosophical zombies. Likewise, Jeremy’s objection to AGI and ASI as undefined absolutes is his stated position about the notions themselves, not merely a certification objection and not a proved universal theorem.

**Exact remaining question — CONJECTURE, BRIDGE CLAIM.** For a directly exercised reunion distinction \(u\) and a separately exercised replay-reading \(v\), what licenses the judgement *\(v\) matches \(u\) in this demonstrated respect of how it was present*? A candidate rule must be invariant under renaming either handle, must not fire from equality of decoded content alone, and must distinguish a present act of judging a match from participation in the earlier act. It need not declare all such matches false.

**Strongest objection.** The P restriction stops an invalid inference, but two readers can obey it identically while “thus” specifies nothing comparable between them. Even an honest later judgement of likeness demonstrates how the comparison seems *now*; it need not establish the earlier manner. That is the missing positive rule. Defining the target instead as “can the reader output the correct description?” silently replaces it with `descends_iff_fibre_constant`.

## Stopping verdict and executive handoff to G02

**Freeze the physical and report contract; do not implement a new module.** Source duration, acquired samples, recoverable distinctions, the act of reading, and the particular manner of being present are five different inputs or conclusions. Use V for forty years and H for forty hours, each against two planet-hours; carry travel terms and the retarded source interval explicitly. Reuse the pinned report theorems for every decoder claim.

**One bounded next action:** on paper, apply one proposed manner-match rule to a directly exercised distinction and its faithfully quoted replay, with the same quotation also available as a literal lacking an originating exercise. Name the premise that licenses a match in the exercised case but not from the literal alone. If that premise merely stipulates the answer, return **OWED**. No inference of absent experience is required. The bridge is **NOT_PROVED**; the suggested gerund rule is **NOT_IMPLEMENTED** here.

No repository changes, build, delegated model calls, or external tool runs. Spend, elapsed time, and runtime configuration: unavailable.
````

### `experiments/gerunds_reunion_astra/G07_pinned_neon_output.md`
````markdown
# G07 — What the pinned Neon artifacts retain

**Conclusion for Jeremy.** The previously open reunion comparison now has an answer. Neon’s `walkPhase` reports a phase computed from a walk’s tally. On the two specified reunion routes, that phase determines whether the tally was 40 or 2 **exactly when the phase of their difference, 38, is not the carrier’s unit**. This is a statement about a particular report and a two-route codebook. It is neither a flaw in a phase prediction when the routes coincide in phase, nor a clock calibration when they differ.

There is a second definite comparison: Neon already has the finite mathematics for deciding whether reports determine answers, including answers that are whole profiles of allowed continuations. The gerund proposal should reuse it. Its remaining question is different: **what warrants taking a reported distinction to articulate how something stood out in an actual exercise of distinguishing?**

**Evidence convention.** This is a **SUPPLIED-EXCERPT AUDIT**, not a fresh Lean kernel build. **CHECKED** below means checked against the supplied text or supplied finite receipt, identified separately. **PROVED** denotes a paper deduction under stated terms; it does not certify execution. Role abbreviations are **S** = STRUCTURAL RESULT, **B** = PHYSICAL BENCHMARK, **P** = PHENOMENAL STARTING TERM, **L** = BRIDGE CLAIM, **F** = FIRST-PERSON ANCHOR.

## 1. Pin the artifacts and their promised claims

The reviewed prose baseline is `G07_output.md`, amended by `G03_addendum_output.md` and `REVIEW_G04_G07.md`, with the specified amendments from `REVIEW_G01_G03.md`. There is **no supplied repository SHA for those review texts**. Where a G01–G06 result is available through the review rather than its original packet, that is the evidence used. The separate finite evidence is `g04_g07_and_neon_receipt.json`; its checks were not rerun here.

The reviewed Omega mathematical baseline is `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`. In particular, the prior audit cites `lean4/Reasoning/ReportDescent.lean` (`descends_iff_fibre_constant`), `lean4/Reasoning/ReportClosure.lean` (`closure_iff`, `faithful_report`, `copy_protocol`), `lean4/SideRecordMinimum.lean` (`side_bits_iff`), and `lean4/WitnessedDifference/SequentialRetention.lean` (`adequate_iff_proper`, `lookup_decodes`). These are the sources for decoder, side-width and earlier-record/later-input claims, not new gerund mathematics.

| Designated Neon/Codex artifact | Immutable source, declarations and promised claim |
|---|---|
| **N1 · `DER-14602`** | `omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`, the **same** revision as the reviewed Omega baseline. `lean4/Reasoning/WalkHolonomy.lean`: `reunion`, `direct`, `twoStep`, `reunion_tallies`, `reunion_scream`, `reunion_not_exact`. `lean4/WitnessedDifference/QuadraticPathSum.lean`: `iph`, `iph_add_turns`, `iph_add`. `lean4/WitnessedDifference/QuadraticPathHolonomy.lean`: `walkPhase`, `walkPhase_append`, `walkPhase_exact_indep`, `relative_phase_eq_loop_tally`. Displayed definitions and proof texts support a comparison of integer walks and multiplicative phase transport. The module also describes a quadratic middle-sum application; it does not promise a continuum limit, a physical turn unit or recovery of winding. Terms: `S0_lean_core_host`, `path_amplitude_carrier`, specified weights, carrier, generator and turn; the quadratic cost is supplied where used. |
| **N2 · `DER-15009`** | `omega_codex@57939fb502e184eef8c064774130b3e9aa3b4ac9`, `dag/derivations/08_spine/der_15009_finite_correspondence_gate.md` and `lean4/WitnessedDifference/FiniteCorrespondenceGate.lean`. `TranslationMap`, `PreservesDistinction`, `finite_translation_factors_iff_no_collision`, `shared_schema_positive_and_boundary`, `jointAbelianShadowMap_on_commutator`, `regge_to_cut_hex_star_collision_refutes_descent`, `no_fixed_background_regge_function_matches_all_subregion_cuts`. Promise: transport on a coarse obstruction question and explicit limits on particular finer translations. Catalogued term: `S0_lean_core_host`; each translation still has specified carriers, maps and readouts. The record identifies the Regge port source as `theory_of_finite_quantum_mechanics@89389282188f427b2e5fb7ffa49d867f7972074e:lean4/AdsReggeAreaRtGap.lean`; that source was not independently inspected. |
| **N3 · `DER-15020`, `DER-15022`** | `omega_codex@c3704b8b25726fa76f0a38dc76125383991a94d9`, `dag/derivations/08_spine/der_15020_residue_refinement.md`, `dag/derivations/08_spine/der_15022_continuation_recovery.md`, `lean4/WitnessedDifference/ResidueRefinement.lean`. `residueCount_eq_zero_iff_recoverable`, `separatingStep_progress`, `iterAlternating_exact_optimal_termination` concern **fixed records, appended channels**. `ContinuationDescends`, `continuation_descends_iff_fibre_constant`, `recoversContinuation_iff_joint_fibre_constant`, `continuation_channel_lower_bound`, `twoState_continuation_recovery_exact_min`, `threeState_continuation_recovery_exact_min` concern recovery of finite permission profiles. The latter group has displayed Lean excerpts. Term: `S0_lean_core_host`; reports, records, targets and allowed moves are supplied. `OWE-11004` stays open. |
| **N4 · `DER-15050`** | `omega_codex@41ef3500ac107382b4c7d69f6a09a178f726033d`, `dag/derivations/08_spine/der_15050_engine_obstruction_gate.md` and `lean4/WitnessedDifference/EngineObstructionGate.lean`. `lookupRow`, `Factor`, `MinResidue`, `decideTable`, `factor_iff_recoverable_and_descends`, `stageA_refusal_never_emits_stageB`, `parity_dual_mask_sound`. Promise: constructive decision on a validated finite table, adapters to the obstruction schema, and separate parity-certificate soundness. Term: `S0_lean_core_host`; decidable key and answer equality, row order, and gate inputs are supplied. The external link is to `anomalon@da87c7b3dea26314e23dbe8197d649cc98a6c6fa`, PR `#1715`, **draft and not merged in the supplied record**. The compared delivery is the Codex adapter, not a newly inspected deployment. |

**Inspection limits.** The derivation records report kernel, axiom, Rust and mutation results; for example, N2 reports `4/4` Rust tests and `6/6` killed mutations. Those are **reported checks at the indicated pin**, not tests performed in this review. Branch labels identify the supplied revisions; they are not evidence that other work on those branches was completed. The checkout, applicable `AGENTS.md`, contribution instructions, and unexcerpted proof bodies are **NOT_INSPECTED** here. `DER-15021` is referenced but lacks its own statement and sufficient declaration excerpts for a result comparison.

## 2. Identify what is actually available to a reader or decoder

| Artifact | Actual observation or output | What is *not* in that observation |
|---|---|---|
| **N1** | For the specified interface, \(r_{N,m}(\gamma)=\texttt{walkPhase C z m reunion}\ \gamma=\texttt{iph C z m}\,(\texttt{Walk.tally}\ \gamma)\), an element of the carrier \(A\). `Walk.tally` is also a separately accessible integer-valued function in the source. | A receiver given **only the phase** is not thereby given the walk, integer exponent, route ID, or clock reading. Conversely, the source module has not erased the tally from every possible interface. |
| **N2** | The observation depends on the translation: binary obstruction status; the joint abelian loop shadow; `GraphCutPresentation` including the cut profile; or a single fixed background curvature in the reverse-direction test. | Binary status is not domain identity; the abelian shadow is not the frame operation; a combinatorial cut skeleton is not the supplied squared-link metric. |
| **N3** | In `DER-15020`, the reader has the joint signature of a report family, possibly with an appended channel. In `DER-15022`, the reader has `transmitted x`, or the pair `transmitted x`, `supp x`. The **target** `allowed x` is a Boolean vector indexed by `Fin k`. | `allowed x` is not secretly another transmitted field. Nor does a list of permitted moves say which move occurred, who participated, or what it felt like. |
| **N4** | Stage A can refuse. After validation, `decideTable` returns either image-scoped `Factor` rows with exact lookup, or a `MinResidue` carrying the lexicographically first conflicting pair. An unseen key has lookup `none`. | A refusal is not a conflicting pair. Off-image `none` is not a report of an absent event. A factor certificate does not authenticate the source of the rows. |

These are mathematical outputs. No physical instrument, recording precision or extra timing channel is imputed to them.

## 3. Justify the maps and ask whose question is being tested

- **N1 → reunion.** The supplied realization is \(i(d)=\texttt{WalkHolonomy.direct}\), \(i(c)=\texttt{WalkHolonomy.twoStep}\). Both are walks from 0 to 2 in `reunion`. Set \(a=\texttt{Walk.tally}\circ i\), \(Q_m=r_{N,m}\circ i\); compare by equality in \(A\). The old modulo-19 illustration maps to the actual interface by \([j]_m\mapsto C.\mathrm{pow}\ z\,(j\bmod m)\), using the nonnegative representative. This map need not be injective. **Phase transport is N1’s question; two-route integer recovery is our additional, well-typed question.** Neither elapsed time nor manner recovery has a supplied realization here.
- **N2 → report comparison.** Take \(q=T.\mathrm{map}\) and \(a\) the *declared source readout* for that translation. Preservation of that distinction is the appropriate question, and is intended by N2. For G05 the proposed global object is instead a normalized nonnegative weight on local response tables, and restriction is marginalization. This maps the **obstruction question**, not the frame, cut, or parity operations, to the Bell task. There is no justified map from a reunion passage to a Regge collision, or from binary obstruction status to an experienced manner.
- **N3 → retention and continuation.** On fixed G04 rows, let the report family encode the delivered data and let the integer target encode the required verdict. That is a `DER-15020` recovery task. For `DER-15022` one must instead name the possible next moves. For example, if they are **next report symbols** and exactly the correct verdict is permitted, the characteristic vector of the permitted symbol encodes the verdict without loss. This is a specialization to reporting, not evidence about everything the person could do next. For the two-look card one could specify a first-look profile \(P_x(y,v)=[J(x,y)=v]\) for later look \(y\) and optional verdict \(v\). That asks for the whole response table at \(x\); a collision on a *pair of reported words* does not alone prove that this first-look profile fails to descend. An earlier encoder must not be given the later look.
- **N4 → G04.** Use the three stipulated rows in order: left figure, right figure, no originating reading. Let \(q=(r_0,w)\) be the constant file and replay-reading, and \(a=(\mathrm{crossed},\mathrm{concordant},\mathrm{no\ source\ comparison})\) in that order. Equality is equality of those specified keys and verdicts. This is precisely the kind of table Stage B decides, **conditional on admitting the table**. To invoke the report-family adapter one additionally needs `Same F i j ↔ q i = q j`; the constant family has that property here. The engine does not promise to decide whether a real source look occurred.

## 4. Apply the appropriate criteria: completed comparison

| Reviewed claim ↔ pinned artifact | Result on the justified map | Relation and evidence |
|---|---|---|
| Formal reunion tallies ↔ N1 | `reunion_tallies` gives 40 and 2; `reunion_scream` gives 38. It is the same fixture at the same SHA. | **Identical result** for the tally; **CHECKED · S**. Reading it in common physical hours would be an **application** requiring calibration. |
| Two-route integer decoder ↔ N1 phase | With decidable report equality, positive turn length and the turn law, integer descent on these two rows holds iff `iph C z m 38 ≠ C.one`. Derivation below. | **Application** of report descent to the actual phase; **PROVED · S**. Requiring a phase to retain the integer is a **new constraint**, not N1’s success criterion. |
| Report-fibre obstruction ↔ N2 | In the stated finite decoder setting, \(T(x)=T(y)\) with \(a(x)\ne a(y)\) is exactly a collision obstructing factorization. The coarse binary transport works between the stated obstructed systems and between gluing controls; it forgets the domain tag. | **Identical result** at the fibre criterion; **application** to the translations; **CHECKED · S**. Not an isomorphism of physical, quantum and reasoning operations. |
| Recovery of finer physics from N2’s particular shadows | The flat and specified nonflat commutator frames have the same joint shadow for every stated shadow pair. The two \(W_6\) presentations have the same cut skeleton but squared-area totals \(9/8\) and \(3/2\); the \(K_5\) examples also lose metric or action information. In the reverse test one fixed curvature cannot give both interval cuts 1 and 2. | Proposed finer recovery **REFUTED · S** for those maps, by the collision witnesses in N2’s record. A **contradiction** to those factorization claims, not to the underlying geometry or to a richer translation. |
| Side records ↔ N3 `DER-15020` | For a fixed record set, zero conflicting pairs is recovery. An appended separating channel makes strict progress. The sharp \(n-1\) example is a worst case for separating steps, **not** the optimal bit cost: unrestricted target-aware binary channels attain the least \(b\) with \(D\le 2^b\), \(D\) the largest fibre value count. | **Specialization** of side-width recovery to this task; the progress and constructive coding bounds are independent achievements. **CHECKED · S**, derivation record. No claim about growth or drift follows from the fixed-record hypothesis. |
| Participation comparison ↔ N3 `DER-15022` | `ContinuationDescends` iff equal transmitted keys have pointwise equal permission profiles. A fibre with \(j\) distinct profiles requires at least \(j\) supplementary symbols. The displayed two- and three-state fixtures attain 2 and 3. The general matching upper bound in the unrestricted finite-table model has a paper construction: number the distinct profiles within each fibre and share the inverse table. The displayed general Lean theorem is the **lower** bound, not a displayed general optimality theorem. | **Identical result** for operational profile descent; **specialization** for permitted next reports. **CHECKED · S** for the cited exports; **PROVED · S** for the finite indexing argument. Identification with lived participation is **unresolved · L**. |
| G04 ↔ N4 | On the admitted table, `decideTable` must return `MinResidue` with pair \((0,1)\): those are equal keys with unequal verdicts, and no earlier pair exists. A truthful source-accent bit repairs the two source-present rows; a truthful three-valued tag repairs all three. On enriched keys the verdicts factor. | **Application**, **PROVED · S**; pair and tag controls also **CHECKED** in the supplied receipt. Cost is alphabet size, or 1 and 2 fixed binary bits respectively, among deterministic side encoders with a free shared decoder. Truthful acquisition is not priced. |
| G05 ↔ N2/N4 obstruction and parity certificates | A parity dual mask refutes a particular Boolean linear system. The Bell certificate below refutes a **nonnegative weighted marginal completion**, even when all outcome pairs are possible. | Shared obstruction pattern is an **application**; nonnegative normalized weights are a **new constraint**. Not the identical theorem and not an empirical Bell result. |
| `DER-15021` comparison template | Pin: N3 SHA. **Missing:** its own path/statement and sufficient declaration text, growth or sampling assumptions, retained observation, and intended readout. Map: —. Witness: —. | **Unresolved; NOT_INSPECTED** beyond references. No inference of nonimplementation. |

The separate two-look receipt is useful at exactly its declared scope: 25 stipulated pairs, 4 licensed and 21 unlicensed. The `LR` word fibre has four pairs and contains both `Some(1)` and `None`; exact word-pair recovery fails. The enriched word-and-foil-bit input decodes the specified target. **CHECKED · S**, supplied receipt, not a new run. That `None` means no licensed judgement in the table; it need not mean no look occurred. G04’s original counterexample was a hand table, not a kernel pilot.

### Worked example: a phase report that succeeds at its own task

Write \(p(k)=\texttt{iph C z m}\ k\). For \(m>0\) and \(C.\mathrm{pow}\ z\ m=C.\mathrm{one}\), `iph_add` gives \(p(j+k)=p(j)p(k)\), and \(p(0)=1\). Thus
\[
p(40)=p(2)\quad\Longleftrightarrow\quad p(38)=1 .
\]
For the forward direction multiply the equality on the right by \(p(-2)\); for the reverse use \(40=38+2\). No cancellation assumption on arbitrary carrier elements is needed. Since the integer answers differ, equal phases defeat a decoder. Distinct phases permit the decoder “40 on the direct code, 2 otherwise.” **PROVED · S**, on the two routes.

- At \(m=19\) both exponents reduce to 2. The phase report is exact and **cannot** recover the integer on the pair.
- At \(m=4\) the representatives are 0 and 2. Recovery succeeds **iff** \(C.\mathrm{pow}\ z\ 2\ne C.\mathrm{one}\). A nonfaithful carrier can still collapse them. For faithful residue codes the colliding positive moduli are precisely the divisors of 38: \(1,2,19,38\). That last characterization follows by divisibility; the supplied receipt separately checks \(1\) through \(80\).
- Pair recovery is not general winding recovery. The receipt’s 44 collides with 40 modulo 4 **as an integer input**. It is not another `reunion` walk tally from 0 to 2: subtract the vertex-potential differences for potentials \(0,1,2\) and the only residual edge weight is 38, so every such tally is \(2+38k\). An actual in-domain control is to traverse the formal loop `direct` followed by reversed `twoStep` twice, then `direct`. Its tally is \(38+38+40=116\), the same residue as 40 modulo 4.

**Strongest objection to treating this as a physical failure:** N1 promises phase transport, not integer reconstruction. A correct phase prediction can and sometimes should identify distinct walks. The extra recovery question is useful precisely because its input, target and scope are explicit. A formal reversed walk is not backward aging.

## What remains of the gerund proposal

**Main route P — ASSUMED · P.** In route P, **naming is admitted as an occurring act of distinguishing**. Introducing a formal handle does not by itself establish that an alleged occurrence happened or explain its felt character. G02’s restricted starting meaning is that in this exercise \(u\), \(s_u\) stands out while the other aspect of the pair \(A_u\) is still given **as its foil**. Two selections in succession do not supply that co-givenness.

G03’s comparison uses a bijection \(f:A_u\simeq A_v\) fixed independently of which aspect stands out. It need not preserve the mark. Put \(\chi(f;u,v)=[f(s_u)\ne s_v]\). Reindexing both pairs and transporting \(f\) leaves \(\chi\) unchanged. Two such bits compose by XOR because a bijection of two-element sets takes the other element to the other element. This uses the **identical exercised middle distinction**, not a rereading of the same words. **PROVED · S** for the marked-pair algebra; **ASSUMED · L** for interpreting concordance as agreement in this one respect of experienced manner.

For public anchoring \(b_i:A_i\simeq K_i\), take \(q'(i)=(q(i),b_i(s_i))\) and an independent public alignment \(F\) with \(F b_u=b_v f\). The premise \(H_i\) says the delivered assertion is linked to an actual licensed exercise, accurately articulated and delivered unchanged. Copy integrity alone is insufficient. A **present comparing** \(c\) has, in \(\Gamma_c\), the two delivered assertions, their purported references, dictionaries, \(F\), and the basis available for each assertion. With fields only, \(c\) can compare the *asserted* accents. With both \(H_i\), the same comparison \([F(a_u)\ne a_v]\) correctly recovers the source \(\chi\). It neither makes \(c\) participation in the earlier look nor recovers its fuller character. The relation can hold even if nobody undertakes \(c\).

**Specific objection about manner.** In G06 the centre can stand out against a still-given darker flank, yet be conspicuous **only by outline**. The predicted tonal sign is positive just as in the paleness case. The supplied receipt distinguishes those completions from *no warranted judgement*. Its foil-bit repair settles the predicted sign, not the experienced manner. **CONJECTURE · L** for tonal prominence; its necessity is **NOT_DERIVABLE_UNDER_STATED_TERMS** from figure, foil and lightness order alone. These are stipulated cases, not observations of Jeremy.

**Serious alternative U — CONJECTURE · L.** Give occurring distinction priority **in the order of specification**, not in time or as an established metaphysical precedence. An independently specified replacement operation and response law can single out a contrast partner before assigning a physical or phenomenal reading. That constrains the structural role; why the sensitive partner is still *given as foil* is owed. Route D instead seeks a justified phenomenal identification from terms not already given experiential meaning. A bare unmarked pair admits no renaming-invariant figure selector, since its swap fixes neither member. That is a limit on those terms, not a refutation of richer D or U, and formal alternative interpretations do not establish actual philosophical zombies.

**Provenance and scope.** The starting proposal, reunion and imaging grant are Jeremy’s; sitting and being Jeremy is his **CHECKED-as-attributed · F**. His objection to AGI and ASI as undefined absolutes concerns the notions themselves, not just certification; it is his position, not a universal theorem. Bound handles and Act/Report proposals were assistant contributions. Historical Track P is unattributed; the commentary attributed to Claude Fable 5.2 is not repository evidence. Alpha-renaming creates no occurrence, construction order is not time, and an occurring telling can misdescribe its referent. A presented absence, absence of a specified pulse under an exhaustive test, missing evidence, and proposed absence of experience are different claims.

## Physical and Bell interfaces

**ASSUMED inputs; PROVED conditionally · B.** For the scoped GR benchmark, import the spacetime, stationary clock trajectories \(\tau_i=N_i t+\beta_i\), and a steady light path of delay \(\mathcal T\). The man stays on the ship. Planet reception at \(t_1,t_2\), with \(N_P(t_2-t_1)=2\,\mathrm h\), samples ship emission on
\[
[\tau_M(t_1-\mathcal T),\,\tau_M(t_2-\mathcal T)].
\]
Stationarity and emission are required over that **retarded interval**. Its duration is set by \(R=N_M/N_P\); its placement by \(\beta_M-R\beta_P-N_M\mathcal T\).

| Case | Planet dwell | Retarded ship duration | Reunion proper times: planet traveller; ship man |
|---|---:|---:|---|
| V, \(R=175{,}320\) | 2 h | 40 Julian years = 350,640 h | \(2\,\mathrm h+T_P;\quad350{,}640\,\mathrm h+T_M\) |
| H, \(R=20\) | 2 h | 40 h | \(2\,\mathrm h+T_P;\quad40\,\mathrm h+T_M\) |

\(T_P,T_M\) are the respective travel-leg contributions. Neither case makes the dwell the complete trip. N1’s weights do not derive these lapses or this spacetime.

For a specified record, choose one resolved binary slot per ship-second, a shared slot schedule and identity codebook, adequate storage, and an in-order decoder. An error-free link of \(R\) usable bits per **planet proper second** suffices over the two receiving hours for those slots. A bound for \(M\) distinguishable answers at fixed decoder side information requires transcript capacity \(\int\mathcal B\,d\tau_P\ge\log_2 M\), counting informative timing, silence, endings and other channels, or fixing them independently of the data. Source age alone sets no universal receiving-time floor. A copy of a tally is not a complete record.

**G05 certificate — PROVED · S.** For a setting-independent normalized nonnegative weight \(w\) on the sixteen local four-response tables, each CHSH row score \(g\) is \(+2\) or \(-2\). With \(m_-=\sum_{g=-2}w(t)\), the completed certificate is
\[
S=2(1-m_-)-2m_-,\qquad \boxed{2-S=4m_-\ge0}.
\]
The imported ideal singlet benchmark gives \(S=2\sqrt2\) with full outcome support, so it excludes this common local weighting, not merely a support assignment. The state, projectors and Born weighting are separate supplied physical terms. The receipt checks eight rows of each sign, a selection control (\(S=4\) postselected versus \(3/2\) on all trials), and a **flat** causal margin between \(3.09\) and \(3.10\,\mu\mathrm s\). No ship/planet causal margin or measured violation is established. Joining keyed reports is not testing locality; a missing packet is not a locally latched no-click. Primary references: [Bell (1964)](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195), [Clauser, Horne, Shimony and Holt (1969)](https://doi.org/10.1103/PhysRevLett.23.880).

### Compact terms ledger

| Terms | Admission and contribution |
|---|---|
| Local exercise, scoped handle, selective figure with still-given foil | **CHOSEN** in P; same-introduction reference is **FORCED_FROM(instance, binding)**. A unit is first one undecomposed instance in this model. Counting, magnitude, additivity and conservation of presence do not follow. No standing subject or global history is supplied. |
| \(f,b_i,F,q',H_i,c,\Gamma_c\) | **CHOSEN** comparison, coding, source-link and present-access terms. Structural answer **FORCED_FROM(marks, bijection)**; source judgement from records is conditional on \(H_i\). Independent source warrant and stronger participation are **OWED**. |
| Finite rows, reports, permission profiles, decoder, supplements | **CHOSEN** task and comparison class, not an inventory of all possibilities. Recoverability **FORCED_FROM(report fibres, target)**. Stated minima cost only supplementary alphabet size or fixed width, with unrestricted shared lookup; acquisition and authentication excluded. |
| Walk, integer weights, \(C,z,m\), equality | **CHOSEN** mathematical terms from N1; tally **FORCED_FROM(walk, oriented weights, integer addition)**; phase **FORCED_FROM(tally, `iph`, carrier terms)**. Decidable equality is **CHOSEN** for the decoder task. Faithfulness is not supplied. |
| Clock origins, scale, phase, boundary | Metric, trajectories, units, origins and path **CHOSEN** for the benchmark. Scale **FORCED_FROM(lapses)**; retarded offset **FORCED_FROM(origins, scale, delay)**. A cochain endpoint term \(b(v)-b(u)\), if added, is a separate **CHOSEN** convention that cancels between common-ended routes. It is neither a clock rate nor a derived action boundary term. General physical calibration is **OWED**. |
| Weighting, unity, continuity | Bell local weights and quantum weighting law are separately **CHOSEN** in their respective models, not consequences of a phase. Gluing existence needs compatible completion terms, uniqueness needs separating restrictions, connectedness needs incidence, indecomposability needs allowed splits. Felt unity, fuller phenomenal identification and personal continuity are **OWED**, not consequences of any of these. |

## Decision ticket for Jeremy — one two-route phase adapter

**Verdict: ready for one implementation slice, pending Jeremy’s approval.** Close the old request to *find* a passage map: it has been supplied. Do not commission another generic decoder theorem or an implementation of presence.

| Ticket field | Specification |
|---|---|
| **Objective and reason** | Express two-route integer recovery directly in terms of N1’s exported **relative phase**, rather than an illustrative modulus or a route tag. This makes precise what a later reader of the phase can learn without changing what N1 promises. |
| **Pinned baseline and inputs** | `omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`; N1 paths above, especially `reunion_tallies`, `walkPhase`, `relative_phase_eq_loop_tally`, `iph_add`; `lean4/Reasoning/ReportDescent.lean`, `descends_iff_fibre_constant`. No cross-branch merge with N2–N4 is needed. |
| **Proposed path and interface** | One proposed leaf, `lean4/WitnessedDifference/ReunionPhaseReadout.lean`, importing the phase and report-descent interfaces. Use `Fin 2` solely to index `direct`, `twoStep` in that order. Define \(a(x)=\texttt{Walk.tally}(i(x))\), \(q(x)=\texttt{walkPhase C z m reunion}(i(x))\). The decoder receives **only** \(q(x)\), not \(x\). |
| **Exact theorem target** | For `C : PhaseCarrier A`, `z : A`, decidable equality on \(A\), \(0<m\), and `C.pow z m = C.one`, prove \(\displaystyle \texttt{Descends}\ q\ a\ \longleftrightarrow\ \texttt{iph C z m 38}\ne\texttt{C.one}\), where descent means \(\exists D:A\to\mathbb Z,\ \forall x:\mathrm{Fin}\,2,\ D(q(x))=a(x)\). Use the loop identity and the existing fibre criterion. No exact-order hypothesis. |
| **Terms, interpretation and novelty** | The two-row restriction and executable equality are **CHOSEN** for this lookup task; 38 is **FORCED_FROM(`reunion_tallies`, subtraction)**. **PROVED · S** on paper above; proposed adapter **NOT_IMPLEMENTED in this call**. This specializes existing theorems, adding finite-decoder equality to N1’s transport setting; it changes neither theorem’s assumptions in its original use. New work is the typed interface, not a new law of phase or experience. |
| **Acceptance and definition of done** | Before any separately authorized work, inspect applicable `AGENTS.md`, contribution rules and exact import signatures at the pin. Accept one kernel-checked statement at an identified revision, with reproducible build and dependency/axiom evidence under the repository’s rules and no proof placeholders. Its statement must give failure at \(m=19\) and make success at \(m=4\) conditional on `C.pow z 2 ≠ C.one`; an unconditional modulo-4 success fails review. If the exact adapter already exists, identify its path and declaration rather than duplicate it. |
| **Non-goals** | No all-walk decoder, integer side channel, physical phase prediction, clock calibration, Bell implementation, phenomenal identification, claim-ID allocation, runtime-gate change or modification of Neon’s branches. |

**Stopping status.** The source comparison and conditional paper result are complete. Transfer of first-person warrant is **NOT_PROVED**; decoding different G04 verdicts from its one unchanged input is **NOT_DERIVABLE_UNDER_STATED_TERMS**. Neither status means an uninspected artifact is absent. No pilot, tool run, build, delegated call, repair call, edit, dispatch, publication or merge was performed. Spend, elapsed time and runtime configuration for this call: **unavailable**.

### Executive handoff

Jeremy, we can now say what Neon’s reunion calculation reports. The two routes tally 40 and 2. Someone told only their phase can tell those tallies apart on that pair precisely when the difference of 38 produces a non-unit phase. If the phases coincide, the calculation can still be exactly right about phase.

On **occurring**, route P admits naming as the distinguishing being done, not as a label that makes an alleged act real. On **reporting**, Neon’s work tells us when a reader can recover an answer or a whole profile of permitted next moves. Accurate, linked figure-and-foil reports can settle whether two looks agreed in accent. On **participation**, learning that answer is not taking part in the earlier look. On **presence**, the useful unresolved distinction is whether the centre stood out *by paleness* or merely looked paler while standing out *by outline*. The same predicted sign fits both.

The **physical and Bell comparisons** stand independently. A calibrated signal can deliver specified slots from a long source interval during a short receiving interval. A common local probability weighting obeys \(2-S=4m_-\ge0\); the ideal singlet benchmark does not admit that weighting. Neither result explains felt unity or continuity.

The ticket is for one small phase-to-tally adapter on the pinned two-route fixture. It is returned for review, not dispatched.
````

## Supplied Repository Modules (Read-Only via `git show`)
### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/Reasoning/WalkHolonomy.lean`
````lean
/-!
# Additive transport and the scream witness (Milestone 10.3)

Layer: formal distinction with an operational specification of a comparison; no
physical reading of the tally.

A finite graph has `n` places and `m` links; link `e` runs from `src e` to
`tgt e` and carries an integer tally `w e` in one common comparison unit. A
formal walk follows links forward (adding the tally) or backward (subtracting
it: a formal reverse subtracts a record, it is not a return journey).

* `tally_append`, `tally_reverse`: the walk tally is additive and a reverse
  negates it.
* `exact_tally`: if `w = dφ`, every walk tallies `φ v - φ u`.
* `closed_zero_iff_path_indep`: zero tally on every closed walk is the same as
  equal tallies for any two walks with common ends.
* `exact_iff_closed_zero`: on a graph with a root reaching every place, the
  tally is exact exactly when every closed walk tallies zero.
* `transport_append`, `transport_reverse`, `exact_transport_indep`: additive
  transport `T_γ z = z + W γ` composes along walks, a reverse undoes it, and an
  exact tally makes it independent of the walk.
* `tally_length_bound`: a walk of length `L` over links with `|w| ≤ M` tallies
  at most `L M` in absolute value (the bound behind `N (2LM + 1)` memory).
* Fixtures: the reunion graph P1 → P2 → P3 (tallies 1, 1) with a direct
  aggregated passage P1 → P3 (tally 40) has scream witness `40 - 2 = 38` and is
  not exact; the chain alone is exact although its potential differs at P1 and
  P3, which are reported alike; two participants each exact on one link (40
  and 1) still compare to 39, so one common tally is needed.

Terms used: `S0_lean_core_host`. Not claimed: that a tally counts years, or any
gravitational rate law.
-/
set_option autoImplicit false

namespace OmegaCodex.Reasoning.WalkHolonomy

structure Graph (n m : Nat) where
  src : Fin m → Fin n
  tgt : Fin m → Fin n
  w : Fin m → Int

variable {n m : Nat}

inductive Walk (G : Graph n m) : Fin n → Fin n → Type where
  | nil (v : Fin n) : Walk G v v
  | fwd (e : Fin m) {v : Fin n} : Walk G (G.tgt e) v → Walk G (G.src e) v
  | bwd (e : Fin m) {v : Fin n} : Walk G (G.src e) v → Walk G (G.tgt e) v

namespace Walk

variable {G : Graph n m}

def tally : {u v : Fin n} → Walk G u v → Int
  | _, _, nil _ => 0
  | _, _, fwd e p => G.w e + tally p
  | _, _, bwd e p => -G.w e + tally p

def length : {u v : Fin n} → Walk G u v → Nat
  | _, _, nil _ => 0
  | _, _, fwd _ p => length p + 1
  | _, _, bwd _ p => length p + 1

def append : {u v x : Fin n} → Walk G u v → Walk G v x → Walk G u x
  | _, _, _, nil _, q => q
  | _, _, _, fwd e p, q => fwd e (append p q)
  | _, _, _, bwd e p, q => bwd e (append p q)

def reverse : {u v : Fin n} → Walk G u v → Walk G v u
  | _, _, nil v => nil v
  | _, _, fwd e p => append (reverse p) (bwd e (nil _))
  | _, _, bwd e p => append (reverse p) (fwd e (nil _))

theorem tally_append {u v x : Fin n} (p : Walk G u v) (q : Walk G v x) :
    tally (append p q) = tally p + tally q := by
  induction p with
  | nil _ => simp [append, tally]
  | fwd e p ih => simp only [append, tally, ih]; omega
  | bwd e p ih => simp only [append, tally, ih]; omega

theorem tally_reverse {u v : Fin n} (p : Walk G u v) :
    tally (reverse p) = - tally p := by
  induction p with
  | nil _ => simp [reverse, tally]
  | fwd e p ih => simp only [reverse, tally_append, tally, ih]; omega
  | bwd e p ih => simp only [reverse, tally_append, tally, ih]; omega

end Walk

open Walk

/-- The tally is exact: a potential on places whose differences give it. -/
def Exact (G : Graph n m) : Prop :=
  ∃ φ : Fin n → Int, ∀ e, G.w e = φ (G.tgt e) - φ (G.src e)

def ClosedZero (G : Graph n m) : Prop :=
  ∀ v (p : Walk G v v), tally p = 0

def PathIndep (G : Graph n m) : Prop :=
  ∀ u v (p q : Walk G u v), tally p = tally q

theorem exact_tally (G : Graph n m) (φ : Fin n → Int)
    (hφ : ∀ e, G.w e = φ (G.tgt e) - φ (G.src e)) {u v : Fin n} (p : Walk G u v) :
    tally p = φ v - φ u := by
  induction p with
  | nil _ => simp [tally]
  | fwd e p ih => simp only [tally, ih, hφ e]; omega
  | bwd e p ih => simp only [tally, ih, hφ e]; omega

theorem exact_closed_zero (G : Graph n m) (h : Exact G) : ClosedZero G := by
  obtain ⟨φ, hφ⟩ := h
  intro v p
  rw [exact_tally G φ hφ p]; omega

theorem closed_zero_iff_path_indep (G : Graph n m) : ClosedZero G ↔ PathIndep G := by
  constructor
  · intro h u v p q
    have := h u (append p (reverse q))
    rw [tally_append, tally_reverse] at this
    omega
  · intro h v p
    exact h v v p (nil v)

/-- Zero closed tallies give an exact tally, read off walks from a root. -/
theorem closed_zero_exact (G : Graph n m) (r : Fin n) (ρ : ∀ v, Walk G r v)
    (h : ClosedZero G) : Exact G := by
  refine ⟨fun v => tally (ρ v), fun e => ?_⟩
  show G.w e = tally (ρ (G.tgt e)) - tally (ρ (G.src e))
  have := h r (append (ρ (G.src e)) (fwd e (reverse (ρ (G.tgt e)))))
  rw [tally_append] at this
  simp only [tally, tally_reverse] at this
  omega

theorem exact_iff_closed_zero (G : Graph n m) (r : Fin n) (ρ : ∀ v, Walk G r v) :
    Exact G ↔ ClosedZero G :=
  ⟨exact_closed_zero G, closed_zero_exact G r ρ⟩

/-- Additive transport along a walk. -/
def transport {G : Graph n m} {u v : Fin n} (p : Walk G u v) (z : Int) : Int :=
  z + tally p

theorem transport_append {G : Graph n m} {u v x : Fin n} (p : Walk G u v)
    (q : Walk G v x) (z : Int) :
    transport (append p q) z = transport q (transport p z) := by
  simp only [transport, tally_append]; omega

theorem transport_reverse {G : Graph n m} {u v : Fin n} (p : Walk G u v) (z : Int) :
    transport (reverse p) (transport p z) = z := by
  simp only [transport, tally_reverse]; omega

theorem exact_transport_indep (G : Graph n m) (h : Exact G) {u v : Fin n}
    (p q : Walk G u v) (z : Int) : transport p z = transport q z := by
  simp only [transport]
  rw [(closed_zero_iff_path_indep G).mp (exact_closed_zero G h) u v p q]

theorem tally_length_bound (G : Graph n m) (M : Nat) (hM : ∀ e, (G.w e).natAbs ≤ M)
    {u v : Fin n} (p : Walk G u v) : (tally p).natAbs ≤ length p * M := by
  induction p with
  | nil _ => simp [tally, length]
  | fwd e p ih =>
    simp only [tally, length, Nat.succ_mul]
    have := hM e
    have := Int.natAbs_add_le (G.w e) (tally p)
    omega
  | bwd e p ih =>
    simp only [tally, length, Nat.succ_mul]
    have := hM e
    have := Int.natAbs_add_le (-G.w e) (tally p)
    have : (-G.w e).natAbs = (G.w e).natAbs := Int.natAbs_neg _
    omega

/-! ## Fixtures -/

/-- The reunion graph: links P1 → P2 (1), P2 → P3 (1), P1 → P3 (40). -/
def reunion : Graph 3 3 where
  src := fun e => if e.val = 1 then 1 else 0
  tgt := fun e => if e.val = 0 then 1 else 2
  w := fun e => if e.val = 2 then 40 else 1

def twoStep : Walk reunion 0 2 := fwd (G := reunion) 0 (fwd (G := reunion) 1 (nil 2))
def direct : Walk reunion 0 2 := fwd (G := reunion) 2 (nil 2)

theorem reunion_tallies : tally twoStep = 2 ∧ tally direct = 40 := by
  decide

/-- The scream witness of the reunion graph. -/
theorem reunion_scream : tally direct - tally twoStep = 38 := by
  decide

theorem reunion_not_exact : ¬ Exact reunion := by
  intro h
  have := (closed_zero_iff_path_indep reunion).mp (exact_closed_zero reunion h)
    0 2 twoStep direct
  rw [reunion_tallies.1, reunion_tallies.2] at this
  omega

/-- The chain alone: P1 → P2 → P3 with tallies 1, 1. -/
def chain : Graph 3 2 where
  src := fun e => if e.val = 0 then 0 else 1
  tgt := fun e => if e.val = 0 then 1 else 2
  w := fun _ => 1

/-- Exact on the chain, yet the potential differs at P1 and P3, which a
separation report reads alike: exactness does not forbid the scream. -/
theorem chain_exact_not_descending :
    (∀ e, chain.w e = (fun v : Fin 3 => (v.val : Int)) (chain.tgt e)
                    - (fun v : Fin 3 => (v.val : Int)) (chain.src e)) ∧
    (fun v : Fin 3 => (v.val : Int)) 0 ≠ (fun v : Fin 3 => (v.val : Int)) 2 := by
  decide

/-- Two participants, one link each way of comparison: each exact alone (40 and
1 on one link), the comparison is 39. -/
def oneLink (t : Int) : Graph 2 1 where
  src := fun _ => 0
  tgt := fun _ => 1
  w := fun _ => t

theorem separate_exact_unequal :
    Exact (oneLink 40) ∧ Exact (oneLink 1) ∧
    tally (fwd (G := oneLink 40) 0 (nil 1)) - tally (fwd (G := oneLink 1) 0 (nil 1)) = 39 := by
  refine ⟨⟨fun v => if v.val = 1 then 40 else 0, ?_⟩, ⟨fun v => if v.val = 1 then 1 else 0, ?_⟩, ?_⟩
  · decide
  · decide
  · decide

end OmegaCodex.Reasoning.WalkHolonomy
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/ClockComparison.lean`
````lean
import WitnessedDifference.FiniteHermitianization
import WitnessedDifference.Observer
import WitnessedDifference.Succession

/-!
# Local clock presentations and comparison offsets

The observer, registered succession and comparison event pairs are inputs.
The comparison graph concerns clock origins. Its reversible edges are separate
from the directed succession paths within each clock.
-/
namespace WitnessedDifference.ClockComparison

open WitnessedDifference.FiniteHermitianization

structure ClockPresentation (Event Trace Verdict : Type) where
  observer : ObserverPacket Event Q Trace Verdict
  next : Event → Event → Prop
  advances : ∀ {a b}, next a b → observer.report a < observer.report b

theorem tick_retained {Event Trace Verdict : Type}
    (clock : ClockPresentation Event Trace Verdict) (event : Event) :
    clock.observer.memory.retrieve (clock.observer.memory.store (clock.observer.report event)) =
      some (clock.observer.report event) :=
  clock.observer.report_reaccessible event

/-- A witness of one registered tick names its two events and its local succession edge. -/
structure Tick {Event Trace Verdict : Type} (clock : ClockPresentation Event Trace Verdict) where
  before : Event
  after : Event
  registered : clock.next before after

theorem Tick.readout_advances {Event Trace Verdict : Type}
    {clock : ClockPresentation Event Trace Verdict} (tick : Tick clock) :
    clock.observer.report tick.before < clock.observer.report tick.after :=
  clock.advances tick.registered

/-- The two local events are a declared match. The type supplies no global event ID. -/
structure EventMatch (Left Right : Type) where
  left : Left
  right : Right

/-- Add this correction on the right relative to the left to equalize the matched readings. -/
def EventMatch.offset {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) : Q :=
  left.observer.report m.left - right.observer.report m.right

private theorem sub_add_cancel {a b : Q} : a - b + b = a := by rat_ring
private theorem add_sub_cancel {a b : Q} : a + b - b = a := by rat_ring
private theorem neg_sub (a b : Q) : -(a - b) = b - a := by rat_ring

private theorem add_right_cancel {a b : Q} (c : Q) (equal : a + c = b + c) : a = b := by
  have cancelled := congrArg (fun z : Q => z - c) equal
  simpa only [add_sub_cancel] using cancelled

private theorem rat_add_right_comm (a b c : Q) : a + b + c = a + c + b := by
  rw [Q.add_assoc, Q.add_assoc, Q.add_comm b c]

theorem EventMatch.equalized_iff {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) (u v : Q) :
    left.observer.report m.left + u = right.observer.report m.right + v ↔
      v - u = m.offset left right := by
  unfold EventMatch.offset
  let l := left.observer.report m.left
  let r := right.observer.report m.right
  change l + u = r + v ↔ v - u = l - r
  have left_eq : (v - u + u) + r = r + v := by
    rw [sub_add_cancel, Q.add_comm]
  have right_eq : (l - r + u) + r = l + u := by
    rw [Q.sub_eq_add_neg, rat_add_right_comm l (-r) u, Q.add_assoc,
      Q.neg_add_cancel, Q.add_zero]
  constructor
  · intro h
    exact add_right_cancel u (add_right_cancel r
      (left_eq.trans (h.symm.trans right_eq.symm)))
  · intro h
    exact right_eq.symm.trans ((congrArg (fun z : Q => (z + u) + r) h.symm).trans left_eq)

private theorem rat_telescope (a b c : Q) : (b - a) + (c - b) = c - a := by
  simp only [Q.sub_eq_add_neg]
  rw [Q.add_comm b (-a), Q.add_comm c (-b), Q.add_assoc, ← Q.add_assoc b (-b) c,
    Q.add_neg_cancel, Q.zero_add, Q.add_comm (-a) c]

private local instance : AddCommGroup Q where
  add_assoc := Q.add_assoc
  zero_add := Q.zero_add
  add_zero := Q.add_zero
  add_comm := Q.add_comm
  sub_eq_add_neg := Q.sub_eq_add_neg
  add_neg_cancel := Q.add_neg_cancel
  sub_self := Q.sub_self
  telescope := rat_telescope
  triangle_zero := by
    intro a b c
    rw [Q.sub_eq_add_neg (c - b), neg_sub, rat_add_right_comm,
      Q.add_comm (c - b), rat_telescope, rat_telescope, Q.sub_self]

structure Graph (V : Type) where
  edge : V → V → Prop
  reverse : ∀ {a b}, edge a b → edge b a
  offset : ∀ {a b}, edge a b → Q
  antisym : ∀ {a b} (e : edge a b), offset (reverse e) = -offset e

abbrev Graph.Walk {V : Type} (g : Graph V) := FinitePath g.edge

def Graph.sum {V : Type} (g : Graph V) {a b : V} (w : g.Walk a b) : Q :=
  w.duration g.offset

/-- Explicit selected root walks avoid any choice principle. A finite connected graph can supply them by a search. -/
abbrev Graph.RootWalks {V : Type} (g : Graph V) (root : V) := ∀ v, g.Walk root v

def Graph.Potential {V : Type} (g : Graph V) (p : V → Q) : Prop :=
  ∀ {a b} (e : g.edge a b), g.offset e = p b - p a

/-- The model fits exactly the supplied event matches when the edge weights come from their readouts. -/
theorem matched_readouts_iff_potential {V : Type} {Event Trace Verdict : V → Type}
    (g : Graph V) (clock : ∀ v, ClockPresentation (Event v) (Trace v) (Verdict v))
    (matched : ∀ {a b}, g.edge a b → EventMatch (Event a) (Event b))
    (recorded : ∀ {a b} (e : g.edge a b), g.offset e = (matched e).offset (clock a) (clock b))
    (p : V → Q) :
    (∀ {a b} (e : g.edge a b),
      (clock a).observer.report (matched e).left + p a =
        (clock b).observer.report (matched e).right + p b) ↔ g.Potential p := by
  constructor
  · intro equalized a b e
    exact (recorded e).trans
      (((matched e).equalized_iff (clock a) (clock b) (p a) (p b)).mp (equalized e)).symm
  · intro hp a b e
    exact ((matched e).equalized_iff (clock a) (clock b) (p a) (p b)).mpr
      ((hp e).symm.trans (recorded e))

private theorem sum_append {V : Type} (g : Graph V) {a b c : V}
    (p : g.Walk a b) (q : g.Walk b c) :
    g.sum (p.append q) = g.sum p + g.sum q :=
  FinitePath.duration_append g.offset p q

def Graph.reverseWalk {V : Type} (g : Graph V) : {a b : V} → g.Walk a b → g.Walk b a
  | _, _, .nil v => .nil v
  | _, _, .cons e tail => (g.reverseWalk tail).append (.cons (g.reverse e) (.nil _))

private theorem sum_reverse {V : Type} (g : Graph V) {a b : V} (p : g.Walk a b) :
    g.sum (g.reverseWalk p) = -g.sum p := by
  induction p with
  | nil => exact Q.neg_zero.symm
  | cons e tail ih =>
    rw [Graph.reverseWalk, sum_append, ih]
    change -g.sum tail + (g.offset (g.reverse e) + 0) = -(g.offset e + g.sum tail)
    rw [g.antisym, Q.add_zero, Q.neg_add, Q.add_comm]

theorem sum_of_potential {V : Type} (g : Graph V) (p : V → Q) (hp : g.Potential p)
    {a b : V} (w : g.Walk a b) : g.sum w = p b - p a := by
  have eq : @Graph.offset V g = @FinitePath.potentialWeight V Q g.edge _ p := by
    funext a b e
    exact hp e
  unfold Graph.sum
  rw [eq]
  exact FinitePath.duration_potential p w

theorem potential_iff_closed_sums_zero {V : Type} (g : Graph V) {root : V}
    (paths : g.RootWalks root) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0 := by
  constructor
  · intro ⟨p, hp⟩ v w
    rw [sum_of_potential g p hp w, Q.sub_self]
  · intro flat
    refine ⟨fun v => g.sum (paths v), ?_⟩
    intro a b e
    let w := (paths a).append (.cons e (g.reverseWalk (paths b)))
    have zero := flat root w
    change g.sum ((paths a).append (.cons e (g.reverseWalk (paths b)))) = 0 at zero
    rw [sum_append] at zero
    change g.sum (paths a) + (g.offset e + g.sum (g.reverseWalk (paths b))) = 0 at zero
    rw [sum_reverse, ← Q.add_assoc, ← Q.sub_eq_add_neg] at zero
    have h := congrArg (fun z : Q => z + g.sum (paths b)) zero
    simp only [sub_add_cancel, Q.zero_add] at h
    change g.offset e = g.sum (paths b) - g.sum (paths a)
    rw [← h, Q.add_comm (g.sum (paths a)), add_sub_cancel]

private theorem select_fin_walks {n : Nat} (F : Fin n → Type)
    (existsWalk : ∀ v, Nonempty (F v)) : Nonempty (∀ v, F v) := by
  induction n with
  | zero => exact ⟨fun v => Fin.elim0 v⟩
  | succ n ih =>
    obtain ⟨first⟩ := existsWalk 0
    obtain ⟨rest⟩ := ih (fun v : Fin n => F v.succ) (fun v => existsWalk v.succ)
    exact ⟨Fin.cases first rest⟩

theorem finite_connected_potential_iff {n : Nat} (g : Graph (Fin n)) {root : Fin n}
    (connected : ∀ v, Nonempty (g.Walk root v)) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0 := by
  obtain ⟨paths⟩ := select_fin_walks (g.Walk root) connected
  exact potential_iff_closed_sums_zero g paths

theorem nonzero_cycle_obstructs {V : Type} (g : Graph V) {v : V} (w : g.Walk v v)
    (nonzero : g.sum w ≠ 0) : ¬ ∃ p, g.Potential p := by
  intro ⟨p, hp⟩
  exact nonzero ((sum_of_potential g p hp w).trans (Q.sub_self _))

theorem potentials_differ_by_constant {V : Type} (g : Graph V) {root : V}
    (connected : ∀ v, Nonempty (g.Walk root v)) {p q : V → Q}
    (hp : g.Potential p) (hq : g.Potential q) :
    ∀ v, q v = p v + (q root - p root) := by
  intro v
  obtain ⟨path⟩ := connected v
  have eq := (sum_of_potential g p hp path).symm.trans (sum_of_potential g q hq path)
  rw [← sub_add_cancel (a := q v) (b := q root), ← eq, Q.sub_eq_add_neg,
    Q.add_assoc, Q.add_comm (-p root), ← Q.sub_eq_add_neg]

private theorem add_differences (a b c d : Q) : (a - b) + (c - d) = (a + c) - (b + d) := by
  simp only [Q.sub_eq_add_neg, Q.neg_add]
  rw [Q.add_assoc, Q.add_left_comm (-b) c, ← Q.add_assoc a c]

/-- If every local readout at v increases by origin v, its correction decreases by origin v. -/
def Graph.shiftOrigin {V : Type} (g : Graph V) (origin : V → Q) : Graph V where
  edge := g.edge
  reverse := g.reverse
  offset := fun {a b} e => g.offset e + (origin a - origin b)
  antisym := by
    intro a b e
    change g.offset (g.reverse e) + (origin b - origin a) = -(g.offset e + (origin a - origin b))
    rw [g.antisym, Q.neg_add, neg_sub]

theorem origin_shift_of_readouts (left right u v : Q) :
    (left + u) - (right + v) = (left - right) + (u - v) :=
  (add_differences left right u v).symm

theorem potential_add_constant {V : Type} (g : Graph V) {p : V → Q}
    (hp : g.Potential p) (constant : Q) :
    g.Potential (fun v => p v + constant) := by
  intro a b e
  change g.offset e = (p b + constant) - (p a + constant)
  rw [origin_shift_of_readouts, Q.sub_self, Q.add_zero, hp e]

theorem sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {a b : V} (w : g.Walk a b) :
    (g.shiftOrigin origin).sum w = g.sum w + (origin a - origin b) := by
  induction w with
  | nil => simp only [Graph.sum, FinitePath.duration, Q.sub_self, Q.add_zero]
  | @cons a b c e tail ih =>
    change (g.offset e + (origin a - origin b)) + (g.shiftOrigin origin).sum tail =
      (g.offset e + g.sum tail) + (origin a - origin c)
    rw [ih, Q.add_assoc, Q.add_left_comm (origin a - origin b),
      Q.add_comm (origin a - origin b), rat_telescope, ← Q.add_assoc]

theorem closed_sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {v : V} (w : g.Walk v v) : (g.shiftOrigin origin).sum w = g.sum w := by
  rw [sum_shiftOrigin, Q.sub_self, Q.add_zero]

theorem potential_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {p : V → Q} (hp : g.Potential p) :
    (g.shiftOrigin origin).Potential (fun v => p v - origin v) := by
  intro a b e
  change g.offset e + (origin a - origin b) = p b - origin b - (p a - origin a)
  rw [hp e]
  simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_assoc]
  rw [Q.add_left_comm (-origin b) (-p a), Q.add_comm (-origin b) (origin a)]

theorem exactness_shiftOrigin_iff {V : Type} (g : Graph V) (origin : V → Q)
    {root : V} (paths : g.RootWalks root) :
    (∃ p, (g.shiftOrigin origin).Potential p) ↔ ∃ p, g.Potential p := by
  rw [potential_iff_closed_sums_zero (g.shiftOrigin origin) paths, potential_iff_closed_sums_zero g paths]
  constructor
  · intro shifted v w
    exact (closed_sum_shiftOrigin g origin w).symm.trans (shifted v w)
  · intro original v w
    exact (closed_sum_shiftOrigin g origin w).trans (original v w)

private def triangleWeight (a b : Fin 3) : Q :=
  if a = 0 ∧ b = 1 then 1 / 2
  else if a = 1 ∧ b = 2 then 1 / 3
  else if a = 2 ∧ b = 0 then 1 / 4
  else if a = 1 ∧ b = 0 then -(1 / 2)
  else if a = 2 ∧ b = 1 then -(1 / 3)
  else if a = 0 ∧ b = 2 then -(1 / 4)
  else 0

def triangle : Graph (Fin 3) where
  edge := fun a b => a ≠ b
  reverse := Ne.symm
  offset := fun {a b} _ => triangleWeight a b
  antisym := by
    have antisym : ∀ a b : Fin 3, triangleWeight b a = -triangleWeight a b := by decide +kernel
    intro a b _
    exact antisym a b

def triangleWalk : triangle.Walk 0 0 :=
  .cons (b := 1) (by change (0 : Fin 3) ≠ 1; decide)
    (.cons (b := 2) (by change (1 : Fin 3) ≠ 2; decide)
      (.cons (by change (2 : Fin 3) ≠ 0; decide) (.nil 0)))

theorem triangle_cycle_sum : triangle.sum triangleWalk = 13 / 12 := by decide +kernel

theorem each_pair_satisfiable {a b : Fin 3} (e : triangle.edge a b) :
    ∃ p : Fin 3 → Q, triangle.offset e = p b - p a ∧
      triangle.offset (triangle.reverse e) = p a - p b := by
  refine ⟨fun v => if v = b then triangle.offset e else 0, ?_⟩
  have h : a ≠ b := e
  constructor
  · simp only [if_true, if_neg h, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  · rw [triangle.antisym e]
    simp only [if_true, if_neg h, Q.sub_eq_add_neg, Q.zero_add]

theorem triangle_inconsistent : ¬ ∃ p, triangle.Potential p :=
  nonzero_cycle_obstructs triangle triangleWalk (by rw [triangle_cycle_sum]; decide +kernel)

end WitnessedDifference.ClockComparison
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/PathAction.lean`
````lean
import WitnessedDifference.Succession

/-!
# Path action: pairing, additive action and phase on finite paths

New statements for the first three slices of the study "where action first appears"
(2026-11-13). Nothing is copied from a legacy repository. The path type, its concatenation
and the summed per-step value are those of `WitnessedDifference.Succession` (TFQ-0550,
TFQ-0551); nothing there is restated. Core Lean only.

Formal distinctions on declared finite paths. None is an operational specification or a
performed witnessing, and none is a statement about a physical system, an integral, a limit
or an equation of motion.

Supplied, not derived here: the step relation, the per-step cost, the carrier of phases
(an associative product with a unit) and the unit phase.

1. Pairing. A relabelling carries steps to steps. Paths go forward along it (`push`), a
   per-step value comes back (`pull`). The summed value on the pushed path equals the
   pulled-back value on the path (`pairing_invariant`); the number changes when the value
   is not moved (`unmoved_value_changes`). The pullback of a difference is the difference
   of the pullback (`pull_difference`), and one step paired with a difference is the change
   across the step (`difference_on_step`). A relabelling that keeps every per-step value
   keeps every path total (`total_kept`).
2. Action. `action` is `duration` read as cost. It adds under concatenation
   (`action_append`); every value on paths that is zero on empty paths and adds under
   concatenation is the action of its own per-step cost (`additive_is_action`,
   `additive_unique`). Control: one cost gives two paths with the same ends the actions 1
   and 2 and is the difference of no function (`action_tells_paths_apart`,
   `lop_not_a_difference`).
3. Phase. With actions in `Nat`, the product of the step phases is the unit phase raised
   to the action (`pathPhase_eq_pow_action`), and concatenation goes to the product
   (`pathPhase_append`). If `n` units make a full turn the phase reads the action modulo
   `n` only (`phase_of_action_mod`). With `-1` over the integers the phase is the parity
   sign (`sign_of_path`), and over the integers a unit phase with any full turn is `1` or
   `-1` (`int_turn_is_sign`). The phase does not give back the action
   (`phase_forgets_action`).

Not shown: signed actions (they need an inverse phase), any sum over paths, any root of
unity other than `-1`, and any reason to prefer one cost.
-/

namespace WitnessedDifference.PathAction

open WitnessedDifference WitnessedDifference.FinitePath

universe u v w g

/-- A relabelling: a map of configurations that carries steps to steps. -/
structure Relabel {V : Type u} {W : Type v} (N : V → V → Prop) (M : W → W → Prop) where
  on : V → W
  step : ∀ {a b : V}, N a b → M (on a) (on b)

variable {V : Type u} {W : Type v} {N : V → V → Prop} {M : W → W → Prop}

/-- Steps go forward along a relabelling. -/
def push (r : Relabel N M) : {a b : V} → FinitePath N a b → FinitePath M (r.on a) (r.on b)
  | _, _, .nil a => .nil (r.on a)
  | _, _, .cons s t => .cons (r.step s) (push r t)

/-- A per-step value comes back along a relabelling. -/
def pull {R : Type w} (r : Relabel N M) (wt : ∀ {x y : W}, M x y → R) :
    ∀ {a b : V}, N a b → R := fun s => wt (r.step s)

theorem push_append (r : Relabel N M) {a b c : V}
    (p : FinitePath N a b) (q : FinitePath N b c) :
    push r (append p q) = append (push r p) (push r q) := by
  induction p with
  | nil => rfl
  | cons s t ih => simp only [append, push]; rw [ih]

/-- The pairing does not change: value pulled back on the path = value on the pushed path. -/
theorem pairing_invariant {R : Type w} [AddMonoid R] (r : Relabel N M)
    (wt : ∀ {x y : W}, M x y → R) {a b : V} (p : FinitePath N a b) :
    duration wt (push r p) = duration (pull r wt) p := by
  induction p with
  | nil => rfl
  | cons s t ih => simp only [push, duration]; rw [ih]; rfl

/-- The pullback of a difference is the difference of the pullback. -/
theorem pull_difference {R : Type w} [Sub R] (r : Relabel N M) (f : W → R)
    {a b : V} (s : N a b) :
    pull r (potentialWeight (Next := M) f) s = potentialWeight (Next := N) (fun x => f (r.on x)) s :=
  rfl

/-- One step paired with a value is that value. -/
theorem one_step {R : Type w} [AddMonoid R] (wt : ∀ {x y : V}, N x y → R)
    {a b : V} (s : N a b) :
    duration (Next := N) wt (FinitePath.cons s (FinitePath.nil b)) = wt s :=
  AddMonoid.add_zero (wt s)

/-- One step paired with a difference is the change of the function across the step. -/
theorem difference_on_step {R : Type w} [AddCommGroup R] (f : V → R) {a b : V} (s : N a b) :
    duration (Next := N) (potentialWeight (Next := N) f)
      (FinitePath.cons s (FinitePath.nil b)) = f b - f a :=
  duration_potential f (FinitePath.cons s (FinitePath.nil b))

/-- If a relabelling of one step relation keeps every per-step value, it keeps every path total. -/
theorem total_kept {R : Type w} [AddMonoid R] (r : Relabel N N)
    (wt : ∀ {x y : V}, N x y → R) (keep : ∀ {a b : V} (s : N a b), wt (r.step s) = wt s)
    {a b : V} (p : FinitePath N a b) :
    duration wt (push r p) = duration wt p := by
  rw [pairing_invariant]
  induction p with
  | nil => rfl
  | cons s t ih => simp only [duration]; rw [ih]; exact congrArg (· + _) (keep s)

/-! ## Control: the value must travel with the relabelling -/

def Any (_ _ : Bool) : Prop := True

def flip : Relabel Any Any where
  on := fun b => !b
  step := fun _ => trivial

local instance intAdd : AddMonoid Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero

def lop : ∀ {x y : Bool}, Any x y → Int := fun {x y} _ => if x = false ∧ y = true then 1 else 0

def up : FinitePath Any false true := .cons trivial (.nil true)

theorem unmoved_value_changes :
    duration lop (push flip up) ≠ duration lop up := by decide

theorem moved_value_agrees :
    duration lop (push flip up) = duration (pull flip lop) up := pairing_invariant flip lop up


/-! ## Action as an additive count along a path -/

/-- The action of a path: the sum of a supplied per-step cost. It is `duration` read as cost. -/
abbrev action {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R)
    {a b : V} (p : FinitePath N a b) : R := duration cost p

theorem action_nil {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R) (a : V) :
    action (N := N) cost (FinitePath.nil a) = 0 := rfl

theorem action_append {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R)
    {a b c : V} (p : FinitePath N a b) (q : FinitePath N b c) :
    action cost (append p q) = action cost p + action cost q :=
  duration_append cost p q

/-- A value on paths that is zero on empty paths and adds under concatenation. -/
structure Additive {R : Type w} [AddMonoid R]
    (F : ∀ {a b : V}, FinitePath N a b → R) : Prop where
  empty : ∀ a : V, F (FinitePath.nil a) = 0
  join : ∀ {a b c : V} (p : FinitePath N a b) (q : FinitePath N b c),
    F (append p q) = F p + F q

/-- The per-step cost read off a value on paths. -/
def stepCost {R : Type w} (F : ∀ {a b : V}, FinitePath N a b → R) :
    ∀ {x y : V}, N x y → R := fun {_ y} s => F (FinitePath.cons s (FinitePath.nil y))

/-- Every additive value on paths is the action of its own per-step cost. -/
theorem additive_is_action {R : Type w} [AddMonoid R]
    (F : ∀ {a b : V}, FinitePath N a b → R) (hF : Additive (N := N) F)
    {a b : V} (p : FinitePath N a b) : F p = action (stepCost (N := N) F) p := by
  induction p with
  | nil a => exact hF.empty a
  | cons s t ih =>
      have h := hF.join (FinitePath.cons s (FinitePath.nil _)) t
      simp only [append] at h
      rw [h, ih]
      rfl

theorem action_additive {R : Type w} [AddMonoid R] (cost : ∀ {x y : V}, N x y → R) :
    Additive (N := N) (fun {_ _} p => action cost p) :=
  ⟨fun _ => rfl, fun p q => duration_append cost p q⟩

/-- Two additive values with the same per-step cost are the same. -/
theorem additive_unique {R : Type w} [AddMonoid R]
    (F G : ∀ {a b : V}, FinitePath N a b → R)
    (hF : Additive (N := N) F) (hG : Additive (N := N) G)
    (same : ∀ {x y : V} (s : N x y), stepCost (N := N) F s = stepCost (N := N) G s)
    {a b : V} (p : FinitePath N a b) : F p = G p := by
  rw [additive_is_action F hF, additive_is_action G hG]
  induction p with
  | nil => rfl
  | cons s t ih => simp only [action, duration] at ih ⊢; rw [ih, same s]

/-- Control: the action tells apart two paths with the same ends. -/
def round : FinitePath Any false true :=
  @FinitePath.cons Bool Any false true true trivial
    (@FinitePath.cons Bool Any true false true trivial
      (@FinitePath.cons Bool Any false true true trivial (FinitePath.nil true)))

theorem action_tells_paths_apart : action lop up = 1 ∧ action lop round = 2 := by decide

/-- So this cost is not the difference of any function of the configuration. -/
theorem lop_not_a_difference (f : Bool → Int) :
    ¬ ∀ {x y : Bool} (s : Any x y), lop s = f y - f x := by
  intro h
  have h1 : lop (x := false) (y := true) trivial = f true - f false := h trivial
  have h2 : lop (x := true) (y := false) trivial = f false - f true := h trivial
  have e1 : lop (x := false) (y := true) trivial = 1 := by decide
  have e2 : lop (x := true) (y := false) trivial = 0 := by decide
  omega

/-! ## Phase -/

/-- A carrier for phases: an associative product with a unit. Supplied. -/
structure PhaseCarrier (G : Type g) where
  one : G
  mul : G → G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

namespace PhaseCarrier

variable {G : Type g} (C : PhaseCarrier G)

def pow (z : G) : Nat → G
  | 0 => C.one
  | n + 1 => C.mul z (pow z n)

theorem pow_add (z : G) (m n : Nat) : C.pow z (m + n) = C.mul (C.pow z m) (C.pow z n) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (C.one_mul _).symm
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [pow]
      rw [ih, C.mul_assoc]

theorem one_pow (n : Nat) : C.pow C.one n = C.one := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow]; rw [ih, C.one_mul]

theorem pow_mul_turn (z : G) (n : Nat) (turn : C.pow z n = C.one) (k : Nat) :
    C.pow z (n * k) = C.one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, pow_add, ih, turn, C.one_mul]

/-- If `n` units make a full turn, the phase reads the count modulo `n` only. -/
theorem pow_mod (z : G) (n : Nat) (turn : C.pow z n = C.one) (s : Nat) :
    C.pow z s = C.pow z (s % n) := by
  have h : s = n * (s / n) + s % n := (Nat.div_add_mod s n).symm
  have e : C.pow z s = C.pow z (n * (s / n) + s % n) := congrArg (C.pow z) h
  rw [e, pow_add, pow_mul_turn C z n turn, C.one_mul]

end PhaseCarrier

local instance natAdd : AddMonoid Nat where
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero

/-- The phase of a path: the product of the phases of its steps. -/
def pathPhase {G : Type g} (C : PhaseCarrier G) (z : G) (cost : ∀ {x y : V}, N x y → Nat) :
    {a b : V} → FinitePath N a b → G
  | _, _, .nil _ => C.one
  | _, _, .cons s t => C.mul (C.pow z (cost s)) (pathPhase C z cost t)

/-- The phase of a path is the unit phase raised to its action. -/
theorem pathPhase_eq_pow_action {G : Type g} (C : PhaseCarrier G) (z : G)
    (cost : ∀ {x y : V}, N x y → Nat) {a b : V} (p : FinitePath N a b) :
    pathPhase C z cost p = C.pow z (action cost p) := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      simp only [pathPhase, action, duration]
      rw [ih]
      exact (C.pow_add z _ _).symm

/-- Joining paths multiplies phases. -/
theorem pathPhase_append {G : Type g} (C : PhaseCarrier G) (z : G)
    (cost : ∀ {x y : V}, N x y → Nat) {a b c : V}
    (p : FinitePath N a b) (q : FinitePath N b c) :
    pathPhase C z cost (append p q) = C.mul (pathPhase C z cost p) (pathPhase C z cost q) := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action, pathPhase_eq_pow_action,
    action_append, C.pow_add]

/-- With `n` units to the turn, two paths whose actions agree modulo `n` have one phase. -/
theorem phase_of_action_mod {G : Type g} (C : PhaseCarrier G) (z : G) (n : Nat)
    (turn : C.pow z n = C.one) (cost : ∀ {x y : V}, N x y → Nat)
    {a b a' b' : V} (p : FinitePath N a b) (q : FinitePath N a' b')
    (h : action cost p % n = action cost q % n) :
    pathPhase C z cost p = pathPhase C z cost q := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action, C.pow_mod z n turn (action cost p),
    C.pow_mod z n turn (action cost q), h]

/-- A relabelling that keeps every per-step cost keeps every phase. -/
theorem phase_kept {G : Type g} (C : PhaseCarrier G) (z : G) (r : Relabel N N)
    (cost : ∀ {x y : V}, N x y → Nat)
    (keep : ∀ {a b : V} (s : N a b), cost (r.step s) = cost s)
    {a b : V} (p : FinitePath N a b) :
    pathPhase C z cost (push r p) = pathPhase C z cost p := by
  rw [pathPhase_eq_pow_action, pathPhase_eq_pow_action]
  exact congrArg (C.pow z) (total_kept r cost keep p)

/-! ### The sign: two units to the turn, over the integers -/

def intPhases : PhaseCarrier Int where
  one := 1
  mul := (· * ·)
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one

theorem sign_turn : intPhases.pow (-1) 2 = 1 := by decide

theorem sign_even (k : Nat) : intPhases.pow (-1) (2 * k) = 1 :=
  intPhases.pow_mul_turn (-1) 2 sign_turn k

theorem sign_odd (k : Nat) : intPhases.pow (-1) (2 * k + 1) = -1 := by
  rw [intPhases.pow_add, sign_even]; decide

/-- The sign of a path is `1` when its action is even and `-1` when it is odd. -/
theorem sign_of_path (cost : ∀ {x y : V}, N x y → Nat) {a b : V} (p : FinitePath N a b) :
    (action cost p % 2 = 0 → pathPhase intPhases (-1) cost p = 1) ∧
    (action cost p % 2 = 1 → pathPhase intPhases (-1) cost p = -1) := by
  rw [pathPhase_eq_pow_action]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : action cost p = 2 * (action cost p / 2) := by omega
    rw [e]; exact sign_even _
  · have e : action cost p = 2 * (action cost p / 2) + 1 := by omega
    rw [e]; exact sign_odd _

/-- Over the integers the only phases with a full turn are `1` and `-1`. -/
theorem int_turn_is_sign (z : Int) (n : Nat) (hn : 0 < n) (turn : intPhases.pow z n = 1) :
    z = 1 ∨ z = -1 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
      have h : z * intPhases.pow z k = 1 := turn
      have h2 : z.natAbs * (intPhases.pow z k).natAbs = 1 := by
        rw [← Int.natAbs_mul, h]; rfl
      have h3 : z.natAbs = 1 := Nat.dvd_one.mp ⟨_, h2.symm⟩
      omega

/-- Control: the phase does not give back the action. -/
theorem phase_forgets_action : intPhases.pow (-1) 0 = intPhases.pow (-1) 2 ∧ (0 : Nat) ≠ 2 := by
  decide

end WitnessedDifference.PathAction
````
~~~

</details>

## Public response

## 1. Existing result reused

**A tally counts elapsed time here because each forward edge is calibrated against an ideal clock on a specified timelike segment.** Addition then extends the calibration to a history. Subtraction enters only when comparing two histories. In the control, the traveller’s return adds **4** proper units; the traveller accumulates **8**, the stationary reference accumulates **10**, and reference minus traveller is **+2**.

The following source receipt is **CHECKED · STRUCTURAL RESULT** against the supplied text at `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, not against a fresh build.

| Pinned path and declarations | Reuse in T03 |
|---|---|
| `lean4/Reasoning/WalkHolonomy.lean`: `Graph`, `Walk`, `Walk.tally`, `Walk.tally_append`, `Walk.tally_reverse` | Use the existing walk and tally unchanged. The tally of \(p\) followed by the formal reverse of \(q\) is \(W(p)-W(q)\). |
| Same path: `reunion`, `reunion_tallies`, `reunion_scream` | Reuse only the three-vertex incidence pattern from `reunion`. Its weights give \(40-2=38\) in its own common unit; they are **not** the weights of the moving-clock control. |
| `lean4/WitnessedDifference/PathAction.lean`: `action_append`, `additive_is_action`, `additive_unique` | On the declared finite paths, an additive value zero on empty paths is the sum of its one-step values. T03 needs a physical reason for the **one-step values**, not another path-sum theorem. |
| `lean4/WitnessedDifference/ClockComparison.lean`: `Tick.readout_advances`, `EventMatch.offset`, `EventMatch.equalized_iff`, `closed_sum_shiftOrigin` | Increasing readings, corrections to matched readings, and invariance of a closed offset sum are distinct from a clock-rate law. None selects the proper duration of a moving leg. |

## 2. Precise missing connection

The missing connection is an **edgewise calibration that survives subdivision**. Matching the final difference is too weak: even matching *both final clock totals* can conceal wrong durations on the individual legs.

For a calibrated graph \(G\), let \(H_G(a,b)\) contain only forward histories from \(a\) to \(b\). There is an inclusion \(i:H_G(a,b)\to\mathrm{Walk}_G(a,b)\), but no physical reverse operation is needed on \(H_G\). With \(\epsilon>0\) the physical duration represented by one graph tick, the proposed interface is
\[
\begin{aligned}
\tau(p)&=\epsilon W(i(p))\ \ge 0,\\
\tau(p\cdot q)&=\tau(p)+\tau(q),\\
\Delta\tau(p,q)&=\epsilon W\!\left(i(p)\cdot i(q)^{-1}\right)
                 =\tau(p)-\tau(q) \qquad (p,q\in H_G(a,b)).
\end{aligned}
\]
The first line needs the metric, trajectories, and ideal-clock interpretation. The last line then uses `Walk.tally_append` and `Walk.tally_reverse`. The signed loop lives in `Walk`, **not** in \(H_G\).

**New proposal:** the typed restriction to calibrated forward edges and its map into the existing signed comparison. **Not new:** proper time in special relativity, path addition, or sign reversal. The moving-clock rate is a physical input; see Einstein, [*Zur Elektrodynamik bewegter Körper* (1905), §4](https://doi.org/10.1002/andp.19053221004).

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Choice or dependence; contribution | Evidence | Role |
|---|---|---|---|
| Metric, future direction, clock law | **CHOSEN:** a scoped \(1+1\) inertial chart, \(c=1\), \(d\tau^2=dt^2-dx^2\), \(dt>0\) on nonempty legs. An ideal clock records the positive proper increment. The chart is not a starting term for occurring distinction. | ASSUMED | PHYSICAL BENCHMARK |
| Histories and matches | **CHOSEN:** departure \(A=(0,0)\), turn \(B=(5,3)\), reunion \(C=(10,0)\), with coordinates ordered \((t,x)\). Each edge is straight; the turn is a corner with no dwell. Both histories start at \(A\) and finish at \(C\). | ASSUMED | PHYSICAL BENCHMARK |
| Unit, scale, origins | **CHOSEN:** one common physical time unit and a positive integer \(D\) for encoding; \(\epsilon=1/(5D)\) in that unit. A leg is one undecomposed instance at the selected resolution; its *number of ticks* comes from calibration. For instrument readings \(r_i=b_i+s_i\tau_i\), origins \(b_i\) cancel in increments; positive scales \(s_i\) must be supplied to convert the increments. | ASSUMED | PHYSICAL BENCHMARK |
| `Rate`, edge size \(k\), `Terms` | **CHOSEN:** represent a leg by \((\Delta t,\Delta x)=\epsilon k(5,d)\), \(k>0\). **FORCED_FROM(metric, future direction, \(d\)):** positive \(h\) satisfying \(h^2+d^2=25\), when it exists in the tick encoding. The graph weight is \(hk\), not a freely fitted integer. | PROVED on these terms | PHYSICAL BENCHMARK |
| Forward history, inclusion, ordered comparison | **CHOSEN:** the forward subtype, common ends and numerator order. **FORCED_FROM(edge calibration, `Walk.tally_append`, `Walk.tally_reverse`):** the three equations in §2. | PROVED on paper | STRUCTURAL RESULT |
| Boundary, phase, weighting | An endpoint term \(b(v)-b(u)\) is **CHOSEN** only for the counterexample below. It is not a constant clock origin. No phase or probability weighting law is used. | CHECKED in the construction | STRUCTURAL RESULT |
| Link to actual clocks or experienced duration | **OWED:** instrument fidelity for a measured trip; a separate identification for any claim about how long an act felt or how it was present. | ASSUMED only for the ideal clock; phenomenal link NOT_PROVED | PHYSICAL BENCHMARK / BRIDGE CLAIM, respectively |

**Subdivision statement.** Split an edge of size \(i+j\) at the point reached after size \(i\), using the same velocity on both pieces. The displacements add, and the duration in ticks is \(h(i+j)=hi+hj\). This replaces one edge by two in a refined graph; it does not assert equality of the walk syntax. For any finite rational subdivision of the control, choose a common \(D\) for the coordinate durations before constructing the two walks. Increasing \(D\) by a factor multiplies every tick count by that factor and divides \(\epsilon\) by it. No rounding, and no discreteness of physical time, is required.

## 4. Proof or counterexample

**Worked control — PROVED on paper · PHYSICAL BENCHMARK.**

| Physical edge | \((\Delta t,\Delta x)\) | Positive proper increment | Graph ticks at \(D=1\) |
|---|---:|---:|---:|
| Reference \(A\to C\) | \((10,0)\) | \(10\) | \(50\) |
| Outward \(A\to B\) | \((5,3)\) | \(\sqrt{25-9}=4\) | \(20\) |
| Homeward \(B\to C\) | \((5,-3)\) | \(\sqrt{25-9}=4\) | \(20\) |

For example, splitting the outward coordinate duration as \(2+3\) gives proper increments \(8/5+12/5=4\). The homeward edge reverses **spatial velocity**, not time orientation: it ends at \(C\), whereas the formal reverse of \(A\to B\) ends at \(A\). Their tallies are \(+20\) and \(-20\) ticks respectively.

On the forward subtype, every summand is nonnegative. Joining histories preserves that subtype, and `Walk.tally_append` gives additivity. The reference-first comparison loop tallies \(50-(20+20)=10\) ticks, or **+2 proper units**. Swapping the histories gives **−2**, without changing either clock’s elapsed time.

**Strongest specific objection — REFUTED · PHYSICAL BENCHMARK:** “Positive additive weights with the right reunion readings suffice for calibration.” Add the endpoint term \(b(v)-b(u)\), where \(b(t,x)=x/3\) in the chosen units. The three physical edge values in table order become **10, 5, 3**. They stay positive, add under subdivision, and give the same reunion readings **10 and 8** and the same signed difference **2**. Yet the moving edges fail the metric test: neither \(5^2\) nor \(3^2\) equals \(5^2-3^2=16\). This is why the interface checks each rate, not just the loop.

**Lean 4.33 candidate proof text — NOT RUN.** The only import is the supplied core-only repository walk module. `Rate.metric` is a field to be discharged for each rate; the three concrete rates supply its proof. Tick arithmetic below is integral; division by the shared \(5D\) interprets it in physical units.

```lean
import Reasoning.WalkHolonomy

set_option autoImplicit false
namespace T03
open OmegaCodex.Reasoning.WalkHolonomy

structure Rate where
  dx5 : Int
  tau5 : Nat
  positive : 0 < tau5
  metric : (tau5 : Int) * (tau5 : Int) + dx5 * dx5 = 25

def restRate : Rate := ⟨0, 5, by decide, by decide⟩
def outRate  : Rate := ⟨3, 4, by decide, by decide⟩
def homeRate : Rate := ⟨-3, 4, by decide, by decide⟩

def ticks (r : Rate) (k : Nat) : Nat := r.tau5 * k

theorem subdivide (r : Rate) (i j : Nat) :
    ticks r (i + j) = ticks r i + ticks r j :=
  Nat.mul_add r.tau5 i j

structure Terms (n m : Nat) where
  D : Nat
  Dpos : 0 < D
  src : Fin m → Fin n
  dst : Fin m → Fin n
  t : Fin n → Int
  x : Fin n → Int
  rate : Fin m → Rate
  k : Fin m → Nat
  kpos : ∀ e, 0 < k e
  timeFit : ∀ e, t (dst e) - t (src e) = 5 * (k e : Int)
  spaceFit : ∀ e, x (dst e) - x (src e) = (rate e).dx5 * (k e : Int)

variable {n m : Nat}

def Terms.graph (T : Terms n m) : Graph n m where
  src := T.src
  tgt := T.dst
  w := fun e => Int.ofNat (ticks (T.rate e) (T.k e))

def OnlyFwd {G : Graph n m} : {a b : Fin n} → Walk G a b → Prop
  | _, _, .nil _   => True
  | _, _, .fwd _ p => OnlyFwd p
  | _, _, .bwd _ _ => False

abbrev History (T : Terms n m) (a b : Fin n) :=
  {p : Walk T.graph a b // OnlyFwd p}

theorem fwd_nonneg (T : Terms n m) {a b : Fin n} (p : Walk T.graph a b) :
    OnlyFwd p → 0 ≤ Walk.tally p := by
  induction p with
  | nil v => intro _; exact Int.le_refl 0
  | fwd e p ih =>
      intro h
      have ht : 0 ≤ Walk.tally p := ih h
      change 0 ≤ Int.ofNat (ticks (T.rate e) (T.k e)) + Walk.tally p
      omega
  | bwd e p ih => intro h; exact False.elim h

def elapsed (T : Terms n m) {a b : Fin n} (p : History T a b) :
    {z : Int // 0 ≤ z} :=
  ⟨Walk.tally p.1, fwd_nonneg T p.1 p.2⟩

theorem fwd_append {G : Graph n m} {a b : Fin n} (p : Walk G a b) :
    ∀ {c : Fin n} (q : Walk G b c),
      OnlyFwd p → OnlyFwd q → OnlyFwd (Walk.append p q) := by
  induction p with
  | nil v => intro c q _ hq; exact hq
  | fwd e p ih => intro c q hp hq; exact ih q hp hq
  | bwd e p ih => intro c q hp _; exact False.elim hp

def join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) : History T a c :=
  ⟨Walk.append p.1 q.1, fwd_append p.1 q.1 p.2 q.2⟩

theorem elapsed_join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) :
    (elapsed T (join T p q)).1 = (elapsed T p).1 + (elapsed T q).1 :=
  Walk.tally_append p.1 q.1

def loopWalk (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk T.graph a a :=
  Walk.append p.1 (Walk.reverse q.1)

theorem comparison_ticks (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk.tally (loopWalk T p q) = (elapsed T p).1 - (elapsed T q).1 := by
  change Walk.tally (Walk.append p.1 (Walk.reverse q.1)) =
    Walk.tally p.1 - Walk.tally q.1
  rw [Walk.tally_append, Walk.tally_reverse] <;> omega

-- t and x below are numerators in units of 1/5.
def demo : Terms 3 3 where
  D := 1
  Dpos := by decide
  src := reunion.src
  dst := reunion.tgt
  t := fun v => if v.val = 0 then 0 else if v.val = 1 then 25 else 50
  x := fun v => if v.val = 1 then 15 else 0
  rate := fun e => if e.val = 2 then restRate else
                   if e.val = 0 then outRate else homeRate
  k := fun e => if e.val = 2 then 10 else 5
  kpos := by decide
  timeFit := by decide
  spaceFit := by decide

def refH : History demo 0 2 :=
  ⟨Walk.fwd (G := demo.graph) 2 (Walk.nil 2), True.intro⟩
def outH : History demo 0 1 :=
  ⟨Walk.fwd (G := demo.graph) 0 (Walk.nil 1), True.intro⟩
def homeH : History demo 1 2 :=
  ⟨Walk.fwd (G := demo.graph) 1 (Walk.nil 2), True.intro⟩
def tripH : History demo 0 2 := join demo outH homeH

theorem demo_values :
    (elapsed demo outH).1 = 20 ∧
    (elapsed demo homeH).1 = 20 ∧
    Walk.tally (Walk.reverse outH.1) = -20 ∧
    (elapsed demo tripH).1 = 40 ∧
    (elapsed demo refH).1 = 50 ∧
    Walk.tally (loopWalk demo refH tripH) = 10 ∧
    Walk.tally (loopWalk demo tripH refH) = -10 := by
  decide

end T03
```

## 5. Actual verification evidence

| Receipt item | Status and limit |
|---|---|
| Instructions and repository sources | **CHECKED:** supplied `AGENTS.md` and the three module excerpts at the §1 SHA. `CONTRIBUTING.md`, unexcerpted imports, and the checkout itself: **NOT_INSPECTED**. No N3 dependency. |
| Arithmetic | **CHECKED on paper:** \(4^2+(\pm3)^2=25\); \(5^2+0^2=25\); edge displacements in fifths \((50,0),(25,15),(25,-15)\); physical increments \(10,4,4\); split \(8/5+12/5\); both loop signs; endpoint-term counterexample. These are calculations, not clock observations. |
| Proof scope | **PROVED on paper:** subdivision for a fixed velocity, additivity of forward duration, and signed comparison under the stated calibration. A physical calibration from walk addition and reversal alone is **NOT_DERIVABLE_UNDER_STATED_TERMS**; §4 exhibits the ambiguity. |
| Execution | Lean elaboration, kernel check, `#print axioms`, `lake build`, Rust tests, and all shell commands: **NOT RUN**. There is no fresh dependency listing, build output, or artifact hash. The candidate is **NOT_PROVED by a kernel run in this call**; repository integration was **NOT_IMPLEMENTED in this call**. |
| Work limit | No edits, pilot, delegated calls, automatic repair, or branch operations. Spend, elapsed time, and runtime configuration: unavailable. |

## 6. Remaining interpretive obligation

**Keep the reunion contract separate.** G01’s supplied stationary GR benchmark imports a spacetime; the flat control above neither constructs that spacetime nor calibrates its lapses. For stationary readings \(\tau_i(t)=N_it+\beta_i\) and a steady path of coordinate delay \(\mathcal T\), planet reception on \([t_1,t_2]\) represents ship emission on **\([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\)**, provided the source is stationary and emitting there. The rate is \(R=N_M/N_P\); the emission-reading offset is \(\beta_M-R\beta_P-N_M\mathcal T\). These are **ASSUMED inputs; PROVED conditional map · PHYSICAL BENCHMARK**.

| Case | Planet dwell | Retarded ship interval length | Reunion elapsed: planet traveller; ship reference |
|---|---:|---:|---|
| V, \(R=175{,}320\) | 2 h | 40 Julian years = 350,640 h | \(2\,\mathrm h+T_P;\quad350{,}640\,\mathrm h+T_M\) |
| H, \(R=20\) | 2 h | 40 h | \(2\,\mathrm h+T_P;\quad40\,\mathrm h+T_M\) |

Here \(T_P,T_M\) are the respective travel contributions. Neither row treats the two hours as the complete trip. For a concrete record task, retain one light/dark distinction per ship-second on a shared slot schedule, use the binary identity codebook, and decode in slot order. An error-free bandwidth of \(R\) usable bits per **planet proper second** suffices for those slots. A lower bound for \(M\) distinct required answers at fixed decoder side information needs transcript capacity at least \(\log_2 M\) bits, including informative timing, silence, endings and other side channels, or fixing them independently of the data. Source age does not supply that bound. A copied tally answers a tally question; a collision through that report does not rule out recovery through a richer one.

**What this leaves of Jeremy’s question.** On main route **P** (**ASSUMED · PHENOMENAL STARTING TERM**), the relevant example is *her comparing the two readings, thus*—the occurring distinguishing with its particular manner of being present. It is not the attachment of a label to a clock or a previously supplied subject. Renaming the comparison creates no act; an occurring account of it can misdescribe what happened. Sitting and being Jeremy is Jeremy’s **FIRST-PERSON ANCHOR**, not evidence for a metric. Neither a missing reading nor the absence of a specified tick entails a presented absence or an absence of experience.

The serious alternative **U** gives occurring distinction priority **in the order of specification**, not earlier coordinate time. To advance, it would need a law of that distinction that constrains an independently identifiable manner of comparing, not just the sign of the clock difference (**CONJECTURE · BRIDGE CLAIM**). **D** would instead need an identification from terms without experiential starting meaning. T03 supplies neither bridge. Felt unity, participation in the earlier history, and continuity of the person are separate obligations. Jeremy’s objection to AGI and ASI as undefined absolutes is his stated position about those notions, not a theorem of this calculation or just a concern about certification. The route recommendation here is not attributed to the unattributed Track P note; assistant proposals and commentary attributed to Claude Fable 5.2 are not proof receipts.

**Stopping verdict:** the bounded physical interface meets the completion criterion on paper. General clock calibration and phenomenal identification remain **OWED**. **One bounded next action:** if separately authorized, check this single candidate against the pinned core-only import, retaining its exact source hash, build and dependency output, and the subdivision and return-versus-reverse controls before using it as a dependency.

**Executive handoff.** Jeremy, the useful test is at the turn, not just at reunion. Two positive additive assignments can agree that the clocks finish at 10 and 8 while disagreeing about whether the homeward leg took 4 or 3. The ideal-clock metric selects 4 on that leg independently of the final comparison. Once the forward legs have that calibration, Omega’s existing walk operations already do the rest: add to obtain elapsed time, then formally reverse one record to subtract it from the other. No clock runs backward. This supplies a paper calibration for the specified benchmark, not a build receipt or an account of how the reunion was present to either person.