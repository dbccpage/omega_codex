# T04_quantum_clock_readout — Quantum-clock readout

## Summary

**Question.** What does a two-path experiment actually read when the internal clock accumulates phase?

**Recorded result.** Changing preparation or the energy gap changes the overlap and port visibility. A phase-bearing energy eigenstate can retain full visibility.

**Review.** The four case-H controls distinguish phases, record overlap and visibility. Their interpretation depends on the prepared state and readout. The derivation is on paper.

Manifest position 15 of 21. Model `gpt-6.2-astra`, effort `xhigh`, response `resp_08672d244c1db217016aff669d111087d29f8acb8d8f11af6f`. The submitted prompt is 216220 UTF-8 bytes and the public reply is 20284 UTF-8 bytes.

| Original | SHA-256 |
| --- | --- |
| [Request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_request.json) | `41b444485473b0631843c77916cbf495f84b8a802975ecbca1db1183ac5622a4` |
| [Response envelope](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_response.json) | `0cc0405bae0faf7970b85ec307899149a1a0c7eb856c43492c8f959c326fcad1` |
| [Public output](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_output.md) | `fa9618f7ccd0afb5dc5257c6e2d3c44cd24e8f7ea120dac012b04add8e733ea9` |

## Submitted prompt

<details>
<summary>Read the complete prompt and supplied context</summary>

~~~~text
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
# TASK CONTEXT & MANDATORY RETURN CONTRACT (T04_quantum_clock_readout)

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
# ASSIGNED TARGET (T04_quantum_clock_readout)

4. A quantum-clock readout theorem connecting duration, phase, and records
Central question: What measurement distinguishes the two calibrated histories?
Supply a quantum state, internal Hamiltonian, unitary evolution, and Born readout explicitly:
\[ U(\tau)=e^{-iH\tau/\hbar}, \qquad \gamma= \operatorname{Tr}\!\left( \rho U(\tau_1)^\dagger U(\tau_2) \right). \]For balanced paths:
\[ P_\pm = \frac12 \left[ 1\pm\operatorname{Re}(e^{i\phi}\gamma) \right]. \]For pure path-conditioned clock/record states, visibility is the magnitude of their overlap. A balanced two-level clock provides the benchmark
\[ V= \left| \cos\!\left( \frac{\Delta E\,\Delta\tau}{2\hbar} \right) \right|. \]Proper-time-dependent clock distinguishability and interference visibility are established research subjects. The project’s contribution would be the checked connection among its duration, phase, and record interfaces. [arxiv.org](https://arxiv.org/abs/1105.4531?utm_source=chatgpt.com)
Completion criterion: An exact finite model with identical-record, orthogonal-record, intermediate-overlap, and energy-eigenstate controls.
The energy-eigenstate control matters: it can accumulate phase while retaining unit visibility. An abstract phase label is therefore insufficient to establish a readable clock.
Stop condition: Do not infer quantum visibility from a classical bit count. First specify the state and readout that make the path information accessible.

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

### `experiments/gerunds_reunion_astra/reunion_problem_working_note_v01.md`
````markdown
# The Reunion Problem

**Working note v0.1 · 18 November 2026 · For Jeremy's review**

An Interstellar-inspired thought experiment about returning, retaining, comparing, identity, and presence.

This note preserves Jeremy's four-object story, refines its physical terms, and assesses the later supplied commentary, including Claude Fable 5.2's proposed record ladder. It is a research example for the Calculus of Gerunds review. It does not dispatch a campaign, modify the running Neon programme, or establish a new physical or phenomenal theorem.

## Notes

Jeremy, **Claude’s orbit correction is useful and substantially right under its stated assumptions. His proposed particle ladder and the claim that the record result would be new need revision.** I checked the named Codex sources: you already have the general recovery and retention results, including an example that distinguishes a count from an ordered binary record. That gives us existing mathematics to use immediately. [Source: SideRecordMinimum](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/SideRecordMinimum.lean)

I’ve written your story down, incorporated the useful parts of both responses, and kept the unsettled claims explicit:

**reunion_problem_working_note_v01.md[reunion_problem_working_note_v01.md](sandbox:/workspace/scratch/1ad23240cff2/reunion_problem_working_note_v01.md)** · [Open the saved document](https://chatgpt.com/library?file_id=libfile_2fbdae4ba3888191a9ed63295fdfefef&account_id=personal)

The document includes the story, the physics refinements, the particle versions, the source audit, and a proposed worked-example addendum for our existing prompts.

## 1. The story I would preserve

### The Reunion: “Where was he?”

Borrow the setting of *Interstellar*, and make our own small world.

Keep four large objects: Ship 1, Ship 2, planet P, and black hole B. The people, watches, plant, journals, and exchanged signals belong to the ships and their activities in this simplified account.

**Configuration 1: together.**

The ships begin together. They are alike for the initial comparisons we want to make. The woman will travel in Ship 2; the man will remain aboard Ship 1.

The planet is a distance D1 from the ships. The planet is a distance D2 from the black hole.

Before separating, they compare their matching watches.

**Configuration 2: apart.**

Ship 2 goes down to the planet. Ship 1 remains above. In our simplified diagram, their separation is now D1, while the planet’s distance D2 from the black hole has not changed.

The woman can still receive light from Ship 1. The ship has not disappeared into another place.

She makes her visit and returns.

**Configuration 3: together again.**

The ships reunite. The arrangement of ships, planet, and black hole matches the arrangement with which we began.

Then she sees the man and screams.

He looks forty years older.

They compare watches. For this first refined version, her watch records two hours between departure and reunion. His records forty years.

Other records agree with his watch under the rules of the story. The plant has forty additional rings, with one ring corresponding to each year counted aboard the ship. His journal contains the pages he wrote for what he counted as days. His body has changed.

She asks:

> “But I could see your ship. You were right there. Where were you for those forty years?”

He answers:

> “I was here.”

That identifies a location. There are still other questions to examine.

The arrangement returned. The records did not return to their initial condition.

They compare his DNA and obtain the matching result stipulated in the story. They identify him as the man who stayed aboard Ship 1.

But what does that identification establish? What do we mean by calling him the same person? Which distinctions support continuity? What has changed? What can she receive by reading his journal, and what further claim would be involved in saying that she receives his lived passage?

Now replace the human travellers with electrons, or with photons.

Specify what replaces the watches, what can retain a distinction, and what is compared when the systems are brought together again.

**Which parts of the problem survive that replacement—and what would connect any of those descriptions with occurring and being present?**

---

There are two explicit editorial choices in that draft.

First, I interpreted “identical” as **initially alike for the chosen comparisons and together**, while retaining two named ships. Second, I provisionally made the two hours cover the entire departure-to-reunion interval. Your original version says two hours on the planet; if we retain that meaning, the travel intervals must be accounted for separately.

The important structural statement is:

\[
C_3^{\text{arrangement}}=C_1^{\text{arrangement}},
\]

while the retained records differ.

That preserves your returning configuration without claiming that the entire state—including the older man and changed watches—is identical.

## 2. What I would retain from the physics discussion

The direct physical answer to “Where was he?” is that he remained aboard Ship 1. Relativity compares the elapsed readings along the two routes between departure and reunion. It does not require an additional location where the forty years were stored. The reunion comparison also does not require a universal distant “now.” [web.physics.ucsb.edu](https://web.physics.ucsb.edu/~marolf/MasterNotes.pdf?utm_source=chatgpt.com)

That answers a definite question. It does not settle every question you are asking about continuity, participation, or the manner of being there.

### Claude’s orbit correction needs its scope attached

The Schwarzschild formula quoted in the preceding response describes clocks held static at specified radii. A freely orbiting planet requires the orbital motion to be included.

For **stable circular timelike geodesics around a nonrotating black hole**, compared with a static clock effectively at infinity, the limiting rate factor at the innermost stable circular orbit is \(\sqrt2\). That supports Claude’s approximately 1.4 figure for that particular comparison. It is not a universal bound for every trajectory around a nonrotating black hole. [damtp.cam.ac.uk](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html?utm_source=chatgpt.com)

The enormous ratio in your story therefore remains a stipulated target until the geometry, motions, transfer legs, and clock comparisons are specified. A rotating-hole realization would be a separate modeling step.

We do not need to settle the film’s exact spin parameter to preserve your question.

### The telescope must obey the same physics

“She could see the ship” can stay. “She watched everything aboard it proceed at an ordinary rate” cannot be silently added.

In a stationary comparison, clock-rate differences appear in the timing of received signals. For the appropriate deeper-potential receiver, signals from the faster-clock region arrive more rapidly per receiver-clock second. The full video during an orbiting, departing, and returning journey requires the actual signal paths; the final clock ratio alone does not determine it. [download.itp3.uni-stuttgart.de](https://download.itp3.uni-stuttgart.de/scripts/RT_PUB.pdf?utm_source=chatgpt.com)

So visibility does not remove the clock discrepancy. It creates another comparison the model must get right.

### The photon round-trip statement needs correction

The earlier supplied text says a photon that goes down into the gravitational well and climbs back out is redshifted relative to a reference photon. **That is not generally true.**

In an ideal static arrangement, with the emitter and receiver at the same location and a stationary reflector preserving frequency in its local frame, the downward and upward gravitational frequency shifts cancel. A travel delay or relative phase difference can remain. Moving reflectors, changing fields, or energy-changing interactions give different conditions. This cancellation follows from the static frequency-comparison relation. [damtp.cam.ac.uk](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html?utm_source=chatgpt.com)

That distinction matters for the proposed calculus: **frequency, phase, elapsed clock reading, and retained record are different readouts.**

## 3. What the Codex actually establishes

Claude correctly identified the relevant area of the programme. The exact statements are narrower than some of his wording suggests.

I inspected these sources at `40baab7b09c37182eba90b447afddadae48c2daa`; I did not run a new proof build.

### DER-13003 does not yet establish the physical forty-year/two-hour comparison

Its reunion example supplies a common integer tally:

- One path has tally \(1+1=2\).
- Another has tally \(40\).
- `reunion_scream` proves \(40-2=38\).

The source expressly leaves the interpretation as years, the twin comparison’s sign, and a gravitational rate law open. It also says that reversing a formal walk subtracts its tally and **is not the physical return journey**. [Sources: DER-13002/13003 note](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/derivations/12_reasoning/der_13002_report_descent.md), [WalkHolonomy](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/Reasoning/WalkHolonomy.lean)

That is a useful abstract comparison. It is not yet mixed-unit elapsed-time arithmetic.

Using Julian years for the conversion:

\[
40\text{ years}=350{,}640\text{ hours},
\]

so the elapsed difference in your numerical example is

\[
350{,}640-2=350{,}638\text{ hours},
\]

and the ratio is \(175{,}320\).

The distinction between the abstract tally and its physical calibration is exactly the work named by OWE-11003.

### DER-13004 already blocks the overly strong report claim

It rejects this inference:

> This report loses a distinction, therefore every report must lose it.

The copied-tally example supports recovery of specified tallies when those tallies are faithfully copied. It does not establish that a person’s complete history or experience has been copied. It also does not establish that every richer report must fail. [Source: DER-13004](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/derivations/12_reasoning/der_13004_report_closure.md)

Consequently, Claude’s proposed sentence—

> “The count passes through a report, but the record does not”

—needs to become:

> **The specified count report may fail to preserve the specified record distinction. A richer report may preserve it.**

That is a mathematical statement we can test without prejudging every possible report.

### S4 does not, by itself, price experience

The ledger identifies `S4_retention_state_bit` as a supplied host term. Its final `OPEN` entry is the term’s retirement fate, not a statement that every theorem using it is unproved. [Source: terms ledger](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/terms_ledger.md)

A retention term can support a defined memory task. It does not automatically establish a cost per lived second or the first mathematical cost of phenomenal presence.

The registry separately identifies:

- **OWE-11003:** the elapsed-time interpretation, calibration, sign, and rate law.
- **OWE-11004:** a phenomenal interpretation of a tally or predicate. [Source: owed registry](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/next_owed.md)

Those are outstanding connections in the inspected work. They are not impossibility theorems.

## 4. Replace the particle ladder with explicit experiments

The proposed ladder—

> photon: no tally → electron: tally but no record → muon: count → person: record

—does not hold as a general classification.

What is retained depends on the system’s preparation, interactions, and allowed readout.

| Case | A defensible statement | What needs correction |
|---|---|---|
| **Photon** | An ideal vacuum ray is null and does not supply a timelike wristwatch. | “No tally at all” is too broad: prepared polarization and relative optical phase can carry distinctions. |
| **Electron** | A specified coherent experiment can make relative phase observable. | “Phase but no record” needs a definition of record. Relative phase can be a retained distinction. |
| **Muon population** | Survival or decay statistics can constrain elapsed proper time under a calibrated model. | The count is statistical and coarse; the detector and its retention must be included. |
| **Person with journal, plant, watches, and memory** | Several records can be compared. | Those records are selected and partial. Their agreement alone does not define phenomenal continuity. |

The photon correction is especially direct: photon polarization is a standard two-state quantum system. Absence of a timelike proper-time clock does not imply absence of any information-bearing distinction. [feynmanlectures.caltech.edu](https://www.feynmanlectures.caltech.edu/III_11.html?utm_source=chatgpt.com)

Muon lifetime dilation is experimentally established, but a population comparison provides statistical evidence under its preparation and decay model. It does not recover a unique sequence of events for each particle. [cds.cern.ch](https://cds.cern.ch/record/878581?utm_source=chatgpt.com)

### Two electrons and one electron in two alternatives are different protocols

Two independently prepared electrons do not automatically arrive with two independently readable phase clocks.

An overall phase has no effect on the density operator:

\[
(e^{i\theta}|\psi\rangle)
(e^{-i\theta}\langle\psi|)
=
|\psi\rangle\langle\psi|.
\]

A coherent relative phase can affect recombination. For example,

\[
|\psi\rangle=
\frac{|1\rangle+e^{i\phi}|2\rangle}{\sqrt2}
\]

can produce different output statistics as \(\phi\) changes. That is a relationship between alternatives in a specified preparation and measurement. [feynmanlectures.caltech.edu](https://www.feynmanlectures.caltech.edu/III_01.html?utm_source=chatgpt.com)

It is also a phase modulo \(2\pi\), rather than an automatically available unbounded count. A duration estimate requires a known evolution law, calibration, and enough information to distinguish repeated cycles.

Relativistic quantum-clock interferometry provides a relevant comparison because it explicitly connects clock evolution, path alternatives, and recombination measurements. Its apparatus and interaction terms matter. [elib.dlr.de](https://elib.dlr.de/134739/1/PhysRevX.10.021014.pdf?utm_source=chatgpt.com)

This is why your particle version is worth keeping. It forces us to specify **what replaces the watch, what is retained, and what “reunion” means**.

## 5. The record question is useful—and you already have its core result

Here is a very small version of Claude’s proposed distinction.

Consider the three ordered records

\[
001,\qquad010,\qquad100.
\]

Each has the same count: one occurrence of \(1\).

If I transmit only that count, you cannot reconstruct which ordered record I had. If I transmit enough additional information, you can.

There are three possibilities left after receiving the count. A fixed-length binary side message therefore needs at least two bits to distinguish all three. If the only requested answer is the count, it needs no additional bits.

**Your `SideRecordMinimum.lean` already contains this kind of example.** Its ordered three-bit domain, count summary, maximum fibre size of three, and two-bit side-record requirement are explicitly represented. The shared decoding table is treated as available and its cost is excluded. [Source: SideRecordMinimum](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/SideRecordMinimum.lean)

The general recovery machinery also already exists in `ReportDescent`: a target can be recovered precisely when it is constant over records that the available report identifies; adding retained information can separate the required answers. [Source: ReportDescent](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/Reasoning/ReportDescent.lean)

This changes the proposed next task. We should ask **which particular distinctions the reunion account requires us to preserve**, then apply the existing results.

### Transmission time requires another term

Suppose a protocol actually transmits \(L\) binary symbols through a channel whose usable rate is bounded by \(B>0\) symbols per unit of the receiver’s clock. Then its transmission interval satisfies

\[
T_{\text{receive}}\ge \frac{L}{B},
\]

before latency or other overhead.

That is a conditional channel bound. It does not imply that receiving a forty-year journal takes forty years.

The message may be compressible. The receiver may already possess relevant information. The channel may carry data much faster than it was generated. The length of a record also depends on what was recorded.

We therefore need to distinguish:

- Keeping a record.
- Transmitting its encoding.
- Recovering its contents.
- Reading and interpreting it.
- Undergoing an occurrence with some related qualitative manner.

A lower bound on the first few operations does not establish an identity between them and the last.

That is a useful place for the gerunds to do work: each operation has a stated input, result, preservation condition, and interpretation.

## 6. Preserve the lived question without deciding it through the story

The emotional response you supplied identifies something that belongs in the inquiry: the manner of his being there and the manner of her reunion.

But I would keep several of its additions as possible narrative choices.

Your original story gives us her scream, his changed appearance, and the records. It does not yet establish that he spent forty years lonely, that they were spouses, that their relationship was destroyed, or that the entire passage was experienced continuously in one way.

Those could become part of the story. They should not become consequences of the clock equation.

The presence question also applies if he spent the interval contentedly studying, gardening, sleeping, or enjoying ordinary days. It applies to the quiet act of reading a journal entry. **The inquiry should reach the ordinary manner of occurring as well as the dramatic reunion.**

Likewise, I would refine “incommensurable lived durations.” The proper-time readings are quantitatively comparable—we just calculated their ratio. What requires further articulation is the relationship between those readings, retained memories, participation, and particular experienced character.

### “The same person” remains a question with several possible criteria

For the story, we can stipulate that the returning woman meets the man who remained aboard Ship 1. A matching DNA readout is one comparison.

That does not make DNA a complete definition of:

- Numerical identity.
- Bodily continuity.
- Psychological continuity.
- A continuing participant in a relationship.
- The felt manner of being that person.

We should specify which sense our mathematics is addressing rather than letting one matching readout settle all five.

### The particle substitution should not pre-decide presence

The ordinary particle calculations we have discussed do not supply a theory of waiting, grief, or phenomenal presence. That omission does not establish that particles have experience. It also does not constitute a general proof that no experiential interpretation could ever be given.

For our programme, the appropriate statement is:

> **The specified physical model accounts for these comparisons. An interpretation connecting its terms with occurring or phenomenal presence must be stated and assessed separately.**

That keeps the target open without awarding it to a phase, a memory bit, or a successful calculation.

The “two ledgers” language can help distinguish questions. I would avoid allowing it to quietly become a settled ontology of a complete physical account plus an inaccessible inner remainder. Your naming-as-occurring proposal is asking us to investigate the construction of those distinctions themselves.

## 7. How this advances the prompt plan

I recommend using **The Reunion Problem as P02’s principal worked example**, with its failures and controls carried into P03. The document contains a proposed seven-part addendum for our review.

The central assignment becomes:

> **State what returns, what differs, what is retained, what can be faithfully reported, and what licenses the identity claim. Reuse the existing recovery and retention theorems. Then state exactly what the candidate contributes about the occurring act and its particular manner.**

That produces a practical division of work:

| Question | Existing resource or next obligation |
|---|---|
| Why does equal arrangement not guarantee equal records? | Existing report-descent results |
| What extra retained distinction permits a chosen answer? | Existing memory and side-record bounds |
| How does a tally become a physically calibrated elapsed reading? | A specified physical correspondence; OWE-11003 |
| How do quantum alternatives and retained records affect a later comparison? | A specified preparation and measurement model |
| What makes the indicated occurrence present in a particular manner? | The candidate’s explicit starting meaning, rule, or bridge; OWE-11004 remains relevant |

The question that most needs our attention is now more concrete:

**When he says “I was here,” what must our account articulate beyond his location, the accumulated readings, and the recoverable contents of his journal—and how does naming, retaining, reading, or participating contribute to that account?**

That is a question the reunion story can keep in front of Codex throughout the first batch.

## 1. The story to tell

### “Where was he?”

Borrow the setting of Interstellar, and make our own small world.

Keep four large objects: Ship 1, Ship 2, a planet P, and a black hole B. The people, watches, plant, journals, and exchanged signals belong to the ships and their activities in this simplified account.

We will describe three configurations.

**Configuration 1: together.**

The two ships begin together. They are alike for the initial comparisons we are making. A woman will take Ship 2 down to the planet. A man will remain aboard Ship 1.

The planet is a distance D1 from the ships. The planet is a distance D2 from the black hole.

Before separating, the man and woman compare their matching watches. They agree on the initial readings.

**Configuration 2: apart.**

Ship 2 goes to the planet. Ship 1 remains above. In the simplified diagram, their separation is now D1, and the planet's distance D2 from the black hole has not changed.

The woman can still receive light from Ship 1. Its separation does not, by itself, hide the ship from her.

She makes her visit and returns.

**Configuration 3: together again.**

Ship 2 rejoins Ship 1. With respect to the arrangement we have been recording, the ships, planet, and black hole are back where they were.

Then the woman sees the man and screams.

He looks forty years older.

They compare watches. In the first refined version of this thought experiment, her watch records two hours between their departure comparison and their reunion comparison. His records forty years.

Other records agree with his watch under the rules of the story. The plant has added forty rings, with one ring stipulated to correspond to each year counted aboard the ship. His journal contains a page for each day he counted. His body has changed. He can describe things he did and entries he wrote.

She asks:

> “But I could see your ship. You were right there. Where were you for those forty years?”

He answers:

> “I was here.”

That identifies a location. It leaves several different questions to examine.

The arrangement returned. The records did not return to their initial condition.

They compare his DNA and obtain the matching result stipulated in the story. Together with the stipulated continuity of the character, they identify him as the man who stayed aboard Ship 1.

But what are we claiming when we call him the same person?

Which differences have been retained? Which comparisons support continuity? What does reading his journal give her, and what additional claim would be involved in saying that it gives her his lived passage?

His forty years need not have been one particular kind of life. The story has not yet specified loneliness, satisfaction, boredom, love, sleep, grief, or discovery. Her scream is part of the story. The rest of their relationship remains to be written.

The question includes all those possible manners of being there. It does not depend on making the passage tragic.

Now make another version.

Replace the human travellers with electrons, or with photons. Specify what replaces the watches, what can retain a distinction, and what is compared at reunion.

Which parts of the original problem survive? Which require a different experiment? What would connect any of these descriptions with the occurring and manner of being present?

### Editorial choices in this first draft

Jeremy originally described two hours on the planet. For a clean watch comparison, the story above provisionally makes two hours the whole separation-to-reunion interval. If two hours means only the surface stay, the descent and ascent must be included separately.

“Identical ships” is interpreted as alike for the selected comparisons and initially together. It does not identify two named ships as one numerical object. We still need to say exactly what the configuration report preserves.

The forty-year/two-hour result is stipulated at this stage. The distance labels alone do not derive it or verify the feasibility of the complete trajectory and signal arrangement.

This is Jeremy's thought experiment, not a reconstruction of the film's exact plot, characters, or numerical choices.

## 2. What returns, and what differs?

| Configuration | Arrangement recorded | Additional comparisons |
|---|---|---|
| C1 | Ships together; planet separated by D1; planet–black-hole distance D2 | Watches compared at departure |
| C2 | Ship 2 at the planet; Ship 1 separated from it; D2 unchanged in the sketch | Local processes, retained records, and possible signal exchange |
| C3 | The selected arrangement matches C1 | Watches, plant, journal, bodily appearance, and identity-related checks differ or are compared |

The precise relation is

\[
C_3^{\mathrm{arrangement}}=C_1^{\mathrm{arrangement}},
\]

while the retained records need not agree with their starting values.

This is not an assertion that every physical or experiential feature is identical at C1 and C3. It is also not a claim that the reunion is the departure event or that a traveller followed a closed timelike curve.

A statement of “the same” must say what comparison it uses. Spatial arrangement, a watch reading, a genetic readout, a record, a continuing participant, and a particular manner of being are different targets.

The records can support particular inferences under stated calibration and reliability terms. They do not automatically provide an exhaustive inventory of every event in a complete history.

The people are supplied as characters in this illustration. A foundational account that claims to construct participant identity must explain that construction; the story's labels cannot serve as its proof.

## 3. What the physical benchmark supplies

In the relativistic benchmark, clocks separate and reunite along different paths. Ideal elapsed readings are proper-time integrals. For the metric convention (-+++),

\[
\Delta\tau_i=
\frac{1}{c}\int_{\gamma_i}
\sqrt{-g_{\mu\nu}\,dx^\mu dx^\nu}.
\]

The comparison at reunion is local. It does not require agreement on a universal distant “now.” “He remained aboard Ship 1” is a sufficient spatial answer; the model does not require another location in which the extra years were stored. [Marolf, sections 4.1.2–4.2](https://web.physics.ucsb.edu/~marolf/MasterNotes.pdf)

Using this benchmark does not silently make its complete worldlines the starting ontology of the proposed calculus. The separate foundational question is what terms and comparisons support such an account.

### Hovering and orbiting are different models

Claude's Schwarzschild correction is useful, with a precise scope.

Let \(r_s=2GM/c^2\). For static clocks,

\[
\frac{d\tau_M}{d\tau_P}
=
\sqrt{\frac{1-r_s/r_M}{1-r_s/r_P}}.
\]

If M is effectively at infinity, the ratio \(R=175{,}320\) requires

\[
\frac{r_P-r_s}{r_s}=\frac{1}{R^2-1}
\approx3.2534\times10^{-11}.
\]

This is a fractional Schwarzschild coordinate-radius excess. It is not proper radial distance, and the lower clock is held static rather than freely orbiting.

For a circular timelike geodesic, the metric and circular-orbit relation give

\[
\left(\frac{d\tau}{dt}\right)^2=1-\frac{3GM}{rc^2}.
\]

Stable circular geodesics have \(r\ge6GM/c^2\), with marginal stability at the boundary. Consequently the far-static-clock ratio approaches \(\sqrt2\) at that boundary. This is not a bound for every possible Schwarzschild trajectory. [Tong, section 1.3, metric and orbit equations](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html)

A rotating-hole realization of Jeremy's enormous ratio requires its own specified geometry and motions. The exact film spin is unnecessary for this first telling. Departure and return legs also contribute to the final clock readings.

### The telescope is part of the calculation

Receiving light does not make the two clock rates equal. In a stationary comparison, signals from the faster-clock region arrive more frequently per receiver-clock second in the slower-clock region. Frequencies shift accordingly. For moving trajectories, the received signal additionally depends on the emission and reception events, motion, and propagation.

The accumulated ratio alone does not determine the full video she sees. Preserve “she can receive light from the ship”; do not silently strengthen it to “she watches its activity run at an ordinary rate throughout.”

For the ideal static case, write the lapse as N. Frequency comparison has the form \(\nu_B/\nu_A=N_A/N_B\). Hold emitter/receiver A and reflector B on static worldlines, and let reflection preserve frequency in B's local rest frame. The ideal round trip then gives

\[
\nu_A'=\nu_A\frac{N_A}{N_B}\frac{N_B}{N_A}=\nu_A.
\]

Thus a photon does not automatically retain a net redshift merely from going down and returning. A phase difference or travel delay may still be measured; changing fields, motion, or energy-changing interactions alter the conditions. [Lang, section 13.2.5](https://download.itp3.uni-stuttgart.de/scripts/RT_PUB.pdf)

### The units matter

Using a Julian year of 365.25 days solely for the arithmetic,

\[
40\ \mathrm{years}=350{,}640\ \mathrm{hours},
\]

so

\[
\frac{40\ \mathrm{years}}{2\ \mathrm{hours}}=175{,}320,
\qquad
40\ \mathrm{years}-2\ \mathrm{hours}=350{,}638\ \mathrm{hours}.
\]

Neither calculation selects a black-hole geometry. Also, a final ratio of elapsed intervals is not automatically a constant rate ratio throughout the trip.

## 4. The particle extension should specify protocols

What can be retained depends on preparation, interaction, and comparison. A species ladder alone does not specify these operations.

| Protocol | Available comparison | What remains to be specified |
|---|---|---|
| Photon with a prepared polarization or coherent alternatives | Polarization result, relative optical phase, received frequency, arrival recorded by apparatus | No timelike wristwatch along the vacuum null ray; source, routing, detectors, and signal conditions |
| Electron in a specified coherent experiment | Relative phase or another prepared internal-state readout | Coherence, forces, calibration, and a readout; an overall phase alone is unobservable |
| Prepared muon population | Survival or decay statistics | Preparation, calibrated decay law, detector record, sampling uncertainty |
| Two atoms or ions used as clocks | Comparison of internal clock states | Clock preparation, transport, control fields, and readout |
| Person with clocks, journal, plant, and memory | Multiple retained records and participant reports | Which distinctions are faithfully retained, the identity criterion, and any experiential interpretation |

A photon can carry a prepared polarization distinction; treating that degree of freedom as a two-state system is standard quantum theory. “No proper-time clock along a null ray” therefore does not mean “no retained distinction of any kind.” [Feynman, III.11, section 11–4](https://www.feynmanlectures.caltech.edu/III_11.html)

Muon lifetime dilation has been experimentally measured. An ideal independent exponential-decay model can use a population to estimate an elapsed proper interval statistically; a survivor count is not a unique reconstruction of individual histories. The numerical duration must be appropriate to the clock process, rather than transplanting the literal two-hour/forty-year interval into a muon survival experiment. [Bailey et al., primary experiment abstract](https://cds.cern.ch/record/878581)

### Two particles compared and one particle recombined are different experiments

The literal two-traveller replacement prepares two systems, transports them, and compares specified readouts.

A coherent two-path experiment prepares one quantum system in alternatives and recombines them. For the schematic state

\[
|\psi\rangle=\frac{|1\rangle+e^{i\phi}|2\rangle}{\sqrt2},
\]

a suitable recombination measurement depends on relative phase. It does not read a phase clock independently attached to each of two otherwise unrelated particles. [Feynman, III.1](https://www.feynmanlectures.caltech.edu/III_01.html)

Multiplying a whole state by \(e^{i\theta}\) leaves its density operator unchanged:

\[
(e^{i\theta}|\psi\rangle)
(e^{-i\theta}\langle\psi|)=|\psi\rangle\langle\psi|.
\]

By contrast, a relative phase changes the relation between alternatives. A phase is periodic modulo \(2\pi\). Inferring an unwrapped count or duration from it requires calibration and enough information to resolve repeated cycles.

Relativistic interferometry can contain a free massive-particle contribution \(-mc^2\int d\tau/\hbar\) to propagation phase. The actual observable must also include the preparation, forces, and recombination terms appropriate to that experiment. Spin precession needs its own specified dynamics; it is not interchangeable with a free overall mass phase. [Roura, quantum-clock interferometry](https://elib.dlr.de/134739/1/PhysRevX.10.021014.pdf)

For photons, the null interval is a geometric statement. It does not supply a photon rest-frame account of experience, nor prove that an optical experiment has no phase or signal distinction. For identical particles, preparation modes and correlations can be operational labels; arbitrary individual serial numbers are not additional observables. [Feynman, III.4](https://www.feynmanlectures.caltech.edu/III_04.html)

### A proposed retention comparison

In an ideal balanced two-path model, take orthonormal path states \(|1\rangle,|2\rangle\) and normalized record states \(|r_1\rangle,|r_2\rangle\), and let the alternatives be correlated as follows:

\[
|\Psi\rangle=
\frac{|1\rangle|r_1\rangle+
e^{i\phi}|2\rangle|r_2\rangle}{\sqrt2}.
\]

For a path-only measurement in the plus basis,

\[
P_+=\frac12\left[1+
\operatorname{Re}\!\left(e^{i\phi}\langle r_1|r_2\rangle\right)\right].
\]

This follows directly by projecting onto \((|1\rangle+|2\rangle)/\sqrt2\) and taking the squared norm of the remaining record amplitude.

Identical normalized record states retain full ideal interference; orthogonal record states remove the phase-dependent cross term from this path-only readout. This is a conditional structural calculation. It does not depend on a person consciously reading the record, and it does not identify the record with phenomenal presence. Clock-state overlaps in interferometry provide a relevant physical comparison. [Roura, section V](https://elib.dlr.de/134739/1/PhysRevX.10.021014.pdf)

## 5. What the Codex already contains

Sources were inspected at:

**dbccpage/omega_codex, 40baab7b09c37182eba90b447afddadae48c2daa.**

This was source inspection, not a fresh proof build. The pin is not evidence that Neon has finished its active programme.

### DER-13003: an abstract common-unit tally

The joint [DER-13002/13003 note](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/derivations/12_reasoning/der_13002_report_descent.md) and [WalkHolonomy.lean](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/Reasoning/WalkHolonomy.lean) distinguish several claims:

- A finite graph is supplied with integer link weights in one common comparison unit.
- The reunion fixture compares a two-link tally \(1+1=2\) with a direct tally \(40\).
- The declaration reunion_scream proves \(40-2=38\).
- The model's tally is not exact on that supplied graph.
- Separate exact participant tallies may still disagree.
- A formal reversed walk subtracts a tally. It is explicitly not the physical return journey.

Therefore the fixture is not already a derivation of forty years versus two hours. Its common-unit arithmetic must not be used as mixed-unit subtraction.

### DER-13004: recovery depends on the report

The [report-closure note](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/derivations/12_reasoning/der_13004_report_closure.md) rejects the inference from loss in a selected report to loss in every possible report.

Its copy example supports recovery of specified tallies when those tallies are faithfully copied. The [Rust source](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/code/rust/checks/checks_g03/tests/test_report_closure.rs) includes the copies sent across. This does not establish recovery of a complete life or experience, and it does not establish their universal unreportability.

### The interpretation obligations

The [owed registry](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/next_owed.md) explicitly lists:

- OWE-11003: interpreting passage tally as elapsed time, including calibration, twin sign, and rate law.
- OWE-11004: a phenomenal interpretation of a tally or predicate.

Those are named outstanding connections. They are not impossibility theorems.

### Count-versus-record recovery and storage are already formalized

[ReportDescent.lean](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/Reasoning/ReportDescent.lean) includes:

- descends_iff_fibre_constant;
- answers_iff_joint_descent;
- fibre_memory_bound;
- reunion_needs_two_states and reunion_two_states_suffice;
- bounded_memory_suffices and unbounded_repeat.

[SideRecordMinimum.lean](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/SideRecordMinimum.lean) includes exact fixed-length side-record bounds, with a shared decoding table whose cost is explicitly excluded.

It also contains the concrete ordered-three-bit example: the summary is the number of ones, a summary fibre contains three distinct records, and two additional bits are necessary and sufficient in its stated coding class. Recovering only the count needs no side bits.

This is especially relevant: the proposed count-versus-ordered-record contrast is already present even as a concrete fixture. The next task should identify a new use or remaining question.

[SequentialRetention.lean](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/lean4/WitnessedDifference/SequentialRetention.lean) further treats a retained summary combined with later information. A later report's relationship to the source is supplied, not recovered from nothing.

### S4 is a supplied term

The [terms ledger](https://github.com/dbccpage/omega_codex/blob/40baab7b09c37182eba90b447afddadae48c2daa/dag/terms_ledger.md) identifies OWE-03 as the supplier of S4_retention_state_bit, gives the supplier status SUPPLIED_HOST_TERMS, and records the term's retirement fate as OPEN. That final field is not a statement that every theorem using the term remains unproved.

That term does not by itself establish a physical cost per lived second, a channel-rate law, or a first mathematical cost of experience. The task, retained distinctions, encoding, and cost measure must be specified. A phenomenal reading remains an additional question.

## 6. A precise form of the record proposal

Use an explicitly scoped finite test domain. Do not treat it as an inventory of all possible lives.

Let \(r\) be a binary record of length \(n\), and let

\[
T(r)=\text{number of ones in }r.
\]

For example, \(T(01)=T(10)=1\), while their first symbols differ. The count alone cannot recover that order-sensitive query.

A report carrying the entire record can recover it. So the defensible conclusion is:

> This specified summary loses this specified distinction.

It is not:

> A record cannot pass through a report.

More generally, let q be the supplied summary and a the required later readout. For one summary value y, define

\[
M_y=\left|\{a(r):q(r)=y\}\right|.
\]

Assuming exact recovery on a finite domain, a fixed-length binary side message, and an unrestricted shared decoder, the worst-case side length satisfies

\[
b\ge
\left\lceil\log_2\max_y M_y\right\rceil
\]

when there is at least one required profile. Empty-domain conventions must be stated separately. This is the task already captured by the inspected side-record theorem.

### Storage, transmission, and lived duration need different terms

If we additionally assume a noiseless channel with a positive rate bound \(B>0\), capable of delivering at most B usable binary symbols per unit of the receiver's specified clock, a protocol that actually transmits b binary symbols has a transmission interval satisfying

\[
T_{\mathrm{receive}}\ge b/B,
\]

before propagation latency or other overhead.

The bound depends on the channel, coding, shared information, target query, and chosen clock. Compression may reduce the required message for structured records. A long journal need not require its author's elapsed writing duration to transmit.

Receiving the bits, interpreting the journal, remembering its contents, and undergoing a qualitatively related experience are further operations. A storage or channel bound does not equate them.

For a fixed event encoding, recording an arbitrary binary word of length n exactly needs \(2^n\) distinguishable states. Keeping only its number of ones needs \(n+1\) distinguishable outcomes. This elementary comparison prices a declared retention task; it does not measure the amount of presence.

## 7. Keep the experiential question open and concrete

The supplied “two ledgers” language can be useful as a distinction between questions. It need not be adopted as an ontological division between an already complete physical world and an inaccessible inner addition.

Three questions should remain explicit:

1. **Comparison:** Which clock, signal, count, phase, or record distinction is available?
2. **Continuity and participation:** What licenses calling this the same system or participant, and what is preserved in an interaction or report?
3. **Manner of occurring:** What, if anything, does the proposed calculus articulate about being there in this particular manner?

A matching DNA readout is one comparison in the story. It does not, by itself, define every meaning of the same person.

Likewise, the mathematical particle descriptions above do not include a theory of grief or phenomenal presence. Their omission does not prove either that particles have experience or that every possible experiential interpretation is impossible.

The story does not establish a one-to-one measure between proper-time duration and conscious duration. Sleep, retained memory, attention, and other conditions would require their own terms if that question is pursued.

A tragic reunion is one narrative possibility. The same foundational question also applies to an uneventful morning. Presence should not enter the model only through a dramatic emotion.

Under Jeremy's naming-as-occurring proposal, reading or describing the reunion can itself be an occurrence under investigation. That does not establish that every described event happened, or that reading a complete record reproduces its purported original occurrence.

## 8. Proposed use in the reviewed prompt pack

Use this as the worked case in P02 and as a set of controls for P03. P04 can address a selected physical correspondence if the candidate justifies one. This note proposes no extra worker call.

### Candidate addendum — for review, not dispatch

~~~text
Use Jeremy's Reunion Problem as one common worked example.

R1 — State what C records. Distinguish the returned arrangement from the changed retained records. Preserve the original naming-as-occurring target; the story's supplied characters do not prove a derived subject.

R2 — Treat two hours and forty years as stipulated clock readings until the geometry, motions, units, comparison events, and travel legs are supplied. Keep the telescope's signal protocol consistent with the chosen benchmark.

R3 — Reuse DER-13002/13003/13004 with their actual scope. The abstract 40−2=38 fixture is not mixed-unit elapsed-time subtraction. A formal inverse is not a physical return trip.

R4 — Separate two transported systems from one coherently recombined quantum system. State the preparation, retained distinction, and readout. Distinguish a photon null interval, optical phase, overall phase, relative phase, and an unwrapped count.

R5 — For count-versus-record recovery, name the finite domain, summary, required query, allowed side message, and cost. Reuse ReportDescent and SideRecordMinimum, including their existing binary example. Add a channel-time statement only after supplying a rate and receiving-clock model.

R6 — State the exact new claim about occurring, participation, or experiential manner. A memory bound alone is structural. If the proposal contributes a starting interpretation or an unresolved bridge instead of a new theorem, identify it honestly.

R7 — Return one worked correspondence, the strongest counterexample or scope limitation, and one bounded next question. Do not derive a universal consciousness claim, allocate identifiers, or launch another task.
~~~

## 9. A short explanation for Jeremy's wife

> Imagine two people who separate and reunite. One returns after two hours on her watch; forty years have accumulated on his. Their ships can return to the same arrangement while their bodies, watches, and records differ.
>
> Physics gives us a way to calculate such differences. I am also asking what makes a distinction an occurring act, what can be retained or shared, and what lets us call someone the same person through change.
>
> Then I replace the people with quantum systems and ask which comparisons still make sense. That helps separate the structure of a record or a phase from the further question of what it means to be present.
>
> The goal is to make those questions precise enough that the mathematics can tell us what follows, what we supplied, and what remains unexplained.

## Review outcome

The story is preserved as a common example. The orbit correction is retained with its proper scope. The photon/electron/muon/person ladder is replaced with explicit protocols. The proposed count-versus-record result is connected to existing source theorems. The experiential question remains part of the candidate's required work.

No new general-relativity realization, quantum experiment, kernel build, or phenomenal derivation was performed for this note.


````

## Supplied Repository Modules (Read-Only via `git show`)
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

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/QuadraticPathSum.lean`
````lean
import WitnessedDifference.PathSum

/-!
The sum over one middle configuration for the quadratic cost (DER-347).

General form: if `n` units make a turn and some integer `v` has `n` dividing
`2 a (2 v - 1)`, the sum over the middle configuration is the phase of
`a (2 v^2 - 2 v + 1) (x2 - x0)^2` times a sum that does not depend on the ends. Two
cases follow. For an odd number `2h + 1` of units, `v = h + 1` is the inverse of 2 and the
factor in front is the phase of `a (h + 1) (x2 - x0)^2`. For two units, `v = 0` and the
factor is the phase of the direct step. With four units and `a = 1` no such `v` exists,
and the statement fails: the size of the middle sum depends on the ends.

Supplied, not derived: the quadratic cost, the carrier in which amplitudes add (OWE-118)
and, in the general statements, an element `z` with `pow z n = one`. The carriers of the
two fixtures (three and four units) are built here as pairs of integers. No statement
says that a path is stationary, and nothing is said about a limit.
-/

-- One rewriting set is used for both components of a pair and for several identities;
-- some of its lemmas go unused in some of them.
set_option linter.unusedSimpArgs false

namespace WitnessedDifference.QuadraticPathSum

open WitnessedDifference WitnessedDifference.PathAction WitnessedDifference.PathSum

universe g

variable {A : Type g}

/-! ### A phase with an integer exponent, read modulo the turn -/

/-- `z` to the integer `k`, read modulo `n`. Meant for `pow z n = one`. -/
def iph (C : PhaseCarrier A) (z : A) (n : Nat) (k : Int) : A :=
  C.pow z (k % (n : Int)).toNat

theorem iph_add_turns (C : PhaseCarrier A) (z : A) (n : Nat) (k t : Int) :
    iph C z n (k + (n : Int) * t) = iph C z n k := by
  unfold iph
  rw [Int.add_mul_emod_self_left]

theorem iph_add (C : PhaseCarrier A) (z : A) (n : Nat) (pos : 0 < n)
    (turn : C.pow z n = C.one) (j k : Int) :
    iph C z n (j + k) = C.mul (iph C z n j) (iph C z n k) := by
  unfold iph
  have nz : (n : Int) ≠ 0 := by omega
  have hj : 0 ≤ j % (n : Int) := Int.emod_nonneg j nz
  have hk : 0 ≤ k % (n : Int) := Int.emod_nonneg k nz
  have ej : ((j % (n : Int)).toNat : Int) = j % (n : Int) := Int.toNat_of_nonneg hj
  have ek : ((k % (n : Int)).toNat : Int) = k % (n : Int) := Int.toNat_of_nonneg hk
  rw [← C.pow_add, C.pow_mod z n turn ((j % (n : Int)).toNat + (k % (n : Int)).toNat)]
  congr 1
  apply Int.ofNat.inj
  show (((j + k) % (n : Int)).toNat : Int) =
    ((((j % (n : Int)).toNat + (k % (n : Int)).toNat) % n : Nat) : Int)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz), Int.natCast_emod, Int.natCast_add, ej, ek,
    ← Int.add_emod]

/-! ### A sum over all residues does not change under a shift -/

variable (C : AmpCarrier A)

theorem sum_congr_mem {X : Type _} (xs : List X) (f h : X → A) (e : ∀ x, x ∈ xs → f x = h x) :
    sum C xs f = sum C xs h := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
      simp only [sum]
      rw [ih (fun y hy => e y (List.mem_cons_of_mem x hy)), e x List.mem_cons_self]

theorem sum_shift_one (n : Nat) (f : Nat → A) :
    sum C (List.range (n + 1)) (fun x => f ((x + 1) % (n + 1))) =
      sum C (List.range (n + 1)) f := by
  have l : sum C (List.range (n + 1)) (fun x => f ((x + 1) % (n + 1))) =
      C.add (sum C (List.range n) (fun x => f (x + 1))) (f 0) := by
    rw [List.range_succ, sum_append]
    simp only [sum]
    rw [Nat.mod_self, C.add_comm (f 0) C.zero, C.zero_add]
    congr 1
    apply sum_congr_mem
    intro x hx
    have : x < n := List.mem_range.mp hx
    rw [Nat.mod_eq_of_lt (by omega)]
  have r : sum C (List.range (n + 1)) f =
      C.add (f 0) (sum C (List.range n) (fun x => f (x + 1))) := by
    rw [List.range_succ_eq_map]
    simp only [sum]
    rw [sum_map]
  rw [l, r, C.add_comm]

/-- For `g` of period `n`, the sum of `g (x + c)` over `x < n` is the sum of `g x`. -/
theorem sum_shift (n : Nat) (g : Int → A) (per : ∀ y, g (y + (n : Int)) = g y) (c : Nat) :
    sum C (List.range n) (fun x => g ((x : Int) + (c : Int))) =
      sum C (List.range n) (fun x => g (x : Int)) := by
  induction c with
  | zero => apply sum_congr; intro x; rw [Int.natCast_zero, Int.add_zero]
  | succ c ih =>
      rw [← ih]
      cases n with
      | zero => rfl
      | succ m =>
          rw [← sum_shift_one C m (fun x => g ((x : Int) + (c : Int)))]
          apply sum_congr_mem
          intro x hx
          have hx' : x < m + 1 := List.mem_range.mp hx
          by_cases last : x = m
          · subst last
            rw [Nat.mod_self, ← per ((0 : Nat) + (c : Int))]
            congr 1
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            congr 1
            omega

theorem sum_shift_int (n : Nat) (pos : 0 < n) (g : Int → A)
    (per : ∀ y, g (y + (n : Int)) = g y) (c : Int) :
    sum C (List.range n) (fun x => g ((x : Int) + c)) =
      sum C (List.range n) (fun x => g (x : Int)) := by
  have nz : (n : Int) ≠ 0 := by omega
  have many : ∀ (t : Nat) (y : Int), g (y + (n : Int) * (t : Int)) = g y := by
    intro t
    induction t with
    | zero => intro y; rw [Int.natCast_zero, Int.mul_zero, Int.add_zero]
    | succ t ih =>
        intro y
        have e : y + (n : Int) * ((t + 1 : Nat) : Int) = (y + (n : Int) * (t : Int)) + (n : Int) := by
          rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]
        rw [e, per, ih]
  have manyInt : ∀ (t y : Int), g (y + (n : Int) * t) = g y := by
    intro t y
    cases t with
    | ofNat t => exact many t y
    | negSucc t =>
        have h := many (t + 1) (y + (n : Int) * Int.negSucc t)
        rw [← h]
        congr 1
        rw [Int.add_assoc, ← Int.mul_add]
        have z : Int.negSucc t + ((t + 1 : Nat) : Int) = 0 := by omega
        rw [z, Int.mul_zero, Int.add_zero]
  rw [← sum_shift C n g per (c % (n : Int)).toNat]
  apply sum_congr
  intro x
  rw [Int.toNat_of_nonneg (Int.emod_nonneg c nz)]
  have e : (x : Int) + c = ((x : Int) + c % (n : Int)) + (n : Int) * (c / (n : Int)) := by
    have := Int.emod_add_mul_ediv c (n : Int)
    omega
  rw [e, manyInt]

/-! ### The quadratic cost -/

theorem quad_algebra (a y x0 x2 v : Int) :
    a * (((y + (x0 + v * (x2 - x0))) - x0) * ((y + (x0 + v * (x2 - x0))) - x0)
        + (x2 - (y + (x0 + v * (x2 - x0)))) * (x2 - (y + (x0 + v * (x2 - x0)))))
      = (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0))) + a * (y * y + y * y))
        + (a * ((v + v - 1) + (v + v - 1))) * (y * (x2 - x0)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem square_period (a y n : Int) :
    a * ((y + n) * (y + n) + (y + n) * (y + n)) =
      a * (y * y + y * y) + n * (a * (y + y + n) + a * (y + y + n)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- The quadratic law in its general form. Let `n` units make a turn and let `v` be an
integer with `n` dividing `2 a (2 v - 1)` (written `a ((2v - 1) + (2v - 1)) = n t`).
Then the sum over the middle configuration `x` of the phase of
`a ((x - x0)^2 + (x2 - x)^2)` is the phase of `a (2 v^2 - 2 v + 1) (x2 - x0)^2` times a
sum that does not depend on the ends. -/
theorem quadratic_middle_sum_general (z : A) (n : Nat) (pos : 0 < n)
    (turn : C.pow z n = C.one) (a x0 x2 v t : Int)
    (hv : a * ((v + v - 1) + (v + v - 1)) = (n : Int) * t) :
    sum C (List.range n) (fun x =>
        iph C.toPhaseCarrier z n
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z n
          (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
        (sum C (List.range n) (fun y =>
          iph C.toPhaseCarrier z n (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  let m : Int := x0 + v * (x2 - x0)
  let G : Int → A := fun y =>
    iph C.toPhaseCarrier z n
      (a * (((y + m) - x0) * ((y + m) - x0) + (x2 - (y + m)) * (x2 - (y + m))))
  have Gform : ∀ y, G y =
      C.mul (iph C.toPhaseCarrier z n
          (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
        (iph C.toPhaseCarrier z n (a * (y * y + y * y))) := by
    intro y
    show iph C.toPhaseCarrier z n _ = _
    rw [quad_algebra a y x0 x2 v, hv, Int.mul_assoc, iph_add_turns,
      iph_add C.toPhaseCarrier z n pos turn]
  have Gper : ∀ y, G (y + (n : Int)) = G y := by
    intro y
    rw [Gform, Gform, square_period, iph_add_turns]
  have start : sum C (List.range n) (fun x =>
        iph C.toPhaseCarrier z n
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      sum C (List.range n) (fun x => G ((x : Int) + (-m))) := by
    apply sum_congr
    intro x
    show _ = iph C.toPhaseCarrier z n _
    have e : (x : Int) + (-m) + m = (x : Int) := by omega
    rw [e]
  rw [start, sum_shift_int C n pos G Gper (-m), mul_sum]
  apply sum_congr
  intro y
  exact Gform (y : Int)

theorem odd_constant (a h d : Int) :
    a * (((h + 1) * (h + 1) + (h + 1) * (h + 1) - ((h + 1) + (h + 1)) + 1) * (d * d)) =
      a * ((h + 1) * (d * d)) + (h + h + 1) * (a * (h * (d * d))) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- An odd number `2h + 1` of units to the turn: the factor in front is the phase of
`a (h + 1) (x2 - x0)^2`, and `h + 1` is the inverse of 2 modulo `2h + 1`. -/
theorem quadratic_middle_sum (z : A) (h : Nat)
    (turn : C.pow z (h + h + 1) = C.one) (a x0 x2 : Int) :
    sum C (List.range (h + h + 1)) (fun x =>
        iph C.toPhaseCarrier z (h + h + 1)
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z (h + h + 1) (a * (((h : Int) + 1) * ((x2 - x0) * (x2 - x0)))))
        (sum C (List.range (h + h + 1)) (fun y =>
          iph C.toPhaseCarrier z (h + h + 1) (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have cast : ((h + h + 1 : Nat) : Int) = (h : Int) + (h : Int) + 1 := by omega
  have hv : a * ((((h : Int) + 1) + ((h : Int) + 1) - 1) + (((h : Int) + 1) + ((h : Int) + 1) - 1)) =
      ((h + h + 1 : Nat) : Int) * (a + a) := by
    rw [cast]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_comm]
    omega
  have g := quadratic_middle_sum_general C z (h + h + 1) (by omega) turn a x0 x2
    ((h : Int) + 1) (a + a) hv
  rw [odd_constant a (h : Int) (x2 - x0), ← cast, iph_add_turns] at g
  exact g

/-- Two units to the turn (the sign): the factor in front is the phase of `a (x2 - x0)^2`,
the phase of the direct step. No inverse of 2 is used. -/
theorem two_units_middle_sum (z : A) (turn : C.pow z 2 = C.one) (a x0 x2 : Int) :
    sum C (List.range 2) (fun x =>
        iph C.toPhaseCarrier z 2
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      C.mul (iph C.toPhaseCarrier z 2 (a * ((x2 - x0) * (x2 - x0))))
        (sum C (List.range 2) (fun y =>
          iph C.toPhaseCarrier z 2 (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have hv : a * (((0 : Int) + 0 - 1) + ((0 : Int) + 0 - 1)) = ((2 : Nat) : Int) * (-a) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_zero, Int.mul_neg,
      Int.zero_add, Int.zero_sub]
    omega
  have g := quadratic_middle_sum_general C z 2 (by omega) turn a x0 x2 0 (-a) hv
  have e : a * (((0 : Int) * 0 + 0 * 0 - (0 + 0) + 1) * ((x2 - x0) * (x2 - x0))) =
      a * ((x2 - x0) * (x2 - x0)) := by simp
  rw [e] at g
  exact g

/-! ### Countermodel: four units to the turn, over the Gaussian integers -/

/-- The Gaussian integers `(re, im)`. -/
def gauss : AmpCarrier (Int × Int) where
  one := (1, 0)
  mul := fun p q => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
  mul_assoc := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      omega
  one_mul := by intro a; apply Prod.ext <;> simp
  mul_one := by intro a; apply Prod.ext <;> simp
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  add_assoc := by intro a b c; apply Prod.ext <;> simp [Int.add_assoc]
  add_comm := by intro a b; apply Prod.ext <;> simp [Int.add_comm]
  zero_add := by intro a; apply Prod.ext <;> simp
  mul_add := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  add_mul := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  mul_zero := by intro a; apply Prod.ext <;> simp
  zero_mul := by intro a; apply Prod.ext <;> simp

/-- `i`. -/
def gi : Int × Int := (0, 1)

theorem gi_turn : gauss.pow gi 4 = gauss.one := by decide

/-- With four units and `a = 1` the hypothesis of the general law has no solution. -/
theorem four_units_no_shift :
    ¬ ∃ v t : Int, 1 * ((v + v - 1) + (v + v - 1)) = ((4 : Nat) : Int) * t := by
  intro ⟨v, t, e⟩
  omega

/-- Period-four fixture with initial endpoint zero: the middle sum is zero for
final endpoints 0 and 2, and `4 i` for final endpoints 1 and 3. -/
theorem four_units_middle_sum :
    (∀ x2 ∈ [0, 2], sum gauss (List.range 4) (fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 0)) ∧
    (∀ x2 ∈ [1, 3], sum gauss (List.range 4) (fun x => gauss.pow gi (sq x 0 + sq x2 x)) = (0, 4)) := by
  decide

/-! ### The law is not empty: three units to the turn, over the Eisenstein integers -/

/-- The Eisenstein integers `p + q w` with `w * w = -1 - w`, as pairs `(p, q)`. -/
def eisenstein : AmpCarrier (Int × Int) where
  one := (1, 0)
  mul := fun p q => (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
  mul_assoc := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
        Int.mul_comm, Int.mul_left_comm]
      omega
  one_mul := by intro a; apply Prod.ext <;> simp
  mul_one := by intro a; apply Prod.ext <;> simp
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  add_assoc := by intro a b c; apply Prod.ext <;> simp [Int.add_assoc]
  add_comm := by intro a b; apply Prod.ext <;> simp [Int.add_comm]
  zero_add := by intro a; apply Prod.ext <;> simp
  mul_add := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  add_mul := by
    intro a b c
    apply Prod.ext <;>
    · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      omega
  mul_zero := by intro a; apply Prod.ext <;> simp
  zero_mul := by intro a; apply Prod.ext <;> simp

/-- `w`, a cube root of one. -/
def ew : Int × Int := (0, 1)

theorem ew_turn : eisenstein.pow ew (1 + 1 + 1) = eisenstein.one := by decide

/-- The factor that does not depend on the ends, at three units and `a = 1`: it is
`-1 - 2 w`, which is not zero (its norm is 3). -/
theorem three_units_factor :
    sum eisenstein (List.range 3) (fun y =>
      iph eisenstein.toPhaseCarrier ew 3 (1 * ((y : Int) * (y : Int) + (y : Int) * (y : Int)))) =
      (-1, -2) := by decide

/-- The quadratic law at three units to the turn, for all ends. -/
theorem three_units_middle_sum (x0 x2 : Int) :
    sum eisenstein (List.range 3) (fun x =>
        iph eisenstein.toPhaseCarrier ew 3
          (1 * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) =
      eisenstein.mul
        (iph eisenstein.toPhaseCarrier ew 3 (1 * ((((1 : Nat) : Int) + 1) * ((x2 - x0) * (x2 - x0)))))
        (-1, -2) := by
  have h := quadratic_middle_sum eisenstein ew 1 ew_turn 1 x0 x2
  rw [three_units_factor] at h
  exact h

end WitnessedDifference.QuadraticPathSum
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/QuadraticPathHolonomy.lean`
````lean
import WitnessedDifference.QuadraticPathSum
import WitnessedDifference.GraphTallyCohomology

/-!
# QuadraticPathHolonomy: Multiplicative walk-phase transport, degree-1 H1Class interference holonomy, and time-sliced quadratic middle sums (DER-14602)

Layer: formal distinction and algebraic bridge between turn-periodic phase sums and integer graph
cohomology. Nothing here stakes any generic sign-problem statement, any continuum path integral, or
any numerical or physical value of a turn unit.

Context (`B-PHYS`, Stage 6 Problem 3):
1. **Walk-phase transport and Stage 5 `H1Class` holonomy:**
   - `walkPhase C z turnLen G γ := iph C z turnLen (Walk.tally γ)` maps formal graph walks to
     elements of any `PhaseCarrier A`.
   - When `0 < turnLen` and `C.pow z turnLen = C.one`, `walkPhase_append` is a monoid homomorphism
     on walk concatenation, `walkPhase_exact_indep` shows zero `H1Class` (`classOf G G.w = zeroClass G`)
     makes `walkPhase` depend solely on endpoints `(u, v)`, and `relative_phase_eq_loop_tally`
     expresses the relative phase between `γ1, γ2 : Walk G u v` via the closed-loop tally
     `Walk.tally (Walk.append γ1 (Walk.reverse γ2))`.
2. **Explicit 2-step quadratic diamond step graph (`quadDiamondGraph a`):**
   - `4` places `(t = 0, x = 0)`, `(t = 1, x = 0)`, `(t = 1, x = 1)`, `(t = 2, x = 0)` and `4`
     directed links (`0, 0` along `x = 0` vs `a, a` through `x = 1`), equipped with constructive
     `SpanningForestData (quadDiamondGraph a) 1 1` (`n = 4, m = 4, c = 1, k = 1`);
   - Its Stage 5 `H1Class` chord coordinate equals `2 * a` (`quadDiamond_h1_coord`), certifying
     `quadDiamond_h1_nonzero` whenever `a ≠ 0` and `quadDiamond_exact_iff_a_zero`.
3. **Time-sliced `m`-branch middle-sum bridge to `QuadraticPathSum`:**
   - `quadMiddleGraph m a x0 x2` (`m + 2` places, `2 * m` links) encodes all `m` two-step branches
     `(t = 0, x0) → (t = 1, x) → (t = 2, x2)` (`x < m`), and summing `walkPhase` across those `m`
     walks reproduces `QuadraticPathSum.quadratic_middle_sum_general` (and its odd-turn and
     2-unit specializations).

Terms used: `S0_lean_core_host`, `path_amplitude_carrier`.
-/

set_option autoImplicit false

namespace WitnessedDifference.QuadraticPathHolonomy

open OmegaCodex.Reasoning
open WitnessedDifference.PathAction
open WitnessedDifference.PathSum
open WitnessedDifference.QuadraticPathSum
open WitnessedDifference.GraphTallyCohomology
open WitnessedDifference.FamilyClosureNaturality (Bij)

universe g

/-! ## 1. Multiplicative walk-phase transport and closed-loop holonomy -/

/-- Multiplicative phase transport along a formal walk `γ : Walk G u v`, reading `Walk.tally γ`
modulo `turnLen` in `PhaseCarrier A`. -/
def walkPhase {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) {u v : Fin V} (γ : WalkHolonomy.Walk G u v) : A :=
  iph C z turnLen (WalkHolonomy.Walk.tally γ)

theorem walkPhase_nil {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (u : Fin V) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.nil u) = C.one := by
  unfold walkPhase WalkHolonomy.Walk.tally iph
  have hz : ((0 : Int) % (turnLen : Int)).toNat = 0 := by simp
  rw [hz]
  rfl

/-- Walk concatenation maps to carrier multiplication when `0 < turnLen` and `pow z turnLen = one`. -/
theorem walkPhase_append {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v x : Fin V}
    (γ1 : WalkHolonomy.Walk G u v) (γ2 : WalkHolonomy.Walk G v x) :
    walkPhase C z turnLen G (WalkHolonomy.Walk.append γ1 γ2) =
      C.mul (walkPhase C z turnLen G γ1) (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [WalkHolonomy.Walk.tally_append, iph_add C z turnLen pos turn]

/-- When `[G.w] = 0` in `H1Class G`, `walkPhase` depends solely on the endpoints `u, v`. -/
theorem walkPhase_exact_indep {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat)
    (G : WalkHolonomy.Graph V E) (hcls : classOf G G.w = zeroClass G)
    {u v : Fin V} (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 = walkPhase C z turnLen G γ2 := by
  obtain ⟨φ, hφ⟩ := (exact_iff_class_zero G).mpr hcls
  unfold walkPhase
  rw [WalkHolonomy.exact_tally G φ hφ γ1, WalkHolonomy.exact_tally G φ hφ γ2]

/-- Relative walk phase equals the closed-loop holonomy phase of `append γ1 (reverse γ2)`. -/
theorem relative_phase_eq_loop_tally {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (pos : 0 < turnLen) (turn : C.pow z turnLen = C.one)
    (G : WalkHolonomy.Graph V E) {u v : Fin V}
    (γ1 γ2 : WalkHolonomy.Walk G u v) :
    walkPhase C z turnLen G γ1 =
      C.mul
        (iph C z turnLen
          (WalkHolonomy.Walk.tally (WalkHolonomy.Walk.append γ1 (WalkHolonomy.Walk.reverse γ2))))
        (walkPhase C z turnLen G γ2) := by
  unfold walkPhase
  rw [← iph_add C z turnLen pos turn, WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
  have hid : WalkHolonomy.Walk.tally γ1 + -WalkHolonomy.Walk.tally γ2 + WalkHolonomy.Walk.tally γ2 =
      WalkHolonomy.Walk.tally γ1 := by omega
  rw [hid]

/-- Cohomologous 1-cochains on `G` assign identical phases to every closed loop `γ : Walk G u u`. -/
theorem loop_phase_cohomologous_eq {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A)
    (turnLen : Nat) (G : WalkHolonomy.Graph V E) (w1 w2 : Cochain1 E)
    (hcoh : Cohomologous G w1 w2) {u : Fin V} (γ : WalkHolonomy.Walk G u u) :
    iph C z turnLen (tallyWith w1 γ) = iph C z turnLen (tallyWith w2 γ) := by
  obtain ⟨φ, hφ⟩ := hcoh
  have hdiff : subCochain1 w1 w2 = coboundary0 G φ := funext hφ
  have hsub := tallyWith_sub w1 w2 γ
  rw [hdiff, tallyWith_coboundary0] at hsub
  have heq : tallyWith w1 γ = tallyWith w2 γ := by omega
  rw [heq]

/-! ## 2. Explicit 2-step quadratic diamond step graph `quadDiamondGraph` (`n = 4, m = 4`) -/

/-- Two-step quadratic diamond graph on `4` places:
`0 = (t=0, x=0)`, `1 = (t=1, x=0)`, `2 = (t=1, x=1)`, `3 = (t=2, x=0)`;
links `0 : 0 → 1` (`0`), `1 : 1 → 3` (`0`), `2 : 0 → 2` (`a`), `3 : 2 → 3` (`a`). -/
def quadDiamondGraph (a : Int) : WalkHolonomy.Graph 4 4 where
  src
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 2
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  tgt
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  w
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => a
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

theorem quadDiamond_compCount (a : Int) : compCount (quadDiamondGraph a) = 1 := rfl

/-- Constructive spanning tree of `quadDiamondGraph a` (`n = 4, m = 4, c = 1, k = 1`):
forest links `0, 1, 2` and single chord link `3` (`2 → 3`). -/
def quadDiamondForest (a : Int) : SpanningForestData (quadDiamondGraph a) 1 1 where
  comp_eq := (quadDiamond_compCount a).symm
  rank_eq := rfl
  rootOf := fun _ => 0
  sameRoot := fun _ => rfl
  treeRoute
    | ⟨0, _⟩ => WalkHolonomy.Walk.nil (G := quadDiamondGraph a) 0
    | ⟨1, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0 (WalkHolonomy.Walk.nil 1)
    | ⟨2, _⟩ => WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2 (WalkHolonomy.Walk.nil 2)
    | ⟨3, _⟩ =>
        WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
          (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  chordLink := fun _ => 3
  chordLookup := fun e => if e.val = 3 then some ⟨0, Nat.zero_lt_one⟩ else none
  chordLookup_chordLink := by decide
  chordLink_of_some := by decide
  treeRoute_forest := fun v =>
    match v with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨q + 4, hlt⟩ => False.elim (by omega)
  forest_tree_step := fun e hnone =>
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inl rfl
    | ⟨2, _⟩ => Or.inl rfl
    | ⟨3, _⟩ => False.elim (by simp only [↓reduceIte] at hnone; nomatch hnone)
    | ⟨q + 4, hlt⟩ => False.elim (by omega)

def quadDiamond_h1_bij (a : Int) : Bij (H1Class (quadDiamondGraph a)) (Fin 1 → Int) :=
  h1_chord_basis_bij (quadDiamondForest a)

/-- Direct (`x = 0`) and displaced (`x = 1`) two-step paths across `quadDiamondGraph a`. -/
def quadDiamondLowerWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 0
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 1 (WalkHolonomy.Walk.nil 3))

def quadDiamondUpperWalk (a : Int) : WalkHolonomy.Walk (quadDiamondGraph a) 0 3 :=
  WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 2
    (WalkHolonomy.Walk.fwd (G := quadDiamondGraph a) 3 (WalkHolonomy.Walk.nil 3))

/-- The Stage 5 `H1Class` chord coordinate of `quadDiamondGraph a` equals `2 * a`, matching the
relative tally `tally upperWalk - tally lowerWalk`. -/
theorem quadDiamond_h1_coord (a : Int) :
    chordTallies (quadDiamondForest a)
      (classOf (quadDiamondGraph a) (quadDiamondGraph a).w) ⟨0, Nat.zero_lt_one⟩ = 2 * a ∧
    WalkHolonomy.Walk.tally
      (WalkHolonomy.Walk.append (quadDiamondUpperWalk a)
        (WalkHolonomy.Walk.reverse (quadDiamondLowerWalk a))) = 2 * a := by
  refine ⟨?_, ?_⟩
  · change tallyWith (quadDiamondGraph a).w
      (basisCycle (quadDiamondForest a) ⟨0, Nat.zero_lt_one⟩) = 2 * a
    rw [tallyWith_basisCycle]
    dsimp [quadDiamondForest, quadDiamondGraph, tallyWith]
    omega
  · rw [WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse]
    dsimp [quadDiamondUpperWalk, quadDiamondLowerWalk, quadDiamondGraph, WalkHolonomy.Walk.tally]
    omega

/-- Whenever `a ≠ 0`, `quadDiamondGraph a` carries a nonzero Stage 5 cohomology class in `H1Class`. -/
theorem quadDiamond_h1_nonzero (a : Int) (ha : a ≠ 0) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w ≠ zeroClass (quadDiamondGraph a) := by
  intro heq
  have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
  rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
  omega

/-- Exactness characterization on `quadDiamondGraph a`: `[w] = 0` iff `a = 0`. -/
theorem quadDiamond_exact_iff_a_zero (a : Int) :
    classOf (quadDiamondGraph a) (quadDiamondGraph a).w = zeroClass (quadDiamondGraph a) ↔
      a = 0 := by
  constructor
  · intro heq
    have h := congrArg (fun cls => chordTallies (quadDiamondForest a) cls ⟨0, Nat.zero_lt_one⟩) heq
    rw [(quadDiamond_h1_coord a).1, chordTallies_zeroClass] at h
    omega
  · intro ha0
    subst ha0
    let hbij := quadDiamond_h1_bij 0
    have hcoords :
        hbij.fwd (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) =
        hbij.fwd (zeroClass (quadDiamondGraph 0)) := by
      funext idx
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := by
        cases idx with
        | mk v hv =>
            cases v with
            | zero => rfl
            | succ q => exact False.elim (by omega)
      rw [hidx]
      change chordTallies (quadDiamondForest 0)
          (classOf (quadDiamondGraph 0) (quadDiamondGraph 0).w) ⟨0, Nat.zero_lt_one⟩ =
        chordTallies (quadDiamondForest 0) (zeroClass (quadDiamondGraph 0)) ⟨0, Nat.zero_lt_one⟩
      rw [(quadDiamond_h1_coord 0).1, chordTallies_zeroClass]
      omega
    exact (hbij.bwd_fwd _).symm.trans
      ((congrArg hbij.bwd hcoords).trans (hbij.bwd_fwd _))

/-! ## 3. Time-sliced `m`-branch middle step graph bridged to `QuadraticPathSum` -/

/-- Start place `(t = 0, x0)` in `quadMiddleGraph m a x0 x2`. -/
def midStartPlace (m : Nat) : Fin (m + 2) := ⟨0, by omega⟩

/-- End place `(t = 2, x2)` in `quadMiddleGraph m a x0 x2`. -/
def midEndPlace (m : Nat) : Fin (m + 2) := ⟨1, by omega⟩

/-- Middle-slice place `(t = 1, x)` (`x < m`) in `quadMiddleGraph m a x0 x2`. -/
def midSlicePlace {m : Nat} (x : Nat) (hx : x < m) : Fin (m + 2) := ⟨x + 2, by omega⟩

/-- Time-sliced 2-step quadratic step graph with `m` middle configurations:
links `0 .. m-1` step `start → mid x` with cost `a * (x - x0)^2`;
links `m .. 2m-1` step `mid x → end` with cost `a * (x2 - x)^2`. -/
def quadMiddleGraph (m : Nat) (a x0 x2 : Int) : WalkHolonomy.Graph (m + 2) (2 * m) where
  src := fun e =>
    if h : e.val < m then midStartPlace m
    else midSlicePlace (e.val - m) (by have := e.isLt; omega)
  tgt := fun e =>
    if h : e.val < m then midSlicePlace e.val h
    else midEndPlace m
  w := fun e =>
    if e.val < m then
      a * (((e.val : Int) - x0) * ((e.val : Int) - x0))
    else
      let x : Nat := e.val - m
      a * ((x2 - (x : Int)) * (x2 - (x : Int)))

/-- Two-step formal walk through middle configuration `x < m` on `quadMiddleGraph m a x0 x2`. -/
def midBranchWalk (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk (quadMiddleGraph m a x0 x2) (midStartPlace m) (midEndPlace m) :=
  let e1 : Fin (2 * m) := ⟨x, by omega⟩
  let e2 : Fin (2 * m) := ⟨x + m, by omega⟩
  have hsrc1 : (quadMiddleGraph m a x0 x2).src e1 = midStartPlace m := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have htgt1 : (quadMiddleGraph m a x0 x2).tgt e1 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e1]; rw [dif_pos hx]
  have hsrc2 : (quadMiddleGraph m a x0 x2).src e2 = midSlicePlace x hx := by
    dsimp [quadMiddleGraph, e2, midSlicePlace]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
    apply Fin.ext
    dsimp
    omega
  have htgt2 : (quadMiddleGraph m a x0 x2).tgt e2 = midEndPlace m := by
    dsimp [quadMiddleGraph, e2]
    have hnot : ¬ (x + m < m) := by omega
    rw [dif_neg hnot]
  hsrc1 ▸ WalkHolonomy.Walk.fwd e1
    (htgt1.symm ▸ hsrc2 ▸ WalkHolonomy.Walk.fwd e2
      (htgt2.symm ▸ WalkHolonomy.Walk.nil (midEndPlace m)))

private theorem tally_eq_rec_left {n k : Nat} {G : WalkHolonomy.Graph n k}
    {u1 u2 v : Fin n} (h : u1 = u2) (p : WalkHolonomy.Walk G u1 v) :
    WalkHolonomy.Walk.tally (h ▸ p) = WalkHolonomy.Walk.tally p := by
  cases h
  rfl

/-- `midBranchWalk` has tally equal to the two-step quadratic action `a * ((x - x0)^2 + (x2 - x)^2)`. -/
theorem midBranchWalk_tally (m : Nat) (a x0 x2 : Int) (x : Nat) (hx : x < m) :
    WalkHolonomy.Walk.tally (midBranchWalk m a x0 x2 x hx) =
      a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))) := by
  unfold midBranchWalk
  dsimp only
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left, tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  rw [tally_eq_rec_left]
  simp only [WalkHolonomy.Walk.tally]
  have hw1 : (quadMiddleGraph m a x0 x2).w ⟨x, by omega⟩ =
      a * (((x : Int) - x0) * ((x : Int) - x0)) := by
    dsimp [quadMiddleGraph]
    rw [if_pos hx]
  have hw2 : (quadMiddleGraph m a x0 x2).w ⟨x + m, by omega⟩ =
      a * ((x2 - (x : Int)) * (x2 - (x : Int))) := by
    dsimp [quadMiddleGraph]
    have hnot : ¬ (x + m < m) := by omega
    rw [if_neg hnot]
    have hsub : x + m - m = x := by omega
    rw [hsub]
  rw [hw1, hw2, Int.mul_add]
  omega

/-- Summing `walkPhase` across the `m` branches of `quadMiddleGraph m a x0 x2` equals the factored
quadratic middle sum of `QuadraticPathSum.quadratic_middle_sum_general`. -/
theorem quadMiddleGraph_sum_eq_quadratic_middle_sum_general {A : Type g}
    (C : AmpCarrier A) (z : A) (m : Nat) (pos : 0 < m)
    (turn : C.pow z m = C.one) (a x0 x2 v t : Int)
    (hv : a * ((v + v - 1) + (v + v - 1)) = (m : Int) * t) :
    sum C (List.range m) (fun x =>
      if hx : x < m then
        walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
          (midBranchWalk m a x0 x2 x hx)
      else C.zero) =
    C.mul (iph C.toPhaseCarrier z m
        (a * ((v * v + v * v - (v + v) + 1) * ((x2 - x0) * (x2 - x0)))))
      (sum C (List.range m) (fun y =>
        iph C.toPhaseCarrier z m (a * ((y : Int) * (y : Int) + (y : Int) * (y : Int))))) := by
  have hcongr :
      sum C (List.range m) (fun x =>
        if hx : x < m then
          walkPhase C.toPhaseCarrier z m (quadMiddleGraph m a x0 x2)
            (midBranchWalk m a x0 x2 x hx)
        else C.zero) =
      sum C (List.range m) (fun x =>
        iph C.toPhaseCarrier z m
          (a * (((x : Int) - x0) * ((x : Int) - x0) + (x2 - (x : Int)) * (x2 - (x : Int))))) := by
    apply sum_congr_mem
    intro x hmem
    have hx : x < m := List.mem_range.mp hmem
    rw [dif_pos hx]
    unfold walkPhase
    rw [midBranchWalk_tally]
  rw [hcongr]
  exact quadratic_middle_sum_general C z m pos turn a x0 x2 v t hv

end WitnessedDifference.QuadraticPathHolonomy
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/SideRecordMinimum.lean`
````lean
import ProfilePreorderAndGenerator
import Computation.BinaryCoding
import RetentionAndRefusal

/-!
# Side-record minimum and the task-sufficient code-count minimum

Sources, read in full at pinned revisions:
* CW = cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence
  @15df75f8c153e30a7f5902447fef7e310ed10b2d:
  `papers/002_institutions_that_can_know/institutions_that_can_know_monograph.md`
  (section 3.2.2, Proposition 3, finite side-information bound; section 5.2 states that its
  general cardinality bound is not a Lean theorem there),
  `papers/002_institutions_that_can_know/code/institutional_reasoning.py`
  (`minimum_fixed_side_bits`, `side_information_code`, `recovery_decoder`),
  `papers/002_institutions_that_can_know/code/tests/test_institutional_reasoning.py`
  (`test_side_bound_exhaustive_against_assignment_search`, `test_side_information_bound_and_construction`,
  `test_zero_bits_when_profile_survives`),
  `papers/002_institutions_that_can_know/lean4/Core.lean`
  (`side_recovery_iff`, `distinct_answers_require_distinct_side_codes`, `profile_recoverable_iff`).
* PFP = proposal_fidelity_protocol_pfp @8050c66900899771766f33e8f5fdd200b7dd9120:
  `papers/pfp/012_pfp_the_minimum_theorem/paper.md` section 3.A, consequences (at least `|Q(X)|`
  attained codes; encoding by `Q` attains it; the Demo 002 witness).

Layer: structural obstruction (the floors `side_record_lower_bound`, `code_count_le_of_decoder`)
and operational specification (the attaining encoder `sideIndex` and decoding table
`tableDecoder`). No performed witnessing, no physical reading.

## Minima: task, comparison class, cost measure

* `side_record_iff`, `side_record_min`, `side_bits_iff`.
  Task: exact recovery of the profile `s x` for every `x` in the finite list carrier `X`, from the
  summary `C x` together with a side record of `x`.
  Comparison class: every deterministic side encoder `side : α → Nat` with values below `2^b`
  (equivalently, by DER-184, `side : α → List Bool` of length exactly `b`) together with any
  decoding table `d : β → Nat → Option γ` (an unrestricted lookup table, shared by encoder
  and decoder).
  Cost measure: the fixed side length `b` in bits. The cost of the shared decoding table, of the
  encoder's specification, of the summary `C` and of any verification machinery is excluded
  (codebook cost excluded): the table `tableDecoder X C s` is built from the whole carrier and is
  not priced.
  Value: recovery at `b` holds iff `maxMult X C s ≤ 2^b`, where `maxMult` is the largest number
  of distinct profiles inside one summary fibre; the least such `b` is `clog2 (maxMult X C s)`.
* `code_count_minimum`. Task: decode the task query `Q` on `X` from an encoding `e`.
  Comparison class: every encoding `e : α → ζ` (any `ζ : Type` with decidable equality) that
  admits a total decoder `dec : ζ → γ` with `dec (e x) = Q x` on `X`. Cost measure: the
  number of distinct codes attained on `X` (`codeCount X e`), not bit length and not runtime.
  Value: `codeCount X Q`, attained by `e := Q`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4 core is the host logic.
* `chosen_list_carrier`: the source domain is a supplied `List α` (duplicates allowed; they do not
  change any count, since counts are taken over distinct values). Finite by construction; the
  legacy requirement of a nonempty domain is not needed (on `[]` every count is `0`).
* `supplied_summary_and_profile`: `C : α → β` and `s : α → γ` are supplied total functions.
* `DecidableEq` on the summary type `β`, the profile type `γ`, and the code type `ζ`.
* `fixed_length_side_record`: the side record has one length `b` for every source.
* `shared_codebook_unpriced`: the decoding table is shared and its cost is excluded.

## Reused results on main (cited, not rebuilt here)

* DER-184 `OmegaCodex.Computation.BinaryCoding`: `toBits`, `ofBits`, `ofBits_lt`, `ofBits_toBits`,
  `toBits_ofBits`, `toBits_length` translate a side value below `2^b` to a bit string of length
  exactly `b` and back; the exact width of an injective letter code (`code_exists_iff`) is not
  stated again here, and `side_bits_iff` only transports `side_record_iff` along that translation.
* DER-26 `OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le`: the counting step of the
  floor (`length_le_of_cover`).
* DER-11 `OmegaCodex.RetentionAndRefusal.decodeFin`, `fiber_const_implies_decodeFin_exact`:
  the choice-free decoder from fibre constancy (`code_count_le_of_fibreConstant`).
* `WitnessedDifference.ProposalAdmissionBridge` (`factorization_iff_fiber_constancy`,
  `joint_report_equality_iff`) already carries the legacy `side_recovery_iff` and
  `profile_recoverable_iff`; they are cited, not rebuilt.

## Differences from the legacy

The legacy Proposition 3 is a prose proof checked by 216 exhaustive Python cases; the legacy Lean
core carries only the separation step (`distinct_answers_require_distinct_side_codes`) and says
the cardinality bound is not a Lean theorem. Here the bound is stated for every finite list
carrier (`side_record_iff`), with a new proof: the floor counts the distinct profiles of one fibre
by `pigeonhole_inj_le`, and the attaining code indexes each profile within its fibre, as the
legacy `side_information_code` does (here in order of last occurrence, the legacy uses first
occurrence; no theorem depends on the order). Restatements: the side record is a number below `2^b`
(with the bit-string form `side_bits_iff` through DER-184); the decoder is an `Option`-valued
table, so no default profile value is admitted; the domain is a list and may be empty; `m_y` is
the length of a duplicate-free list of fibre profiles (`mult`), and `max_y m_y` is `maxMult`;
`ceil(log2 m)` is `clog2 m`, computed by a bounded search and characterised by
`clog2_le_iff`. The 216-case legacy check is carried as one `decide` fixture
(`exhaustive_216`) that compares `minSideBits` with an independent brute-force search over all
side assignments of at most 2 bits on the three-point domain. The PFP minimum (prose only in the
source) is stated as `code_count_minimum` on a list carrier, with a fibre-constancy form through
DER-11. Not carried: the legacy Python runtime, the order-dependence of first-occurrence indices
as a claim, entropy or probabilistic code lengths, variable-length side records, and any cost of
the codebook.

Core Lean 4 only.
-/

namespace SideRecordMinimum

open OmegaCodex.ProfilePreorderAndGenerator (pigeonhole_inj_le)
open OmegaCodex.Computation.BinaryCoding (toBits ofBits toBits_length ofBits_toBits ofBits_lt
  toBits_ofBits)
open OmegaCodex.RetentionAndRefusal (decodeFin fiber_const_implies_decodeFin_exact)

/-! ## 1. Duplicate-free lists and a counting floor -/

section Lists

variable {δ : Type} [DecidableEq δ]

/-- Position of the first occurrence of `v` in `l` (`l.length` when absent). -/
def firstIdx : List δ → δ → Nat
  | [], _ => 0
  | a :: l, v => if a = v then 0 else firstIdx l v + 1

theorem firstIdx_spec : ∀ (l : List δ) (v : δ), v ∈ l →
    firstIdx l v < l.length ∧ l[firstIdx l v]? = some v
  | [], v, h => nomatch h
  | a :: l, v, h => by
    by_cases hav : a = v
    · subst hav
      simp [firstIdx]
    · have hm : v ∈ l := by
        cases h with
        | head => exact absurd rfl hav
        | tail _ h => exact h
      have ih := firstIdx_spec l v hm
      simp only [firstIdx, hav, if_false, List.length_cons, List.getElem?_cons_succ]
      exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

omit [DecidableEq δ] in
theorem mem_of_getElem_eq_some : ∀ (l : List δ) (i : Nat) (v : δ), l[i]? = some v → v ∈ l
  | [], _, _, h => by simp at h
  | a :: l, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    rw [h]; exact List.Mem.head _
  | a :: l, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.Mem.tail _ (mem_of_getElem_eq_some l i v h)

/-- No value occurs twice. -/
def ND : List δ → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ND l

theorem firstIdx_of_ND : ∀ (l : List δ), ND l → ∀ (i : Nat) (v : δ),
    l[i]? = some v → firstIdx l v = i
  | [], _, _, _, h => by simp at h
  | a :: l, _, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [firstIdx, h]
  | a :: l, hnd, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    have hv : v ∈ l := mem_of_getElem_eq_some l i v h
    have hav : a ≠ v := fun e => hnd.1 (e ▸ hv)
    simp only [firstIdx, hav, if_false]
    rw [firstIdx_of_ND l hnd.2 i v h]

theorem ND_inj (l : List δ) (hnd : ND l) (i j : Nat) (hi : i < l.length)
    (h : l[i]? = l[j]?) : i = j := by
  have hs : l[i]? = some l[i] := List.getElem?_eq_getElem hi
  have h1 := firstIdx_of_ND l hnd i l[i] hs
  have h2 := firstIdx_of_ND l hnd j l[i] (h ▸ hs)
  rw [← h1, h2]

/-- Keep one copy of each value. -/
def undup : List δ → List δ
  | [] => []
  | a :: l => if a ∈ undup l then undup l else a :: undup l

theorem mem_undup : ∀ (l : List δ) (v : δ), v ∈ undup l ↔ v ∈ l
  | [], v => Iff.rfl
  | a :: l, v => by
    have ih := mem_undup l v
    by_cases ha : a ∈ undup l
    · simp only [undup, ha, if_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        cases h with
        | inl h => rw [h]; exact (mem_undup l a).1 ha
        | inr h => exact h
    · simp only [undup, ha, if_false, List.mem_cons, ih]

theorem ND_undup : ∀ (l : List δ), ND (undup l)
  | [] => trivial
  | a :: l => by
    by_cases ha : a ∈ undup l
    · simp only [undup, ha, if_true]; exact ND_undup l
    · simp only [undup, ha, if_false]; exact ⟨ha, ND_undup l⟩

/-- Counting floor: a duplicate-free list each of whose entries is hit by some code below `N`
has at most `N` entries. The count is `pigeonhole_inj_le` of DER-26. -/
theorem length_le_of_cover (L : List δ) (hnd : ND L) (N : Nat) (f : Nat → Option δ)
    (hcov : ∀ v ∈ L, ∃ c, c < N ∧ f c = some v) : L.length ≤ N := by
  have hT : ((List.range N).map f).length = N := by simp
  have hmem : ∀ i < L.length, L[i]? ∈ (List.range N).map f := by
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    obtain ⟨c, hc, hfc⟩ := hcov L[i] (List.getElem_mem hi)
    rw [← hfc]
    exact List.mem_map_of_mem (List.mem_range.2 hc)
  rw [← hT]
  apply pigeonhole_inj_le L.length ((List.range N).map f).length
    (fun i => firstIdx ((List.range N).map f) L[i]?)
  · intro i hi
    exact (firstIdx_spec _ _ (hmem i hi)).1
  · intro i hi j hj hij
    have h1 := (firstIdx_spec _ _ (hmem i hi)).2
    have h2 := (firstIdx_spec _ _ (hmem j hj)).2
    rw [hij, h2] at h1
    exact ND_inj L hnd i j hi (Option.some.inj h1).symm

end Lists

/-! ## 2. Fibre multiplicities -/

section Fibres

variable {α β γ : Type} [DecidableEq β] [DecidableEq γ]

/-- Profiles of the sources in `X` whose summary is `y` (with repetitions). -/
def fibreList (C : α → β) (s : α → γ) (y : β) : List α → List γ
  | [] => []
  | x :: X => if C x = y then s x :: fibreList C s y X else fibreList C s y X

omit [DecidableEq γ] in
theorem mem_fibreList (C : α → β) (s : α → γ) (y : β) (v : γ) :
    ∀ (X : List α), v ∈ fibreList C s y X ↔ ∃ x ∈ X, C x = y ∧ s x = v
  | [] => by simp [fibreList]
  | x :: X => by
    have ih := mem_fibreList C s y v X
    by_cases hx : C x = y
    · simp only [fibreList, hx, if_true, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h => exact ⟨x, Or.inl rfl, hx, h.symm⟩
        | inr h => obtain ⟨x', hx', h'⟩ := h; exact ⟨x', Or.inr hx', h'⟩
      · intro ⟨x', hx', h'⟩
        cases hx' with
        | inl e => subst e; exact Or.inl h'.2.symm
        | inr hm => exact Or.inr ⟨x', hm, h'⟩
    · simp only [fibreList, hx, if_false, ih, List.mem_cons]
      constructor
      · intro ⟨x', hx', h'⟩; exact ⟨x', Or.inr hx', h'⟩
      · intro ⟨x', hx', h'⟩
        cases hx' with
        | inl e => subst e; exact absurd h'.1 hx
        | inr hm => exact ⟨x', hm, h'⟩

/-- Distinct profiles inside the fibre over `y`. -/
def fibreVals (X : List α) (C : α → β) (s : α → γ) (y : β) : List γ :=
  undup (fibreList C s y X)

theorem mem_fibreVals (X : List α) (C : α → β) (s : α → γ) (y : β) (v : γ) :
    v ∈ fibreVals X C s y ↔ ∃ x ∈ X, C x = y ∧ s x = v :=
  (mem_undup _ v).trans (mem_fibreList C s y v X)

/-- `m_y`: the number of distinct profiles inside the fibre over `y`. -/
def mult (X : List α) (C : α → β) (s : α → γ) (y : β) : Nat := (fibreVals X C s y).length

/-- Maximum of `f` over a list (`0` on `[]`). -/
def maxOver {ι : Type} (f : ι → Nat) : List ι → Nat
  | [] => 0
  | x :: l => max (f x) (maxOver f l)

theorem maxOver_le_iff {ι : Type} (f : ι → Nat) (k : Nat) :
    ∀ (l : List ι), maxOver f l ≤ k ↔ ∀ x ∈ l, f x ≤ k
  | [] => by simp [maxOver]
  | x :: l => by
    have ih := maxOver_le_iff f k l
    simp only [maxOver, Nat.max_le, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ z hz
      cases hz with
      | inl e => rw [e]; exact h1
      | inr hm => exact h2 z hm
    · intro h
      exact ⟨h x (Or.inl rfl), fun z hz => h z (Or.inr hz)⟩

/-- `max_y m_y` over the attained summaries. -/
def maxMult (X : List α) (C : α → β) (s : α → γ) : Nat :=
  maxOver (fun x => mult X C s (C x)) X

/-! ## 3. Side records: the exact bound -/

/-- A side encoder `side` with values below `2^b` and some decoding table `d` recover the profile
`s` on `X` from the summary `C` and the side value. The table is not priced. -/
def SideRecovers (X : List α) (C : α → β) (s : α → γ) (b : Nat) (side : α → Nat) : Prop :=
  (∀ x ∈ X, side x < 2 ^ b) ∧ ∃ d : β → Nat → Option γ, ∀ x ∈ X, d (C x) (side x) = some (s x)

/-- Floor: if a `b`-bit side record recovers the profile, every fibre holds at most `2^b`
distinct profiles. -/
theorem side_record_lower_bound (X : List α) (C : α → β) (s : α → γ) (b : Nat)
    (side : α → Nat) (hrec : SideRecovers X C s b side) (y : β) :
    mult X C s y ≤ 2 ^ b := by
  obtain ⟨hb, d, hd⟩ := hrec
  apply length_le_of_cover (fibreVals X C s y) (ND_undup _) (2 ^ b) (d y)
  intro v hv
  obtain ⟨x, hx, hCx, hsx⟩ := (mem_fibreVals X C s y v).1 hv
  refine ⟨side x, hb x hx, ?_⟩
  rw [← hCx, ← hsx]
  exact hd x hx

/-- The attaining encoder: the position of the profile among the distinct profiles of its fibre. -/
def sideIndex (X : List α) (C : α → β) (s : α → γ) (x : α) : Nat :=
  firstIdx (fibreVals X C s (C x)) (s x)

/-- The shared decoding table: read entry `c` of the fibre over `y`. -/
def tableDecoder (X : List α) (C : α → β) (s : α → γ) : β → Nat → Option γ :=
  fun y c => (fibreVals X C s y)[c]?

theorem sideIndex_lt_mult (X : List α) (C : α → β) (s : α → γ) (x : α) (hx : x ∈ X) :
    sideIndex X C s x < mult X C s (C x) ∧ tableDecoder X C s (C x) (sideIndex X C s x) = some (s x) :=
  firstIdx_spec _ _ ((mem_fibreVals X C s (C x) (s x)).2 ⟨x, hx, rfl, rfl⟩)

/-- Attainment: when every fibre holds at most `2^b` distinct profiles, `sideIndex` with
`tableDecoder` is a `b`-bit side record that recovers the profile. -/
theorem side_record_attained (X : List α) (C : α → β) (s : α → γ) (b : Nat)
    (h : maxMult X C s ≤ 2 ^ b) : SideRecovers X C s b (sideIndex X C s) := by
  have hall := (maxOver_le_iff _ _ X).1 h
  refine ⟨fun x hx => ?_, tableDecoder X C s, fun x hx => (sideIndex_lt_mult X C s x hx).2⟩
  exact Nat.lt_of_lt_of_le (sideIndex_lt_mult X C s x hx).1 (hall x hx)

/-- Proposition 3 of the legacy, for every finite list carrier: a fixed-length `b`-bit side
record (with a shared, unpriced decoding table) recovers every profile from the summary iff
`max_y m_y ≤ 2^b`. -/
theorem side_record_iff (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideRecovers X C s b side) ↔ maxMult X C s ≤ 2 ^ b := by
  constructor
  · intro ⟨side, hrec⟩
    exact (maxOver_le_iff _ _ X).2 fun x _ => side_record_lower_bound X C s b side hrec (C x)
  · intro h
    exact ⟨sideIndex X C s, side_record_attained X C s b h⟩

/-- Bit-string form through DER-184: side records are `Bool` strings of length exactly `b`. -/
def SideBitsRecover (X : List α) (C : α → β) (s : α → γ) (b : Nat) (side : α → List Bool) :
    Prop :=
  (∀ x ∈ X, (side x).length = b) ∧
    ∃ d : β → List Bool → Option γ, ∀ x ∈ X, d (C x) (side x) = some (s x)

theorem side_bits_iff (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideBitsRecover X C s b side) ↔ maxMult X C s ≤ 2 ^ b := by
  rw [← side_record_iff]
  constructor
  · intro ⟨side, hlen, d, hd⟩
    refine ⟨fun x => ofBits (side x), fun x hx => ?_, fun y n => d y (toBits b n), fun x hx => ?_⟩
    · have := ofBits_lt (side x)
      rw [hlen x hx] at this
      exact this
    · have h := toBits_ofBits (side x)
      rw [hlen x hx] at h
      simp only
      rw [h]
      exact hd x hx
  · intro ⟨side, hb, d, hd⟩
    refine ⟨fun x => toBits b (side x), fun x _ => toBits_length b _,
      fun y l => d y (ofBits l), fun x hx => ?_⟩
    simp only
    rw [ofBits_toBits, Nat.mod_eq_of_lt (hb x hx)]
    exact hd x hx

/-! ## 4. The least side length -/

/-- Search for the least `b ≥ start` with `m ≤ 2^b`, within `fuel` steps. -/
def clogSearch (m : Nat) : Nat → Nat → Nat
  | 0, b => b
  | f + 1, b => if m ≤ 2 ^ b then b else clogSearch m f (b + 1)

/-- `ceil(log2 m)` (with `clog2 0 = clog2 1 = 0`). -/
def clog2 (m : Nat) : Nat := clogSearch m m 0

theorem le_two_pow_self (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    omega

theorem clogSearch_spec (m : Nat) : ∀ (f b : Nat), m ≤ 2 ^ (b + f) → m ≤ 2 ^ clogSearch m f b
  | 0, b, h => h
  | f + 1, b, h => by
    simp only [clogSearch]
    by_cases hb : m ≤ 2 ^ b
    · simp only [hb, if_true]
    · simp only [hb, if_false]
      apply clogSearch_spec m f (b + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 f]
      exact h

theorem clogSearch_least (m c : Nat) (hc : m ≤ 2 ^ c) :
    ∀ (f b : Nat), b ≤ c → clogSearch m f b ≤ c
  | 0, b, h => h
  | f + 1, b, h => by
    simp only [clogSearch]
    by_cases hb : m ≤ 2 ^ b
    · simp only [hb, if_true]; exact h
    · simp only [hb, if_false]
      apply clogSearch_least m c hc f (b + 1)
      have hne : b ≠ c := fun e => hb (e ▸ hc)
      omega

theorem clog2_le_iff (m b : Nat) : clog2 m ≤ b ↔ m ≤ 2 ^ b := by
  constructor
  · intro h
    have h1 : m ≤ 2 ^ clog2 m := clogSearch_spec m m 0 (by rw [Nat.zero_add]; exact le_two_pow_self m)
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h)
  · intro h
    exact clogSearch_least m b h m 0 (Nat.zero_le b)

/-- The least fixed side length `ceil(log2 max_y m_y)`. -/
def minSideBits (X : List α) (C : α → β) (s : α → γ) : Nat := clog2 (maxMult X C s)

/-- The minimum: `b`-bit recovery holds iff `b ≥ minSideBits`. -/
theorem side_record_min (X : List α) (C : α → β) (s : α → γ) (b : Nat) :
    (∃ side, SideRecovers X C s b side) ↔ minSideBits X C s ≤ b :=
  (side_record_iff X C s b).trans (clog2_le_iff _ b).symm

/-- One bit fewer than the minimum fails whenever the minimum is positive. -/
theorem below_min_fails (X : List α) (C : α → β) (s : α → γ) (hpos : 0 < minSideBits X C s) :
    ¬ ∃ side, SideRecovers X C s (minSideBits X C s - 1) side := by
  intro h
  have := (side_record_min X C s _).1 h
  omega

end Fibres

/-! ## 5. Task-sufficient encodings: the code-count minimum -/

section CodeCount

variable {α γ : Type} [DecidableEq γ]

/-- Number of distinct values of `f` attained on `X`. -/
def codeCount {δ : Type} [DecidableEq δ] (X : List α) (f : α → δ) : Nat := (undup (X.map f)).length

theorem mem_undup_map {δ : Type} [DecidableEq δ] (X : List α) (f : α → δ) (v : δ) :
    v ∈ undup (X.map f) ↔ ∃ x ∈ X, f x = v := by
  rw [mem_undup, List.mem_map]

/-- Floor: an encoding `e` with a decoder for `Q` on `X` attains at least as many codes as `Q`
attains values. -/
theorem code_count_le_of_decoder {ζ : Type} [DecidableEq ζ] (X : List α) (Q : α → γ) (e : α → ζ)
    (dec : ζ → γ) (hdec : ∀ x ∈ X, dec (e x) = Q x) : codeCount X Q ≤ codeCount X e := by
  apply length_le_of_cover (undup (X.map Q)) (ND_undup _) (codeCount X e)
    (fun c => ((undup (X.map e))[c]?).map dec)
  intro v hv
  obtain ⟨x, hx, hQx⟩ := (mem_undup_map X Q v).1 hv
  have hsp := firstIdx_spec (undup (X.map e)) (e x) ((mem_undup_map X e (e x)).2 ⟨x, hx, rfl⟩)
  refine ⟨firstIdx (undup (X.map e)) (e x), hsp.1, ?_⟩
  rw [hsp.2, ← hQx, ← hdec x hx]
  rfl

/-- Fibre-constancy form: if `Q` is constant on the `e`-fibres of `X`, the decoder is the
choice-free `decodeFin` of DER-11 and the same floor holds. -/
theorem code_count_le_of_fibreConstant {ζ : Type} [DecidableEq ζ] (X : List α) (Q : α → γ)
    (e : α → ζ) (hfib : ∀ x1 ∈ X, ∀ x2 ∈ X, e x1 = e x2 → Q x1 = Q x2) :
    codeCount X Q ≤ codeCount X e := by
  cases X with
  | nil => exact Nat.zero_le _
  | cons x0 X' =>
    exact code_count_le_of_decoder _ Q e (decodeFin (x0 :: X') e Q (Q x0))
      (fiber_const_implies_decodeFin_exact (x0 :: X') e Q (Q x0) hfib)

/-- The minimum over decodable encodings: encoding by `Q` is decodable and attains
`codeCount X Q`, and every decodable encoding attains at least that many codes. -/
theorem code_count_minimum (X : List α) (Q : α → γ) :
    (∃ e : α → γ, (∃ dec : γ → γ, ∀ x ∈ X, dec (e x) = Q x) ∧ codeCount X e = codeCount X Q) ∧
    ∀ {ζ : Type} [DecidableEq ζ] (e : α → ζ),
      (∃ dec : ζ → γ, ∀ x ∈ X, dec (e x) = Q x) → codeCount X Q ≤ codeCount X e :=
  ⟨⟨Q, ⟨fun v => v, fun _ _ => rfl⟩, rfl⟩,
    fun e ⟨dec, hdec⟩ => code_count_le_of_decoder X Q e dec hdec⟩

end CodeCount

/-! ## 6. Fixtures -/

/-- Ordered three-bit records. -/
def cube : List (List Bool) :=
  [[false, false, false], [false, false, true], [false, true, false], [false, true, true],
   [true, false, false], [true, false, true], [true, true, false], [true, true, true]]

/-- The summary: the number of `true` bits. -/
def ones (l : List Bool) : Nat := (l.filter (fun b => b)).length

/-- The legacy three-bit example: the fibre of sum `1` holds three records. -/
theorem cube_maxMult : maxMult cube ones (fun l => l) = 3 := by decide

theorem cube_minSideBits : minSideBits cube ones (fun l => l) = 2 := by decide

theorem cube_two_bits : ∃ side, SideRecovers cube ones (fun l => l) 2 side :=
  (side_record_iff _ _ _ 2).2 (by decide)

theorem cube_one_bit_fails : ¬ ∃ side, SideRecovers cube ones (fun l => l) 1 side := by
  rw [side_record_iff]; decide

/-- Recovering only the sum needs no side bits. -/
theorem cube_sum_zero_bits : ∃ side, SideRecovers cube ones ones 0 side :=
  (side_record_iff _ _ _ 0).2 (by decide)

/-- The bound is per fibre, not the total profile count: eight profiles are recovered with two
side bits, although `8 > 2^2`. -/
theorem cube_fibre_not_total : codeCount cube (fun l => l) = 8 ∧ ¬ 8 ≤ 2 ^ 2 ∧
    ∃ side, SideRecovers cube ones (fun l => l) 2 side :=
  ⟨by decide, by decide, cube_two_bits⟩

/-- The side bound is needed: without `side x < 2^1`, an unbounded side value recovers the
records through a table, although one bit does not suffice (`cube_one_bit_fails`). -/
theorem cube_unbounded_side_recovers :
    (∃ x ∈ cube, ¬ sideIndex cube ones (fun l => l) x < 2 ^ 1) ∧
    ∃ d : Nat → Nat → Option (List Bool),
      ∀ x ∈ cube, d (ones x) (sideIndex cube ones (fun l => l) x) = some x :=
  ⟨⟨[true, false, false], by decide, by decide⟩,
    (side_record_attained cube ones (fun l => l) 2 (by decide)).2⟩

/-- A decoder is needed in the code-count floor: the constant encoding attains one code while
the sum attains four values. -/
theorem constant_encoding_undercounts :
    codeCount cube (fun _ => ()) = 1 ∧ codeCount cube ones = 4 ∧
    ¬ ∃ dec : Unit → Nat, ∀ x ∈ cube, dec () = ones x := by
  refine ⟨by decide, by decide, ?_⟩
  intro ⟨dec, h⟩
  have h0 := h [false, false, false] (by decide)
  have h1 := h [true, false, false] (by decide)
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- The PFP Demo 002 witness on `X = [0, 1, 2]` with `e 0 = e 1`: the query `q` is decoded with
two codes, while byte identity needs three and so has no decoder (by the floor). -/
def demoE (x : Nat) : Nat := if x = 2 then 1 else 0
def demoQ (x : Nat) : Nat := if x = 2 then 1 else 0
/-- The added query "is the source `0`?". -/
def demoA (x : Nat) : Bool := x == 0

theorem demo002_query_decoded :
    (∀ x ∈ [0, 1, 2], (fun z => z) (demoE x) = demoQ x) ∧
    codeCount [0, 1, 2] demoQ = 2 ∧ codeCount [0, 1, 2] demoE = 2 :=
  ⟨by decide, by decide, by decide⟩

theorem demo002_identity_not_decodable :
    ¬ ∃ dec : Nat → Nat, ∀ x ∈ [0, 1, 2], dec (demoE x) = x := by
  intro ⟨dec, h⟩
  have := code_count_le_of_decoder [0, 1, 2] (fun x => x) demoE dec h
  exact absurd this (by decide)

theorem demo002_added_query_not_decodable :
    ¬ ∃ dec : Nat → Bool, ∀ x ∈ [0, 1, 2], dec (demoE x) = demoA x := by
  intro ⟨dec, h⟩
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have he : demoE 0 = demoE 1 := by decide
  rw [he, h1] at h0
  exact absurd h0 (by decide)

/-- Duplicate-freeness is needed in the counting floor: `[0, 0]` is covered by one code but has
two entries. -/
theorem cover_needs_ND :
    (∀ v ∈ ([0, 0] : List Nat), ∃ c, c < 1 ∧ (fun _ => some 0) c = some v) ∧
    ¬ ([0, 0] : List Nat).length ≤ 1 :=
  ⟨by decide, by decide⟩

/-! ### The 216 legacy cases, decided -/

/-- All lists of length `n` over `0, ..., k - 1`. -/
def tuples (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range k).flatMap fun a => (tuples k n).map (a :: ·)

/-- Joint fibre constancy of `q` under `(c, side)` on the domain `0, 1, 2`, as a Bool check. -/
def jointConst (c q side : List Nat) : Bool :=
  [0, 1, 2].all fun i => [0, 1, 2].all fun j =>
    !(c.getD i 0 == c.getD j 0 && side.getD i 0 == side.getD j 0) || q.getD i 0 == q.getD j 0

/-- Independent brute force: the least `bits ≤ 2` for which some assignment of side values
below `2^bits` makes `q` jointly fibre constant (`3` if none). -/
def bruteMin (c q : List Nat) : Nat :=
  if (tuples 1 3).any (jointConst c q) then 0
  else if (tuples 2 3).any (jointConst c q) then 1
  else if (tuples 4 3).any (jointConst c q) then 2 else 3

/-- The legacy exhaustive check: for all `2^3` summaries and `3^3` questions on a three-point
domain, `minSideBits` equals the brute-force minimum. -/
theorem exhaustive_216 :
    (tuples 2 3).length * (tuples 3 3).length = 216 ∧
    ((tuples 2 3).all fun c => (tuples 3 3).all fun q =>
      minSideBits [0, 1, 2] (fun i => c.getD i 0) (fun i => q.getD i 0) == bruteMin c q) = true := by
  decide

end SideRecordMinimum
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/BornObserver/DiagonalRetraction.lean`
````lean
import WitnessedDifference.ShadowPhaseBlindDescent

/-!
# Diagonal retraction on a stated carrier (Milestone 4, slice 1; DER-12400)

Carrier, stated: square matrices `Fin n → Fin n → GaussInt` over the Gaussian integers
`Z[i]` of `WitnessedDifference.ClassicalCorner`, and population vectors `Fin n → GaussInt`.
No division is used. Every average is written as a sum with its count `|G|^n` kept beside it.

Maps:
* `dephase rho` reads the diagonal of `rho` (matrix to population vector).
* `incl p` is the diagonal matrix of `p` (population vector to matrix).
* `cexp rho = incl (dephase rho)` keeps the diagonal and sets every off-diagonal entry to zero.

What is proved:
1. Retraction: `dephase (incl p) = p` (`dephase_incl`), so `cexp` is idempotent (`cexp_idem`),
   fixes exactly the diagonal matrices (`cexp_eq_self_iff`), keeps each diagonal entry
   (`cexp_diag`, hence the trace) and keeps Hermitian matrices Hermitian (`cexp_hermitian`).
2. Conditional-expectation laws: `cexp` is additive (`cexp_add`), commutes with diagonal
   multiplication on both sides (`cexp_bimodule`), and is unchanged by conjugation with any
   diagonal unitary of `Z[i]` (`cexp_phase_invariant`).
3. Positivity: with `quadRe rho v = Re sum_jk conj(v_j) rho_jk v_k`, a matrix whose form is
   nonnegative has nonnegative real diagonal parts (`pos_diag_nonneg`), and `cexp` keeps
   that positivity (`cexp_pos`): `quadRe (cexp rho) v = sum_j |v_j|^2 Re rho_jj`
   (`quadRe_cexp`).
4. Normalization explicit: the sum of `D rho D*` over the `|G|^n` diagonal unitaries from a
   declared phase list `G` (DER-263, `phase_average_dephases`) is `|G|^n * cexp rho`
   entrywise (`phase_sum_eq_scaled_cexp`). For a nonempty list the phase sum determines
   `cexp rho` (`phase_sum_determines_cexp`); the empty list, which also satisfies the
   `PhaseList` fields, gives the zero sum for every matrix (`empty_phase_sum_zero`) and so
   does not (`empty_phase_list_loses_cexp`).

What is not proved, with a fixture for each:
* `dephase` has no left inverse on `2 x 2` matrices (`dephase_no_left_inverse`): the
  amplitude-to-population report loses the off-diagonal entries and is not inverted here.
* Dynamics need not descend: conjugation by the integer Hadamard `[[1,1],[1,-1]]` has no
  population map `f` with `dephase (H rho H) = f (dephase rho)` for all `rho`
  (`hadamard_dynamics_not_descend`); the inputs `[[1,1],[1,1]]` and `I` share the
  population `(1,1)` and go to `(4,0)` and `(2,2)`.

Not carried here: the Gaussian rationals (division by `|G|^n`), the Born reading of the
diagonal, any claim about measurement, and dimension-free statements beyond the `n` of each
theorem. No minimum or bound is claimed.
-/

namespace BornObserver.DiagonalRetraction

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.ShadowPhaseBlindDescent

/-- Matrices over `Z[i]`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → GaussInt

/-- The zero of `Z[i]`. -/
def gzero : GaussInt := ⟨0, 0⟩

/-- Addition on `Z[i]`. -/
def gadd (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩

/-- Read the diagonal: matrix to population vector. -/
def dephase {n : Nat} (rho : Mat n) : Fin n → GaussInt := fun j => rho j j

/-- The diagonal matrix of a population vector. -/
def incl {n : Nat} (p : Fin n → GaussInt) : Mat n := fun j k => if j = k then p j else gzero

/-- Keep the diagonal, set every off-diagonal entry to zero. -/
def cexp {n : Nat} (rho : Mat n) : Mat n := incl (dephase rho)

/-- Entrywise sum of matrices. -/
def madd {n : Nat} (rho sigma : Mat n) : Mat n := fun j k => gadd (rho j k) (sigma j k)

/-- `diag(a) * rho * diag(b)`, written entrywise. -/
def sandwich {n : Nat} (a b : Fin n → GaussInt) (rho : Mat n) : Mat n :=
  fun j k => GaussInt.mul (GaussInt.mul (a j) (rho j k)) (b k)

/-- Hermitian: `rho_kj = conj rho_jk`. -/
def Hermitian {n : Nat} (rho : Mat n) : Prop := ∀ j k, rho k j = GaussInt.conj (rho j k)

/-- The real part of `sum_jk conj(v_j) rho_jk v_k`. -/
def quadRe {n : Nat} (rho : Mat n) (v : Fin n → GaussInt) : Int :=
  fsum n (fun j => fsum n (fun k =>
    (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho j k)) (v k)).re))

/-- Nonnegative form on every test vector of `Z[i]^n`. -/
def PosRe {n : Nat} (rho : Mat n) : Prop := ∀ v, 0 ≤ quadRe rho v

theorem cexp_apply {n : Nat} (rho : Mat n) (j k : Fin n) :
    cexp rho j k = if j = k then rho j j else gzero := rfl

/-! ## 1. Retraction -/

/-- `dephase` is a retraction of `incl`. -/
theorem dephase_incl {n : Nat} (p : Fin n → GaussInt) : dephase (incl p) = p := by
  funext j; simp [dephase, incl]

/-- `cexp` keeps every diagonal entry (hence the trace). -/
theorem cexp_diag {n : Nat} (rho : Mat n) (j : Fin n) : cexp rho j j = rho j j := by
  simp [cexp_apply]

/-- `cexp` fixes diagonal matrices. -/
theorem cexp_incl {n : Nat} (p : Fin n → GaussInt) : cexp (incl p) = incl p := by
  unfold cexp; rw [dephase_incl]

/-- `cexp` is idempotent. -/
theorem cexp_idem {n : Nat} (rho : Mat n) : cexp (cexp rho) = cexp rho := cexp_incl _

/-- The fixed points of `cexp` are exactly the diagonal matrices. -/
theorem cexp_eq_self_iff {n : Nat} (rho : Mat n) :
    cexp rho = rho ↔ ∀ j k, j ≠ k → rho j k = gzero := by
  constructor
  · intro h j k hjk
    rw [← h, cexp_apply, if_neg hjk]
  · intro h
    funext j k
    rw [cexp_apply]
    by_cases hjk : j = k
    · rw [if_pos hjk, hjk]
    · rw [if_neg hjk, h j k hjk]

/-- `cexp` keeps Hermitian matrices Hermitian. -/
theorem cexp_hermitian {n : Nat} (rho : Mat n) (h : Hermitian rho) : Hermitian (cexp rho) := by
  intro j k
  rw [cexp_apply, cexp_apply]
  by_cases hjk : j = k
  · subst hjk; rw [if_pos rfl]; exact h j j
  · rw [if_neg (fun e => hjk e.symm), if_neg hjk]; rfl

/-! ## 2. Conditional-expectation laws -/

theorem cexp_add {n : Nat} (rho sigma : Mat n) :
    cexp (madd rho sigma) = madd (cexp rho) (cexp sigma) := by
  funext j k
  simp only [madd, cexp_apply]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, gadd, gzero]

/-- `cexp (diag a * rho * diag b) = diag a * cexp rho * diag b`. -/
theorem cexp_bimodule {n : Nat} (a b : Fin n → GaussInt) (rho : Mat n) :
    cexp (sandwich a b rho) = sandwich a b (cexp rho) := by
  funext j k
  simp only [sandwich, cexp_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [if_neg hjk, gzero, GaussInt.mul]
    simp [Int.mul_zero, Int.zero_mul]

/-- `z r conj z = r` for a unit `z` of `Z[i]`. -/
theorem unit_conj_cancel (z r : GaussInt) (hz : GaussInt.norm z = 1) :
    GaussInt.mul (GaussInt.mul z r) (GaussInt.conj z) = r := by
  cases z with
  | mk a b =>
  cases r with
  | mk x y =>
  simp only [GaussInt.norm] at hz
  have hre : (a * x - b * y) * a - (a * y + b * x) * -b = x * (a * a + b * b) := by int_ring
  have him : (a * x - b * y) * -b + (a * y + b * x) * a = y * (a * a + b * b) := by int_ring
  simp only [GaussInt.mul, GaussInt.conj]
  rw [hre, him, hz, Int.mul_one, Int.mul_one]

/-- Conjugating by a diagonal unitary of `Z[i]` does not change `cexp`. -/
theorem cexp_phase_invariant {n : Nat} (g : Fin n → GaussInt) (hg : ∀ j, GaussInt.norm (g j) = 1)
    (rho : Mat n) : cexp (dconj g rho) = cexp rho := by
  funext j k
  simp only [cexp_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]; exact unit_conj_cancel (g j) (rho j j) (hg j)
  · rw [if_neg hjk, if_neg hjk]

/-! ## 3. Positivity -/

/-- The unit vector at `i`. -/
def unitVec {n : Nat} (i : Fin n) : Fin n → GaussInt := fun j => if j = i then ⟨1, 0⟩ else gzero

theorem quadRe_unitVec {n : Nat} (rho : Mat n) (i : Fin n) : quadRe rho (unitVec i) = (rho i i).re := by
  unfold quadRe
  have hterm : ∀ j k, (GaussInt.mul (GaussInt.mul (GaussInt.conj (unitVec i j)) (rho j k))
      (unitVec i k)).re = if j = i then (if k = i then (rho j k).re else 0) else 0 := by
    intro j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [unitVec, hj, hk, gzero, GaussInt.mul, GaussInt.conj]
  have hinner : ∀ j, fsum n (fun k => (GaussInt.mul (GaussInt.mul (GaussInt.conj (unitVec i j))
      (rho j k)) (unitVec i k)).re) = if j = i then (rho j i).re else 0 := by
    intro j
    rw [fsum_congr (hterm j)]
    by_cases hj : j = i
    · simp only [if_pos hj]; exact fsum_pick n i (fun k => (rho j k).re)
    · simp only [if_neg hj]; exact fsum_zero n _ (fun _ => rfl)
  rw [fsum_congr hinner]
  exact fsum_pick n i (fun j => (rho j i).re)

/-- A nonnegative form has nonnegative real diagonal parts. -/
theorem pos_diag_nonneg {n : Nat} (rho : Mat n) (h : PosRe rho) (i : Fin n) : 0 ≤ (rho i i).re := by
  have := h (unitVec i); rwa [quadRe_unitVec] at this

/-- `conj(z) r z` has real part `|z|^2 Re r`. -/
theorem conj_mul_mul_re (z r : GaussInt) :
    (GaussInt.mul (GaussInt.mul (GaussInt.conj z) r) z).re = GaussInt.norm z * r.re := by
  cases z; cases r; simp only [GaussInt.mul, GaussInt.conj, GaussInt.norm]; int_ring

theorem quadRe_cexp {n : Nat} (rho : Mat n) (v : Fin n → GaussInt) :
    quadRe (cexp rho) v = fsum n (fun j => GaussInt.norm (v j) * (rho j j).re) := by
  unfold quadRe
  apply fsum_congr
  intro j
  have hterm : ∀ k, (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (cexp rho j k)) (v k)).re =
      if k = j then (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho k k)) (v k)).re else 0 := by
    intro k
    rw [cexp_apply]
    by_cases hk : k = j
    · subst hk; simp
    · rw [if_neg (fun e => hk e.symm), if_neg hk]
      simp [gzero, GaussInt.mul, GaussInt.conj]
  rw [fsum_congr hterm, fsum_pick n j (fun k =>
    (GaussInt.mul (GaussInt.mul (GaussInt.conj (v j)) (rho k k)) (v k)).re)]
  exact conj_mul_mul_re (v j) (rho j j)

/-- `cexp` keeps positivity. -/
theorem cexp_pos {n : Nat} (rho : Mat n) (h : PosRe rho) : PosRe (cexp rho) := by
  intro v
  rw [quadRe_cexp]
  exact fsum_nonneg n _ (fun j => Int.mul_nonneg (gaussian_norm_nonneg (v j)) (pos_diag_nonneg rho h j))

/-! ## 4. The phase sum, with its count explicit -/

theorem phase_sum_eq_scaled_cexp (G : PhaseList) (n : Nat) (rho : Mat n) (j k : Fin n) :
    fnSum G.elems n (fun g => (dconj g rho j k).re) =
      (G.elems.length : Int) ^ n * (cexp rho j k).re ∧
    fnSum G.elems n (fun g => (dconj g rho j k).im) =
      (G.elems.length : Int) ^ n * (cexp rho j k).im := by
  obtain ⟨hre, him⟩ := phase_average_dephases G n rho j k
  rw [hre, him, cexp_apply]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk, if_pos hjk, hjk]; exact ⟨rfl, rfl⟩
  · rw [if_neg hjk, if_neg hjk, if_neg hjk]; simp [gzero]

theorem count_ne_zero (G : PhaseList) (hG : G.elems ≠ []) (n : Nat) :
    (G.elems.length : Int) ^ n ≠ 0 := by
  have hl : 0 < G.elems.length := List.length_pos_iff.mpr hG
  have hp : 0 < G.elems.length ^ n := Nat.pow_pos hl
  rw [← Int.natCast_pow]; omega

/-- For a nonempty declared phase list, the phase sums determine `cexp rho`. -/
theorem phase_sum_determines_cexp (G : PhaseList) (hG : G.elems ≠ []) (n : Nat) (rho sigma : Mat n)
    (h : ∀ j k, fnSum G.elems n (fun g => (dconj g rho j k).re) =
        fnSum G.elems n (fun g => (dconj g sigma j k).re) ∧
      fnSum G.elems n (fun g => (dconj g rho j k).im) =
        fnSum G.elems n (fun g => (dconj g sigma j k).im)) :
    cexp rho = cexp sigma := by
  funext j k
  obtain ⟨h1, h2⟩ := h j k
  obtain ⟨r1, i1⟩ := phase_sum_eq_scaled_cexp G n rho j k
  obtain ⟨r2, i2⟩ := phase_sum_eq_scaled_cexp G n sigma j k
  have hc := count_ne_zero G hG n
  have hre := Int.eq_of_mul_eq_mul_left hc (r1.symm.trans (h1.trans r2))
  have him := Int.eq_of_mul_eq_mul_left hc (i1.symm.trans (h2.trans i2))
  revert hre him
  cases cexp rho j k; cases cexp sigma j k
  intro hre him; simp only at hre him; rw [hre, him]

/-- The empty list also meets the `PhaseList` fields. -/
def emptyPhases : PhaseList := ⟨[], rfl, rfl, fun _ h => nomatch h⟩

/-- With the empty list every phase sum is zero (for `n ≥ 1`). -/
theorem empty_phase_sum_zero (n : Nat) (rho : Mat (n + 1)) (j k : Fin (n + 1)) :
    fnSum emptyPhases.elems (n + 1) (fun g => (dconj g rho j k).re) = 0 ∧
    fnSum emptyPhases.elems (n + 1) (fun g => (dconj g rho j k).im) = 0 := by
  obtain ⟨hre, him⟩ := phase_sum_eq_scaled_cexp emptyPhases (n + 1) rho j k
  rw [hre, him]
  have h0 : ((emptyPhases.elems.length : Nat) : Int) ^ (n + 1) = 0 := by
    show (0 : Int) ^ (n + 1) = 0
    rw [Int.pow_succ, Int.mul_zero]
  rw [h0, Int.zero_mul, Int.zero_mul]; exact ⟨rfl, rfl⟩

/-- So the nonempty term in `phase_sum_determines_cexp` cannot be dropped. -/
theorem empty_phase_list_loses_cexp :
    ∃ rho sigma : Mat 1,
      (∀ j k, fnSum emptyPhases.elems 1 (fun g => (dconj g rho j k).re) =
          fnSum emptyPhases.elems 1 (fun g => (dconj g sigma j k).re) ∧
        fnSum emptyPhases.elems 1 (fun g => (dconj g rho j k).im) =
          fnSum emptyPhases.elems 1 (fun g => (dconj g sigma j k).im)) ∧
      cexp rho ≠ cexp sigma := by
  refine ⟨fun _ _ => ⟨1, 0⟩, fun _ _ => gzero, ?_, ?_⟩
  · intro j k
    obtain ⟨a1, b1⟩ := empty_phase_sum_zero 0 (fun _ _ => ⟨1, 0⟩) j k
    obtain ⟨a2, b2⟩ := empty_phase_sum_zero 0 (fun _ _ => gzero) j k
    exact ⟨a1.trans a2.symm, b1.trans b2.symm⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    rw [cexp_diag, cexp_diag] at this
    exact absurd (congrArg GaussInt.re this) (by decide)

/-! ## Fixtures: what the retraction does not give -/

/-- `[[1,1],[1,1]]`. -/
def onesG : Mat 2 := fun _ _ => ⟨1, 0⟩
/-- `I`. -/
def idG : Mat 2 := fun j k => if j = k then ⟨1, 0⟩ else gzero

theorem ones_id_same_population : dephase onesG = dephase idG := by
  funext j; simp [dephase, onesG, idG]

theorem ones_ne_id : onesG ≠ idG := by
  intro h
  have := congrFun (congrFun h 0) 1
  exact absurd this (by decide)

/-- The population report has no left inverse on `2 x 2` matrices. -/
theorem dephase_no_left_inverse : ¬ ∃ s : (Fin 2 → GaussInt) → Mat 2, ∀ rho, s (dephase rho) = rho := by
  intro ⟨s, hs⟩
  apply ones_ne_id
  rw [← hs onesG, ← hs idG, ones_id_same_population]

/-- Matrix product over `Z[i]`. -/
def mmulG {n : Nat} (A B : Mat n) : Mat n := fun j k =>
  ⟨fsum n (fun l => (GaussInt.mul (A j l) (B l k)).re),
   fsum n (fun l => (GaussInt.mul (A j l) (B l k)).im)⟩

/-- The integer Hadamard `[[1,1],[1,-1]]` (symmetric and real, so `H* = H`). -/
def hadG : Mat 2 := fun j k => if j.val = 1 ∧ k.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩

/-- `H rho H`. -/
def adH (rho : Mat 2) : Mat 2 := mmulG (mmulG hadG rho) hadG

theorem adH_ones_population : dephase (adH onesG) = fun j => if j.val = 0 then ⟨4, 0⟩ else gzero := by
  funext j; revert j; decide

theorem adH_id_population : dephase (adH idG) = fun _ => ⟨2, 0⟩ := by
  funext j; revert j; decide

/-- Hadamard conjugation does not descend to any map on populations. -/
theorem hadamard_dynamics_not_descend :
    ¬ ∃ f : (Fin 2 → GaussInt) → (Fin 2 → GaussInt), ∀ rho, dephase (adH rho) = f (dephase rho) := by
  intro ⟨f, hf⟩
  have h1 := hf onesG
  have h2 := hf idG
  rw [ones_id_same_population, adH_ones_population] at h1
  rw [adH_id_population, ← h1] at h2
  have := congrFun h2 0
  exact absurd this (by decide)

end BornObserver.DiagonalRetraction
````
~~~~

</details>

## Public response

## 1. Existing result reused

**A clock measurement and an interference measurement answer different questions.** To tell two calibrated histories apart using the clock alone, test whether the returned clock is in the state predicted for the shorter history. To measure interference, leave the clock unread, recombine the paths, and count the two output ports while changing a reference phase. For a pure clock, the same overlap determines both predictions. For a mixed clock, loss of fringe contrast need not leave any path information accessible in the clock.

The repository already supplies the transport part of this result. The proposed addition is the map from that transport to a prepared clock and two specified measurements.

| Source | Result reused | Evidence · Role |
|---|---|---|
| `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/PathAction.lean` — `pathPhase_eq_pow_action`, `phase_of_action_mod`, `phase_forgets_action` | A supplied generator turns an additive count into a product of phases. The phase need not retain the count. | CHECKED against supplied source · STRUCTURAL RESULT |
| Same SHA, `lean4/WitnessedDifference/QuadraticPathSum.lean` — `gauss`, `gi_turn`, `iph`, `iph_add`; `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` — `walkPhase`, `relative_phase_eq_loop_tally` | Gaussian integer pairs support exact quarter-turns. On two common-ended walks, the phase of the second is the loop multiplier times the phase of the first, with the loop taken as second followed by formal reverse of first. | CHECKED · STRUCTURAL RESULT |
| Same SHA, `lean4/BornObserver/DiagonalRetraction.lean` — `ones_id_same_population`, `adH_ones_population`, `adH_id_population`, `hadamard_dynamics_not_descend` | Equal input diagonals can give different output diagonals after recombination. Below, the identical- and orthogonal-record controls realize exactly the module’s two matrices, up to normalization. The module does not assign Born probabilities. | CHECKED · STRUCTURAL RESULT |
| Same SHA, `lean4/SideRecordMinimum.lean` — `side_bits_iff`, `tableDecoder` | Once classical records exist, this prices exact profile recovery on a finite list, among deterministic fixed-width side encoders with a shared unpriced table. It does not assign an inner product to the records. | CHECKED · STRUCTURAL RESULT |

G01 supplies the scoped duration and signal calculation. G07’s review of `40baab7b09c37182eba90b447afddadae48c2daa:lean4/Reasoning/WalkHolonomy.lean`, especially `reunion_tallies`, distinguishes the \(40,2\) integer fixture from physical calibration. These are supplied review texts, not fresh inspections of that revision. The physical overlap law is established work: see [Zych, Costa, Pikovski and Brukner, *Quantum interferometric visibility as a witness of general relativistic proper time*](https://arxiv.org/abs/1105.4531). The proposed contribution is an Omega interface and its controls, not a new visibility law.

## 2. Precise missing connection

`walkPhase` returns one carrier element. A readable two-level clock needs a **relative phase between populated energy levels**, a reference against which to measure it, and a law assigning outcome probabilities. Putting a nontrivial walk phase on the only occupied level changes no clock-only outcome. It can still shift a path fringe.

The proposed connection uses `walkPhase` as the excited-level entry of a diagonal unitary, not as the clock reading or the visibility. It takes the inner product *after* evolving the chosen state. The decoder receives measurement outcomes, not the walk identifier.

**Which durations enter.** The following uses G01’s stationary spacetime and light path as **ASSUMED · PHYSICAL BENCHMARK** terms, not as a foundation for occurring. Write \(\tau_i(t)=N_it+\beta_i\), \(i=P,M\). The woman dwells on the planet; the man stays aboard Ship 1.

| Case | Planet dwell | Corresponding stationary ship duration | Full reunion readings, planet traveller; ship man |
|---|---:|---:|---|
| V, \(R=N_M/N_P=175{,}320\) | \(2\) h | \(40\) Julian years \(=350{,}640\) h | \(2\,\mathrm h+T_P;\quad350{,}640\,\mathrm h+T_M\) |
| H, \(R=20\) | \(2\) h | \(40\) h | \(2\,\mathrm h+T_P;\quad40\,\mathrm h+T_M\) |

For reception on \([t_a,t_b]\) and steady propagation delay \(\mathcal T\), the ship emission interval is \([\tau_M(t_a-\mathcal T),\tau_M(t_b-\mathcal T)]\). Its length uses \(R\); its placement uses the offset \(\beta_M-R\beta_P-N_M\mathcal T\). It is not the interval of an interferometer by virtue of appearing on camera.

The finite clock example below uses **H’s dwell durations** in an ideal coherent analogue: internal evolution is active only in the two dwell windows, with travel and control phases separately accounted for. For an always-running clock at reunion, the difference to insert is \(38\,\mathrm h+T_M-T_P\) in H, or \(350{,}638\,\mathrm h+T_M-T_P\) in V. Two transported people are not the arms of a prepared coherent system.

## 3. Exact statement and inputs, with explicit `Terms`

| Terms | Status and contribution |
|---|---|
| Duration calibration | **CHOSEN:** active intervals, proper-time unit, and in the finite model a scale \(q=2\,\mathrm h\) per tally unit. **FORCED_FROM(scale, selected walk weights):** active durations \(q\) and \(20q\). Calibration on other histories is **OWED**. A formal reverse subtracts a tally; it is not backward aging. |
| Clock and energy scale | **CHOSEN:** clock space \(\mathbb C^2\), orthonormal levels \(|g\rangle,|e\rangle\), \(\hbar>0\), constant \(H=\Delta E\,|e\rangle\langle e|\), \(\Delta E>0\). The energy zero is a separate choice from the gap that controls ticking. |
| Preparation and records | **CHOSEN:** balanced coherent paths, initial clock density matrix \(\rho\) independent of path, no other uncontrolled marker or loss. For the four controls, \(\rho=|s\rangle\langle s|\), with \(|s\rangle=(|g\rangle+|e\rangle)/\sqrt2\) or \(|s\rangle=|e\rangle\). The evolved clock itself is the record. |
| Offsets, phases, boundary terms | **CHOSEN:** independent path reference \(\phi\), including calibrated propagation and pulse contributions. Clock origins do not set \(\phi\). An added common endpoint difference \(b(v)-b(u)\) cancels in the difference of common-ended tallies; it supplies neither a gap nor a rate law. Adding \(E_0I\) to \(H\) shifts the clock contribution to fringe phase by \(-E_0\Delta\tau/\hbar\), not its visibility. |
| Measurement and weighting | **CHOSEN:** the projectors below, Born weighting, and separate preparations for the different settings. **FORCED_FROM(state, evolution, projectors, Born weighting):** the outcome distributions. Exact probabilities in the calculations are not measured frequencies. |
| Classical delivery | **CHOSEN** if a port result is sent: retain port sign and trial setting; use a shared setting schedule and codebook \(+\mapsto0,-\mapsto1\), with an in-order inverse decoder. A throughput bound \(\mathcal B\) is in usable bits per receiving-clock second, e.g. planet proper seconds. A task requiring \(L\) transmitted bits needs \(T\ge L/\mathcal B\) on those terms, counting informative timing, endings, silence and other side channels or fixing them independently. Source age sets neither \(L\) nor \(\mathcal B\). |
| Phenomenal identification | **OWED:** a link from a present exercise of distinguishing to its particular manner. No such link is in the state, Hamiltonian, or decoder. |

**Readout theorem — PROVED on paper · STRUCTURAL RESULT; application conditional · PHYSICAL BENCHMARK.** Let \(\Delta\tau=\tau_2-\tau_1\), with both \(\tau_j\) active proper durations. Put
\[
 U_j=U(\tau_j)=e^{-iH\tau_j/\hbar}
   =|g\rangle\langle g|+e^{-i\Delta E\tau_j/\hbar}|e\rangle\langle e|,
 \qquad
 \gamma=\operatorname{Tr}(\rho U_1^\dagger U_2).
\]
Apply \(U_j\) conditional on path \(j\), put \(e^{i\phi}\) on path 2, and measure the path in \(|\pm\rangle=(|1\rangle\pm|2\rangle)/\sqrt2\). Then
\[
 P_\pm(\phi)=\tfrac12[1\pm\operatorname{Re}(e^{i\phi}\gamma)],
 \qquad V=\frac{P_{+,\max}-P_{+,\min}}{P_{+,\max}+P_{+,\min}}=|\gamma|
\]
for a scan of \(\phi\). For pure input put \(|r_j\rangle=U_j|s\rangle\). The clock-only measurement
\[
 M_1=|r_1\rangle\langle r_1|,\qquad M_\perp=I-M_1
\]
returns “matches history 1” with probabilities **\(1\) on history 1 and \(V^2\) on history 2**. This compares alternative preparations without handing the decoder a path tag. In a coherent run it is not evidence that one particular arm was taken.

## 4. Proof or counterexample

For pure input the joint state just before path readout is
\[
 |\Psi\rangle=(|1\rangle|r_1\rangle+e^{i\phi}|2\rangle|r_2\rangle)/\sqrt2 .
\]
Projection onto a port leaves the unnormalized clock vector \((|r_1\rangle\pm e^{i\phi}|r_2\rangle)/2\). Its squared norm gives \(P_\pm\) with \(\gamma=\langle r_1|r_2\rangle\). Linearity in \(\rho\) gives the trace expression. Scanning the reference phase gives extrema \((1\pm|\gamma|)/2\); projecting the clock onto \(r_1\) gives the stated clock test. For balanced energy preparation,
\[
 \gamma=\frac{1+e^{-i\Delta E\Delta\tau/\hbar}}2,\qquad
 \boxed{V=\left|\cos\!\left(\frac{\Delta E\Delta\tau}{2\hbar}\right)\right|}.
\]

Thus orthogonal pure clock states can be distinguished in one trial; intermediate overlap gives statistical discrimination; states on the same ray give identical clock-only distributions for every measurement. More precisely, with equal priors, among all two-outcome clock measurements the best correct-label probability is \((1+\sqrt{1-V^2})/2\). Indeed, for \(\sigma_j=|r_j\rangle\langle r_j|\) and effect \(0\le F\le I\) reporting label 1, success is \([1+\operatorname{Tr}F(\sigma_1-\sigma_2)]/2\). On the span of two linearly independent states the difference has trace zero and determinant \(-(1-V^2)\); project onto its positive eigenspace. For coincident rays the difference vanishes.

### Worked example: the same two durations, four controls

Take the H pair \((\tau_1,\tau_2)=(q,20q)\). Choose a gap by \(\Delta E q/\hbar=k\pi/2\). The excited-level phase per tick is \(z_k=(-i)^k\); on an integer walk of tally \(n\) its phase is `iph` with generator \(z_k\), turn length four and exponent \(n\). Four is a turn length, not necessarily the least one. By `relative_phase_eq_loop_tally`, the multiplier is \(p=z_k^{20-1}\). For balanced input \(\gamma=(1+p)/2\); for excited input \(\gamma=p\).

**Exact paper receipt — CHECKED arithmetic · STRUCTURAL RESULT.** The last column is for the clock projector \(M_1\), not a path port.

| Control | \(k\) | \(p\) | \(\gamma\) | \(P_+(0)\) | \(P_+(\pi/2)\) | \(V\) | \(\Pr(M_1\mid 2)\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Identical clock records, balanced input | 4 | \(1\) | \(1\) | \(1\) | \(1/2\) | \(1\) | \(1\) |
| Orthogonal clock records, balanced input | 2 | \(-1\) | \(0\) | \(1/2\) | \(1/2\) | \(0\) | \(0\) |
| Intermediate overlap, balanced input | 1 | \(i\) | \((1+i)/2\) | \(3/4\) | \(1/4\) | \(1/\sqrt2\) | \(1/2\) |
| Energy eigenstate \(|e\rangle\) | 1 | \(i\) | \(i\) | \(1/2\) | \(0\) | \(1\) | \(1\) |

For instance, \((-i)^{19}=i\). In the intermediate row the clock accepts history 1 on all trials prepared on arm 1, but also on half the trials prepared on arm 2. In the eigenstate row the *same* phase \(i\) shifts the fringe without recording the arm in the clock. Thus a non-unit phase is insufficient for a readable clock **even on the two-route codebook**.

There are two useful checks on what is retained:

* At \(\phi=0\), twice the reduced path density is `onesG` in the identical row and `idG` in the orthogonal row. The repository’s integer Hadamard gives diagonals \((4,0)\) and \((2,2)\); dividing by four accounts for both density and beam-splitter normalization and gives the stated ports.
* Reporting \(P_+(0)\) alone merges the orthogonal and eigenstate rows. Reporting both calibrated quadratures permits the decoder
  \[
  V^2=(2P_+(0)-1)^2+(1-2P_+(\pi/2))^2.
  \]
  This recovers squared visibility from **two probability values**, not from two single-trial bits. The failure of the first report is relative to that report; copying a tally is likewise not copying a full record.

**Strongest specific objection — REFUTED · PHYSICAL BENCHMARK:** zero visibility need not mean that a reader can learn the arm from the accessible clock. Keep the half-turn of the orthogonal row but prepare \(\rho=I/2\). Then \(\gamma=(1-1)/2=0\), yet \(U_1\rho U_1^\dagger=U_2\rho U_2^\dagger=I/2\). Every clock-only measurement has identical statistics on the two histories. The purity and access terms do real work. A classical bit count answers neither readout question.

## 5. Actual verification evidence

Below is proposed Lean 4.33 code using a pinned core-only repository import, with no Mathlib import. The candidate checks compute the two ports from **sums of evolved amplitudes**, separately from computing the overlap. No preassigned visibility, target answer or route label is supplied to a port calculation.

```lean
import WitnessedDifference.QuadraticPathHolonomy

namespace T04Clock

open OmegaCodex.Reasoning
open WitnessedDifference.QuadraticPathSum (gauss iph)
open WitnessedDifference.QuadraticPathHolonomy (walkPhase relative_phase_eq_loop_tally)

abbrev GI := Int × Int
abbrev Vec := GI × GI

-- One tally unit is two active hours on these selected arms.
def G : WalkHolonomy.Graph 2 2 where
  src := fun _ => 0
  tgt := fun _ => 1
  w := fun e => if e.val = 0 then 1 else 20

def arm (e : Fin 2) : WalkHolonomy.Walk G 0 1 :=
  WalkHolonomy.Walk.fwd (G := G) e (WalkHolonomy.Walk.nil 1)

def tickPhase (k : Nat) : GI := gauss.pow (0, -1) k

def armPhase (k : Nat) (e : Fin 2) : GI :=
  walkPhase gauss.toPhaseCarrier (tickPhase k) 4 G (arm e)

theorem turns :
    gauss.pow (tickPhase 4) 4 = gauss.one ∧
    gauss.pow (tickPhase 2) 4 = gauss.one ∧
    gauss.pow (tickPhase 1) 4 = gauss.one := by decide

theorem transport (k : Nat) (ht : gauss.pow (tickPhase k) 4 = gauss.one) :
    armPhase k 1 =
      gauss.mul (iph gauss.toPhaseCarrier (tickPhase k) 4 19) (armPhase k 0) := by
  have h := relative_phase_eq_loop_tally gauss.toPhaseCarrier (tickPhase k) 4
    (by decide) ht G (arm 1) (arm 0)
  have hd : WalkHolonomy.Walk.tally
      (WalkHolonomy.Walk.append (arm 1) (WalkHolonomy.Walk.reverse (arm 0))) = 19 := by
    rw [WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse] <;> decide
  rw [hd] at h
  exact h

structure Terms where
  quarterTurns : Nat
  excitedOnly : Bool

-- Unnormalized vectors: their squared norms N are kept in the receipt.
def state (t : Terms) (e : Fin 2) : Vec :=
  (if t.excitedOnly then (0, 0) else (1, 0), armPhase t.quarterTurns e)

def starGI (a : GI) : GI := (a.1, -a.2)
def absSq (a : GI) : Int := a.1 * a.1 + a.2 * a.2

def dotGI (a b : Vec) : GI :=
  gauss.add (gauss.mul (starGI a.1) b.1) (gauss.mul (starGI a.2) b.2)

-- Direct port numerator for phase u; use -u for the minus port.
def port (a b : Vec) (u : GI) : Int :=
  absSq (gauss.add a.1 (gauss.mul u b.1)) +
  absSq (gauss.add a.2 (gauss.mul u b.2))

-- N, N Re γ, N Im γ, N² V², then four port numerators over 4N.
def row (t : Terms) : List Int :=
  let a := state t 0
  let b := state t 1
  let s := dotGI a b
  [(dotGI a a).1, s.1, s.2, absSq s,
   port a b (1, 0), port a b (-1, 0), port a b (0, 1), port a b (0, -1)]

theorem four_controls :
    row ⟨4, false⟩ = [2, 2, 0, 4, 8, 0, 4, 4] ∧
    row ⟨2, false⟩ = [2, 0, 0, 0, 4, 4, 4, 4] ∧
    row ⟨1, false⟩ = [2, 1, 1, 2, 6, 2, 2, 6] ∧
    row ⟨1, true⟩  = [1, 0, 1, 1, 2, 2, 0, 4] := by decide

#print axioms transport
#print axioms four_controls

end T04Clock
```

**Receipt boundary.** CHECKED: the supplied `AGENTS.md`, the cited module excerpts, and the displayed paper arithmetic. PROVED on paper: the conditional measurement identities. The listing targets the finite transport and four rows, not the continuous matrix exponential or a physical apparatus. `CONTRIBUTING.md`, other applicable files outside the supplied text, and the live checkout: **NOT_INSPECTED**. Lean/kernel, Rust, shell commands, dependency prints and branch tests: **NOT RUN**. There is no new build output, checker hash or kernel dependency receipt. Repository integration: **NOT_IMPLEMENTED in this call**. No edits, pilot, delegation or repair calls. Spend, elapsed time and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

Jeremy’s target is naming **as the occurring distinguishing, including how it is present**, not labeling a supplied world. His example of sitting and being Jeremy is a **FIRST-PERSON ANCHOR · CHECKED as attributed**, not evidence for the Born weighting. His objection to AGI/ASI as undefined absolutes concerns the notions themselves; it is his position, not a theorem here. The “two ledgers” formulation was an assistant proposal; historical Track P was unattributed. Commentary attributed to Claude Fable 5.2 is not a repository receipt.

* **Main route P — ASSUMED · PHENOMENAL STARTING TERM.** In actually reading a port indication, take *this distinguishing, thus* as the starting term. A handle can refer back to that exercise; renaming it does not create another occurrence. Reading “the clock took arm 2” can occur without its assertion being accurate. One unit here means an undecomposed exercise in the stated model, not a numerical amount of presence.
* **Serious alternative U — CONJECTURE · BRIDGE CLAIM.** Give occurring distinction priority **in the order of specification**, not priority in physical time. Specify a change of operation first: retain the clock test but replace the phase reference, or retain the inscription but change the act from reading to recalling. The physical rule constrains the first replacement quantitatively. For U to improve on P here, a rule of replacement would also have to constrain an independently identifiable respect of the second exercise’s manner. That connection is **NOT_PROVED**.
* **Route D** would identify such a manner from terms not already given experiential meaning. A wholly unconstrained phenomenal predicate is **NOT_DERIVABLE_UNDER_STATED_TERMS** from these port statistics: changing its interpretation leaves every row intact. That formal observation is not evidence of actual philosophical zombies.

A presented absence, absence of a specified click in a monitored window, a missing receipt, and a proposed absence of experience are four different claims. Neither clock continuity nor joint-state coherence settles participation, particular character, or felt unity. Even gluing existence, unique reconstruction, connectedness and indecomposability require different structural terms.

**Stopping verdict:** the finite-model completion criterion is met on paper. The verification gate remains open; do not use the listing as a checked dependency. **One bounded next action:** at a separately authorized verification gate, check this single leaf against the pinned import and contribution rules, preserving its exact text and hash, toolchain, build output, dependency printouts and relevant test status. No change to Neon’s work is needed.

### Executive handoff

Jeremy, the useful measurement is a test against the clock state expected after the shorter history. With an orthogonal returned state it distinguishes the two histories in one trial. With intermediate overlap it gives evidence across trials. An energy eigenstate gives no clock-only evidence at all, even when its phase shifts the interference fringe.

The four controls use the same two active durations, two and forty hours. What changes is the energy gap or the preparation. Omega supplies the walk phases; the proposed adapter uses them to evolve the occupied levels and computes both ports from the resulting amplitudes. That is the connection worth checking. A flat fringe by itself is not a readable record: a mixed clock can give that fringe while being in the same state on both arms.

The paper calculation is complete; the Lean listing has not been run. Reading an outcome now is also distinct from participating in an earlier passage. Nothing in the clock test yet identifies the particular manner of that reading.