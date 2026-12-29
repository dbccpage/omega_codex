# T02_continuation_preservation — Continuation preservation

## Summary

**Question.** What additional message preserves the permitted next moves in the finite depth-two example?

**Recorded result.** With the tally available and one shared decoder, three continuation profiles require a ternary message, representable in two fixed bits.

**Review.** The lower bound is for these profiles, this decoder and the stated message cost. The construction is a paper result.

Manifest position 13 of 21. Model `gpt-6.2-astra`, effort `xhigh`, response `resp_02dc89098f2b5eea016aff669d10d487d2820971bd1ccf6d58`. The submitted prompt is 138899 UTF-8 bytes and the public reply is 16219 UTF-8 bytes.

| Original | SHA-256 |
| --- | --- |
| [Request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t02_continuation_preservation_request.json) | `1f5a10fa609d50ec86ffa67d50bfaf43db9c99f485972b86168e024850483a2b` |
| [Response envelope](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t02_continuation_preservation_response.json) | `da0013460b220394af5a10116609e55daa19096fb5326b2459a956da36474a04` |
| [Public output](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t02_continuation_preservation_output.md) | `a285191935622a231acac9eecf48cd98527d2f141965fc6def48cabb9a61e753` |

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
# TASK CONTEXT & MANDATORY RETURN CONTRACT (T02_continuation_preservation)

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
# ASSIGNED TARGET (T02_continuation_preservation)

2. A continuation-preservation theorem for retained records
Central question: Can two situations with the same present report support different later distinctions?
For one finite protocol, define a continuation profile:
\[ \Pi_k(s)= \bigl(\operatorname{result}(c,s)\bigr)_ {c\in\mathcal C_{\le k}}, \]where the continuations and horizon are specified before encoding. Include an explicit outcome for an unavailable operation.
The substantive target is a composition rule such as:
\[ s\sim_{k+1}t \quad\Longrightarrow\quad T_a(s)\sim_kT_a(t), \]where equivalence means agreement on the relevant continuation profiles.
Then connect that result to the existing minimum side-record theorem:
\[ b_{\min} = \left\lceil \log_2 \max_y \left|\{\Pi_k(s):q(s)=y\}\right| \right\rceil. \]The counting formula already exists generically. The new connection is between the actual operation semantics and the distinctions that a record must preserve.
If the encoder only sees an earlier observation, that restriction must remain in force. It cannot secretly see the later question or receive the target profile. SequentialRetention already provides machinery for that distinction. [SequentialRetention](https://github.com/dbccpage/omega_codex/blob/c2459e8700cea40e0d9287dcf48fd0f267dbc50c/lean4/WitnessedDifference/SequentialRetention.lean)
Completion criterion: One nonvisual worked protocol, its equivalence classes, an exact retention requirement, and a continuation that separates cases merged by the original report.
Stop condition: Do not generalize from the chosen continuation family to the irreducibility of experience.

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
### `experiments/gerunds_reunion_astra/G04_output.md`
````markdown
# G04 — Does the two-mark replay license a comparison with the source reading?

**Result: no, not from the file and the replay-reading alone.** Even granting that the right mark stands out for her with the left still present as foil, those inputs do not determine whether G02’s rule licenses concordance with his reading, licenses a crossing, or lacks a source premise altogether. This is a finite check of G03’s objection, not an observation of either traveller.

### Frozen task and terms

Use G02’s unchanged two-mark display. Fix left-to-left and right-to-right correspondence **before** considering which mark stands out. The file \(r_0\) says “one mark in each slot.” Hold both the file and her selective replay-reading \(w\) fixed. The task is to recover the verdict licensed by the **full stipulated premises** from the restricted input \(q=(r_0,w)\). No timing, provenance, or testimony varies in that input.

| Term | Admission and contribution |
|---|---|
| \(u\Vdash R\triangleright L\), and conversely | **CHOSEN** in G02; **ASSUMED — PHENOMENAL STARTING TERM**. In this exercise, right stands out with left still given as foil. Neither pointing right nor reporting both marks supplies this premise. |
| Three source cases, fixed alignment, \(w\Vdash R\triangleright L\), and restricted input \(q\) | **CHOSEN** finite test terms. Granting her the replay premise is stronger than granting her the bytes alone. |
| Verdict \(C\) (concordant), \(X\) (crossed), or \(N\) (no licensed comparison) | **FORCED_FROM**(G02’s rule, alignment, local premises in the row). \(N\) is not a mismatch. Reading concordance as agreement in one respect of *how* the distinction is present is G02’s **ASSUMED — BRIDGE CLAIM**. |
| Her access to his earlier selective premise | **OWED**. The reviewer’s ability to stipulate a row does not grant her that premise at reunion. |

### Executed finite check

**CHECKED — STRUCTURAL RESULT.** The host was an isolated truth table in this answer, enumerated by hand. These are all three source cases in the selected fixture:

| Source case | Input available to her | Verdict given the full premises | Reason |
|---|---|---|---|
| His left stood out with right still given | \((r_0,w)\) | \(X\) | His figure aligns with her foil. |
| His right stood out with left still given | \((r_0,w)\) | \(C\) | His figure aligns with her figure. |
| Identical literal \(r_0\); no originating page-reading stipulated in this case | \((r_0,w)\) | \(N\) | She has a reading, but there is no source reading to compare it with. |

The second row is the positive case: **given both exercised premises**, the rule licenses a definite comparison. The first two rows are already a counterexample to recovery from \(q\), even when an originating selective reading is granted in both. The literal row separately tests whether wording can supply a missing exercise.

There is one attained decoder input. The three possible deterministic decoder outputs on it are \(X,C,N\); each is correct on exactly one of the three rows. Thus an exact decoder through \(q\) is **REFUTED — STRUCTURAL RESULT** on this domain. This is a counterexample, not a timeout or failed search. She can reasonably abstain in every case; that does not recover the verdict licensed by the full premises. Nor does missing evidence imply absent experience.

**Reuse.** At `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`, `lean4/Reasoning/ReportDescent.lean`, `descends_iff_fibre_constant` already gives the decoder criterion: equal inputs must have equal target values. It settles the decoder question once the rows are supplied; it does not supply the selective exercises or identify a figure with felt prominence. The pilot adds only this application, not a theorem or module.

### Reproduction and evidence boundary

To reproduce by hand, write the target column in row order: \(X,C,N\). Beside it write each possible decoder column: \(X,X,X\); \(C,C,C\); \(N,N,N\). Compare entries row by row. None matches the target column.

Repository evidence was limited to the supplied pinned excerpt. Full source, `AGENTS.md`, and contribution instructions: **NOT_INSPECTED**. No repository host was used; no files were changed, no kernel build was run, and no model call was delegated. The rule is **NOT_IMPLEMENTED** by this pilot. Spend, elapsed time, and runtime configuration: unavailable.

### Executive handoff — KEEP the conditional rule; stop here

The strongest objection is to filling in the positive row: he could select right and truthfully describe both marks without left remaining present *as foil*. The table shows what follows **if** that local premise is given, not how she obtains it. Recovery through this fixed input is **NOT_DERIVABLE_UNDER_STATED_TERMS**; access by other means is **NOT_PROVED**, not ruled out.

**One next review decision:** ask Jeremy, for the concordant row alone, what licenses her use of “left was still given as foil *in his reading*.” If the only grounds are the unchanged file and her own look, keep concordance conditional and leave joint access **OWED**.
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
### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/SequentialRetention.lean`
````lean
/-!
# Sequential retention: a summary read together with a later report

Source: new statements, written for the Omega Engine synthesis of 2026-11-16 (project thread
"Prove the booked-phase certificate kernel"; research notes in the repository
`booked_phase_round0`, directory `omega_engine_synthesis/final`, document 01 section 3.3, Theorem
F4). The statement was proposed by a reviewer of that synthesis and checked there by an exhaustive
script; nothing is copied from a legacy repository. Lean 4.33 core only.

Neighbouring results on main, cited and not rebuilt:
* DER-209 `SideRecordMinimum` (`code_count_minimum`): the one-shot case. A summary that must
  answer the query alone needs as many codes as the query has values.
* DER-101 `WitnessedDifference.FamilyKnowledge` (`Knows`): determination of a query by a joint
  signature.
* DER-158 `WitnessedDifference.KernelJoin`: common invariants of two observers.
This module carries the case those do not: the record is summarised NOW, and the summary is read
LATER together with a second report that had not arrived when the summary was made.

Layer: formal distinction (the equivalences) and an operational specification (the lookup
decoder). No performed witnessing, and no statement about any institution, model or ledger
implementation.

Setting. `X : List α` is the supplied finite carrier of states. `O₁ : α → β` is the record held
now, `O₂ : α → γ` a report that arrives later, `q : α → δ` the query, and `τ : β → ζ` a summary
of the record.
* `JointlyDetermined X O₁ O₂ q`: listed states with equal record and equal later report have
  equal query values.
* `Adequate X O₁ O₂ q τ`: the same with the record replaced by its summary. This says the query
  is still determined once the summary and the later report are both in hand.
* `Conflict X O₁ O₂ q b b'`: two listed states with records `b` and `b'`, equal later reports and
  different query values. This is the edge relation of the conflict graph on record values.
* `Proper X O₁ O₂ q τ`: the summary gives different values to the two ends of every conflict.

Theorems.
* `adequate_iff_proper`: a summary is adequate exactly when it is a proper colouring of the
  conflict graph. No hypothesis on `O₁`, `O₂`, `q` is needed.
* `jointlyDetermined_iff_no_loop`: joint determination holds exactly when no record value
  conflicts with itself.
* `identity_adequate_iff`: keeping the whole record is adequate exactly when the query is jointly
  determined, and `adequate_jointlyDetermined`: an adequate summary exists only then.
* `adequate_of_factor`: if `τ = σ ∘ τ'` and `τ` is adequate, so is `τ'`. A finer summary of an
  adequate one stays adequate.
* `lookup_decodes` and `adequate_of_decoder`: adequacy holds exactly when some decoder returns the
  query value from the summary and the later report on every listed state. The decoder
  `lookup` is a search of the carrier.
* `one_shot`: when the later report is constant, adequacy is the statement that the query factors
  through the summary of the record (the setting of DER-209).

Fixtures (all by `decide`).
* Parity on two bits, record the first bit, later report the second: keeping the bit is adequate,
  a constant summary is not, and no summary into one value is.
* A later report that repeats the record: the constant summary is adequate.
* Pentagon, `x` in `Fin 5` with later report `x` or `x + 1`: a three-valued summary is adequate
  and no two-valued summary is. The query alone takes five values, so the one-shot count of
  DER-209 is not the count for a summary that will be read with a later report.

Minima (TASK, COMPARISON CLASS, COST MEASURE). Task: answer `q` on every listed state from the
summary of the record together with the later report. Comparison class: every summary
`τ : β → ζ` of the record, for the fixtures `ζ = Bool` (two values) or `ζ = Unit` (one value),
with an unrestricted decoder. Cost measure: the number of summary values; the decoder table is
not priced. `adequate_iff_proper` identifies the adequate summaries with the proper colourings of
the conflict graph, so the least count is that graph's chromatic number. That last sentence is the
definition of the chromatic number and is not a Lean statement here; only the fixture values
(2, 1 and 3) are carried.

Not carried. The count against every later report at once (pure and mixed fibres), any bound on
the cost of finding a least colouring, and any reading of a ledger or a review seat.

Admissions, by name.
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen list carrier: the states are a supplied `List α`; duplicates change nothing.
* Supplied maps `O₁`, `O₂`, `q`, `τ`, and `DecidableEq` on the report, summary and query types
  where a statement decides or searches.
* The later report is a function of the same state as the record: a correspondence between the
  two is supplied, not derived.
-/

namespace WitnessedDifference.SequentialRetention

variable {α β γ δ ζ : Type}

/-- Listed states with equal record and equal later report have equal query values. -/
def JointlyDetermined (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) : Prop :=
  ∀ x, x ∈ X → ∀ y, y ∈ X → O₁ x = O₁ y → O₂ x = O₂ y → q x = q y

/-- The query is determined by the summary of the record together with the later report. -/
def Adequate (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ) : Prop :=
  ∀ x, x ∈ X → ∀ y, y ∈ X → τ (O₁ x) = τ (O₁ y) → O₂ x = O₂ y → q x = q y

/-- Edge relation of the conflict graph on record values. -/
def Conflict (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (b b' : β) : Prop :=
  ∃ x, x ∈ X ∧ ∃ y, y ∈ X ∧ O₁ x = b ∧ O₁ y = b' ∧ O₂ x = O₂ y ∧ q x ≠ q y

/-- The summary separates the two ends of every conflict. -/
def Proper (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ) : Prop :=
  ∀ b b', Conflict X O₁ O₂ q b b' → τ b ≠ τ b'

/-- A summary is adequate exactly when it properly colours the conflict graph. -/
theorem adequate_iff_proper [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) : Adequate X O₁ O₂ q τ ↔ Proper X O₁ O₂ q τ := by
  constructor
  · intro h b b' hc ht
    cases hc with
    | intro x hx =>
      cases hx with
      | intro hxX hy =>
        cases hy with
        | intro y hy =>
          have hyX := hy.1
          have h1 := hy.2.1
          have h2 := hy.2.2.1
          have h3 := hy.2.2.2.1
          have h4 := hy.2.2.2.2
          apply h4
          apply h x hxX y hyX _ h3
          rw [h1, h2]
          exact ht
  · intro h x hx y hy ht h2
    cases (inferInstance : Decidable (q x = q y)) with
    | isTrue he => exact he
    | isFalse hne =>
      exact absurd ht (h (O₁ x) (O₁ y) ⟨x, hx, y, hy, rfl, rfl, h2, hne⟩)

/-- Joint determination holds exactly when no record value conflicts with itself. -/
theorem jointlyDetermined_iff_no_loop [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) : JointlyDetermined X O₁ O₂ q ↔ ∀ b, ¬ Conflict X O₁ O₂ q b b := by
  constructor
  · intro h b hc
    cases hc with
    | intro x hx =>
      cases hx.2 with
      | intro y hy =>
        apply hy.2.2.2.2
        apply h x hx.1 y hy.1 _ hy.2.2.2.1
        rw [hy.2.1, hy.2.2.1]
  · intro h x hx y hy h1 h2
    cases (inferInstance : Decidable (q x = q y)) with
    | isTrue he => exact he
    | isFalse hne => exact absurd ⟨x, hx, y, hy, rfl, h1.symm, h2, hne⟩ (h (O₁ x))

/-- Keeping the whole record is adequate exactly when the query is jointly determined. -/
theorem identity_adequate_iff (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) :
    Adequate X O₁ O₂ q (fun b => b) ↔ JointlyDetermined X O₁ O₂ q :=
  Iff.rfl

/-- An adequate summary exists only for a jointly determined query. -/
theorem adequate_jointlyDetermined (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) (h : Adequate X O₁ O₂ q τ) : JointlyDetermined X O₁ O₂ q := by
  intro x hx y hy h1 h2
  apply h x hx y hy _ h2
  rw [h1]

/-- A finer summary of an adequate summary is adequate. -/
theorem adequate_of_factor {η : Type} (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ' : β → η) (σ : η → ζ) (h : Adequate X O₁ O₂ q (fun b => σ (τ' b))) :
    Adequate X O₁ O₂ q τ' := by
  intro x hx y hy ht h2
  apply h x hx y hy _ h2
  show σ (τ' (O₁ x)) = σ (τ' (O₁ y))
  rw [ht]

/-- The lookup decoder: the query value of the first listed state with this summary and this
later report. -/
def lookup [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ)
    (τ : β → ζ) (z : ζ) (g : γ) : Option δ :=
  match X.find? (fun x => decide (τ (O₁ x) = z ∧ O₂ x = g)) with
  | some x => some (q x)
  | none => none

/-- For an adequate summary the lookup decoder returns the query value on every listed state. -/
theorem lookup_decodes [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) (τ : β → ζ) (h : Adequate X O₁ O₂ q τ) :
    ∀ x, x ∈ X → lookup X O₁ O₂ q τ (τ (O₁ x)) (O₂ x) = some (q x) := by
  intro x hx
  unfold lookup
  cases hf : X.find? (fun y => decide (τ (O₁ y) = τ (O₁ x) ∧ O₂ y = O₂ x)) with
  | none =>
    have hall := List.find?_eq_none.mp hf x hx
    have : decide (τ (O₁ x) = τ (O₁ x) ∧ O₂ x = O₂ x) = true := decide_eq_true ⟨rfl, rfl⟩
    exact absurd this hall
  | some y =>
    have hp := List.find?_some hf
    have hyX := List.mem_of_find?_eq_some hf
    have hpp := of_decide_eq_true hp
    show some (q y) = some (q x)
    rw [h y hyX x hx hpp.1 hpp.2]

/-- If some decoder returns the query value from the summary and the later report on every
listed state, the summary is adequate. -/
theorem adequate_of_decoder (X : List α) (O₁ : α → β) (O₂ : α → γ) (q : α → δ) (τ : β → ζ)
    (dec : ζ → γ → Option δ) (h : ∀ x, x ∈ X → dec (τ (O₁ x)) (O₂ x) = some (q x)) :
    Adequate X O₁ O₂ q τ := by
  intro x hx y hy ht h2
  have hx' := h x hx
  have hy' := h y hy
  rw [ht, h2, hy'] at hx'
  exact (Option.some.inj hx').symm

/-- Adequacy is the existence of a decoder. -/
theorem adequate_iff_decoder [DecidableEq ζ] [DecidableEq γ] (X : List α) (O₁ : α → β)
    (O₂ : α → γ) (q : α → δ) (τ : β → ζ) :
    Adequate X O₁ O₂ q τ ↔
      ∃ dec : ζ → γ → Option δ, ∀ x, x ∈ X → dec (τ (O₁ x)) (O₂ x) = some (q x) :=
  ⟨fun h => ⟨lookup X O₁ O₂ q τ, lookup_decodes X O₁ O₂ q τ h⟩,
   fun ⟨dec, h⟩ => adequate_of_decoder X O₁ O₂ q τ dec h⟩

/-- With a constant later report, adequacy says the query factors through the summary of the
record on the listed states. -/
theorem one_shot (X : List α) (O₁ : α → β) (q : α → δ) (τ : β → ζ) (g : γ) :
    Adequate X O₁ (fun _ => g) q τ ↔
      ∀ x, x ∈ X → ∀ y, y ∈ X → τ (O₁ x) = τ (O₁ y) → q x = q y :=
  ⟨fun h x hx y hy ht => h x hx y hy ht rfl, fun h x hx y hy ht _ => h x hx y hy ht⟩

/-! ## Decidability, for the fixtures -/

instance [DecidableEq ζ] [DecidableEq γ] [DecidableEq δ] (X : List α) (O₁ : α → β) (O₂ : α → γ)
    (q : α → δ) (τ : β → ζ) : Decidable (Adequate X O₁ O₂ q τ) := by
  unfold Adequate
  exact inferInstance

/-! ## Fixture 1: parity of two bits -/

/-- All four pairs of bits. -/
def bits2 : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The query: parity of the two bits. -/
def parity (p : Bool × Bool) : Bool := xor p.1 p.2

/-- Keeping the first bit is adequate for parity once the second bit arrives. -/
theorem parity_keep_bit : Adequate bits2 Prod.fst Prod.snd parity (fun b => b) := by decide

/-- A summary that forgets the first bit is not adequate. -/
theorem parity_constant_fails : ¬ Adequate bits2 Prod.fst Prod.snd parity (fun _ => ()) := by
  decide

/-- Every adequate two-valued summary separates the two values of the first bit. -/
theorem parity_needs_two_values (τ : Bool → Bool)
    (h : Adequate bits2 Prod.fst Prod.snd parity τ) : τ false ≠ τ true := by
  intro ht
  have := h (false, false) (by decide) (true, false) (by decide) ht rfl
  exact absurd this (by decide)

/-- Parity is not determined by the first bit alone: the one-shot setting has no adequate
summary at all, while the sequential setting has one. -/
theorem parity_not_one_shot : ¬ Adequate bits2 Prod.fst (fun _ => ()) parity (fun b => b) := by
  decide

/-! ## Fixture 2: the later report repeats the record -/

/-- Three states, each reported twice. -/
def diag3 : List (Fin 3 × Fin 3) := [(0, 0), (1, 1), (2, 2)]

/-- The constant summary is adequate when the later report repeats the record. -/
theorem repeat_constant_adequate :
    Adequate diag3 Prod.fst Prod.snd Prod.fst (fun _ => ()) := by decide

/-! ## Fixture 3: the pentagon -/

/-- States `(x, y)` with `x` in `Fin 5` and `y` equal to `x` or `x + 1`. -/
def penta : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 0)]

/-- A three-valued summary of the record. -/
def pentaColour : Fin 5 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | _ => 2

/-- The three-valued summary is adequate. -/
theorem penta_three_adequate : Adequate penta Prod.fst Prod.snd Prod.fst pentaColour := by decide

/-- A two-valued summary given by its five values. -/
def tau2 (a b c d e : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | _ => e

/-- No two-valued summary of the record is adequate on the pentagon. -/
theorem penta_two_fails :
    ∀ a b c d e : Bool, ¬ Adequate penta Prod.fst Prod.snd Prod.fst (tau2 a b c d e) := by decide

/-- Every two-valued summary is `tau2` of its five values. -/
theorem tau2_eta (τ : Fin 5 → Bool) : τ = tau2 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
  funext x
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

/-- No summary into two values is adequate on the pentagon, although three values suffice and
the query alone takes five. -/
theorem penta_needs_three (τ : Fin 5 → Bool) :
    ¬ Adequate penta Prod.fst Prod.snd Prod.fst τ := by
  rw [tau2_eta τ]
  exact penta_two_fails _ _ _ _ _

/-- The query takes five distinct values on the pentagon, so the one-shot count is five. -/
theorem penta_one_shot_needs_identity :
    ¬ Adequate penta Prod.fst (fun _ => ()) Prod.fst pentaColour := by decide

end WitnessedDifference.SequentialRetention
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

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/Reasoning/ReportDescent.lean`
````lean
/-!
# Report descent and the memory it costs (Milestone 10.3)

Layer: formal distinction with an operational specification of a check; no
physical reading.

Records are `Fin n`. A report is a map `q : Fin n → K` into any type with
decidable equality, and a readout is `a : Fin n → Int`. The readout descends
through the report when it is a function of the report.

* `descends_iff_fibre_constant`: descent holds exactly when no two records with
  the same report differ in the readout. This is the check an engine runs before
  "same report, so same readout" (for example "we are back where we were").
* `two_records_one_report`: the smallest failure, two records, one report,
  readouts 0 and 1.
* `answers_iff_joint_descent`: an actor that keeps a memory `m : Fin n → Fin k`
  beside the report answers the readout exactly when the readout descends
  through the joint report `(q, m)`.
* `memory_separates`, `fibre_memory_bound`: inside one report fibre, records
  with different readouts need different memory states; `j` readouts in one
  fibre need at least `j` states (`fin_injective_le`, pigeonhole on `Fin`).
* `bounded_memory_suffices`: when every readout lies in `[-B, B]`, `2B + 1`
  memory states per report suffice, so `N (2B + 1)` joint states for `N`
  reports.
* `unbounded_repeat`: no memory of `k` states answers `k + 1` repeats of one
  loop with nonzero drift at one report.

Terms used: `S0_lean_core_host`. Source: an external GPT-6 Astra Pro write-up
("finite reunion", 2026-11-18), re-derived here; its Lean was statements only.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportDescent

/-- Pigeonhole on `Nat`: an injection of `[0, j)` into `[0, k)` has `j ≤ k`. -/
theorem pigeon : ∀ (j k : Nat) (f : Nat → Nat),
    (∀ i, i < j → f i < k) →
    (∀ a b, a < j → b < j → f a = f b → a = b) → j ≤ k := by
  intro j
  induction j with
  | zero => intro k _ _ _; exact Nat.zero_le _
  | succ j ih =>
    intro k f hr hi
    have hk : f j < k := hr j (by omega)
    have h := ih (k - 1) (fun i => if f i < f j then f i else f i - 1) ?_ ?_
    · omega
    · intro i hij
      have h1 := hr i (by omega)
      have h2 : f i ≠ f j := fun h => by
        have := hi i j (by omega) (by omega) h
        omega
      split <;> omega
    · intro a b ha hb hab
      have h2a : f a ≠ f j := fun h => by
        have := hi a j (by omega) (by omega) h
        omega
      have h2b : f b ≠ f j := fun h => by
        have := hi b j (by omega) (by omega) h
        omega
      apply hi a b (by omega) (by omega)
      split at hab <;> split at hab <;> omega

/-- Pigeonhole on `Fin`: an injective map `Fin j → Fin k` has `j ≤ k`. -/
theorem fin_injective_le (j k : Nat) (f : Fin j → Fin k)
    (hf : ∀ a b, f a = f b → a = b) : j ≤ k := by
  apply pigeon j k (fun i => if h : i < j then (f ⟨i, h⟩).val else 0)
  · intro i hi
    simp only [dif_pos hi]
    exact (f ⟨i, hi⟩).isLt
  · intro a b ha hb hab
    simp only [dif_pos ha, dif_pos hb] at hab
    have := hf ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext hab)
    exact congrArg Fin.val this

variable {n : Nat} {K : Type} [DecidableEq K]

/-- The readout is a function of the report. -/
def Descends (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∃ abar : K → Int, ∀ x, a x = abar (q x)

/-- No two records with the same report differ in the readout. -/
def FibreConstant (q : Fin n → K) (a : Fin n → Int) : Prop :=
  ∀ x y, q x = q y → a x = a y

/-- The readout of the first record below `k` with report `ρ`, else `0`. -/
def findVal (q : Fin n → K) (a : Fin n → Int) (ρ : K) : Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then (if q ⟨k, h⟩ = ρ then a ⟨k, h⟩ else findVal q a ρ k)
    else findVal q a ρ k

theorem findVal_spec (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) (x : Fin n) :
    ∀ k, x.val < k → findVal q a (q x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findVal
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : q ⟨k, h⟩ = q x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he
          exact congrArg q (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

theorem descends_of_fibre_constant (q : Fin n → K) (a : Fin n → Int)
    (hc : FibreConstant q a) : Descends q a :=
  ⟨fun ρ => findVal q a ρ n, fun x => (findVal_spec q a hc x n x.isLt).symm⟩

theorem fibre_constant_of_descends (q : Fin n → K) (a : Fin n → Int)
    (hd : Descends q a) : FibreConstant q a := by
  intro x y hxy
  obtain ⟨abar, h⟩ := hd
  rw [h x, h y, hxy]

/-- Report descent: a readout is a function of the report exactly when it is
constant on every report fibre. -/
theorem descends_iff_fibre_constant (q : Fin n → K) (a : Fin n → Int) :
    Descends q a ↔ FibreConstant q a :=
  ⟨fibre_constant_of_descends q a, descends_of_fibre_constant q a⟩

instance (q : Fin n → K) (a : Fin n → Int) : Decidable (FibreConstant q a) := by
  unfold FibreConstant; exact inferInstance

/-- The smallest failure: two records, one report, readouts `0` and `1`. -/
theorem two_records_one_report :
    ¬ Descends (fun _ : Fin 2 => (0 : Fin 1)) (fun x => (x.val : Int)) := by
  rw [descends_iff_fibre_constant]
  decide

/-- The reunion as a report: occurrences P1, P2, P3 with P1 and P3 reported
alike (`0`) and P2 apart (`1`); the separations descend, the comparison of the
people (`0, 0, 1`) does not. -/
def reunionReport : Fin 3 → Fin 2 := fun x => if x.val = 1 then 1 else 0
def separationReadout : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0
def peopleReadout : Fin 3 → Int := fun x => if x.val = 2 then 1 else 0

theorem reunion_separation_descends : Descends reunionReport separationReadout := by
  rw [descends_iff_fibre_constant]; decide

theorem reunion_people_do_not_descend : ¬ Descends reunionReport peopleReadout := by
  rw [descends_iff_fibre_constant]; decide

/-- An actor keeping `m` beside the report answers the readout. -/
def Answers {k : Nat} (q : Fin n → K) (m : Fin n → Fin k) (a : Fin n → Int) : Prop :=
  ∃ g : K → Fin k → Int, ∀ x, a x = g (q x) (m x)

/-- An actor answers exactly when the readout descends through `(q, m)`. -/
theorem answers_iff_joint_descent {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) :
    Answers q m a ↔ ∀ x y, q x = q y → m x = m y → a x = a y := by
  constructor
  · intro ⟨g, h⟩ x y hq hm
    rw [h x, h y, hq, hm]
  · intro h
    have hc : FibreConstant (fun x => (q x, m x)) a := by
      intro x y hxy
      exact h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨abar, ha⟩ := descends_of_fibre_constant _ a hc
    exact ⟨fun ρ s => abar (ρ, s), ha⟩

/-- Inside one report fibre, different readouts need different memory states. -/
theorem memory_separates {k : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (x y : Fin n)
    (hq : q x = q y) (ha : a x ≠ a y) : m x ≠ m y := by
  intro hm
  exact ha ((answers_iff_joint_descent q m a).mp h x y hq hm)

/-- Per-fibre bound: `j` records in one fibre with pairwise different readouts
need at least `j` memory states. -/
theorem fibre_memory_bound {k j : Nat} (q : Fin n → K) (m : Fin n → Fin k)
    (a : Fin n → Int) (h : Answers q m a) (ρ : K) (e : Fin j → Fin n)
    (he : ∀ i, q (e i) = ρ) (hd : ∀ i i', a (e i) = a (e i') → i = i') :
    j ≤ k := by
  apply fin_injective_le j k (fun i => m (e i))
  intro i i' hm
  apply hd
  by_cases hne : a (e i) = a (e i')
  · exact hne
  · exact absurd hm (memory_separates q m a h (e i) (e i') ((he i).trans (he i').symm) hne)

/-- Memory size one cannot answer the people at the reunion. -/
theorem reunion_needs_two_states (m : Fin 3 → Fin 1) :
    ¬ Answers reunionReport m peopleReadout := by
  intro h
  apply memory_separates reunionReport m peopleReadout h ⟨0, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide)
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Two states suffice: keep the comparison itself. -/
theorem reunion_two_states_suffice :
    Answers reunionReport (fun x => if x.val = 2 then (1 : Fin 2) else 0) peopleReadout := by
  rw [answers_iff_joint_descent]; decide

/-- Bounded readouts: `2B + 1` memory states per report suffice. -/
theorem bounded_memory_suffices (q : Fin n → K) (a : Fin n → Int) (B : Nat)
    (hb : ∀ x, (a x).natAbs ≤ B) :
    ∃ m : Fin n → Fin (2 * B + 1), Answers q m a := by
  refine ⟨fun x => ⟨(a x + B).toNat, ?_⟩, fun _ s => (s.val : Int) - B, ?_⟩
  · have := hb x; omega
  · intro x
    have := hb x
    show a x = ((a x + B).toNat : Int) - B
    omega

/-- Unbounded repeat: no `k`-state memory answers `k + 1` traversals of one loop
with nonzero drift `W` at one report. -/
theorem unbounded_repeat (k : Nat) (m : Nat → Fin k) (g : Fin k → Int) (z W : Int)
    (hW : W ≠ 0) : ¬ ∀ i, i ≤ k → g (m i) = z + (i : Int) * W := by
  intro h
  have := pigeon (k + 1) k (fun i => (m i).val) (fun i _ => (m i).isLt) ?_
  · omega
  · intro a b ha hb hab
    have h1 := h a (by omega)
    have h2 := h b (by omega)
    have hm : m a = m b := Fin.ext hab
    rw [hm] at h1
    have h3 : (a : Int) * W = (b : Int) * W := by omega
    have := Int.eq_of_mul_eq_mul_right hW h3
    omega

end OmegaCodex.Reasoning.ReportDescent
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/Reasoning/ReportClosure.lean`
````lean
import Reasoning.WalkHolonomy

/-!
# What holonomy does not force: closure under shared reports (Milestone 10.3)

Layer: a recorded negative with its finite theorems; no reading of experience.

The proposed inference was: a nonzero relative tally at a returning report means
the unmatched count lives on an inner side that no report can carry ("to know
it, be him"). It fails at the step from "this report omits a distinction" to
"every report must omit it". The theorems below are the exact replacements.

* `closure_iff`: a readout is recoverable from a finite family of jointly used
  reports exactly when no two records that every report identifies differ in
  the readout. Failure of closure is exactly such a pair (`residue_iff`): a
  residue relative to the declared family, not one that survives every
  enlargement of it.
* `indicator_sharp`: with indicator reports only, dropping any one leaves a
  residue. That all `n - 1` can be needed is the Rust check.
* `combined_reports`: two reports each insufficient, jointly sufficient.
* `copy_protocol`: at a reunion the arrangement returns, the relative count
  changes by 1 (tallies 2 and 1), and each self-tally is a function of itself.
* `faithful_report`: a readout always descends through a faithful copy of
  itself. Descent through the copy sent across is the Rust replay.
* `relative_offset`: tallies known only through differences along links are
  fixed up to one constant on everything a root reaches.
* `counter_lift`: if the full state carries its counter, every closed walk of
  the full state tallies zero; a returning coarse report is not a returning
  full state.
* `tagged_catalogue`: two tagged loops (1 and 2) at one report: the decoder
  indexed by participant succeeds, the decoder by report alone fails; the
  neutral catalogue is the sigma type of participant-tagged passages.
* `ambiguity_flag_descends`: the flag "this report is ambiguous for the
  readout" is itself a function of the report.
* `fresh_predicate_free`: terms that do not mention a fresh predicate are met by
  both its empty and its full expansion, so they settle nothing about it.

Terms used: `S0_lean_core_host`. Owed (OWE-11004): any phenomenal reading of a
tally or of a predicate. Not claimed: that experience is or is not a tally.
Source: an external write-up, "finite mind" (2026-11-18), verdict C; re-derived.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OmegaCodex.Reasoning.ReportClosure

variable {n f r : Nat}

/-- Records `x, y` are identified by every report in the family. -/
def Same (F : Fin f → Fin n → Fin r) (x y : Fin n) : Prop := ∀ j, F j x = F j y

/-- The readout is a function of the joint report. -/
def Recoverable (F : Fin f → Fin n → Fin r) (a : Fin n → Int) : Prop :=
  ∃ g : (Fin f → Fin r) → Int, ∀ x, a x = g (fun j => F j x)

/-- The readout of the first record below `k` whose joint report is `v`. -/
def findJoint (F : Fin f → Fin n → Fin r) (a : Fin n → Int) (v : Fin f → Fin r) :
    Nat → Int
  | 0 => 0
  | k + 1 =>
    if h : k < n then
      (if ∀ j, F j ⟨k, h⟩ = v j then a ⟨k, h⟩ else findJoint F a v k)
    else findJoint F a v k

theorem findJoint_spec (F : Fin f → Fin n → Fin r) (a : Fin n → Int)
    (hc : ∀ x y, Same F x y → a x = a y) (x : Fin n) :
    ∀ k, x.val < k → findJoint F a (fun j => F j x) k = a x := by
  intro k
  induction k with
  | zero => intro hx; omega
  | succ k ih =>
    intro hx
    unfold findJoint
    by_cases h : k < n
    · rw [dif_pos h]
      by_cases he : ∀ j, F j ⟨k, h⟩ = F j x
      · rw [if_pos he]; exact hc _ _ he
      · rw [if_neg he]
        apply ih
        by_cases hxk : x.val = k
        · exfalso; apply he; intro j
          exact congrArg (F j) (Fin.ext hxk.symm)
        · omega
    · rw [dif_neg h]
      apply ih
      have := x.isLt
      omega

/-- Closure: recoverable from the jointly used family exactly when no two
records identified by every report differ in the readout. -/
theorem closure_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    Recoverable F a ↔ ∀ x y, Same F x y → a x = a y := by
  constructor
  · intro ⟨g, hg⟩ x y hs
    rw [hg x, hg y]
    have : (fun j => F j x) = (fun j => F j y) := funext hs
    rw [this]
  · intro hc
    exact ⟨fun v => findJoint F a v n, fun x => (findJoint_spec F a hc x n x.isLt).symm⟩

/-- The last residue: failure of closure is exactly a pair identified by every
report with different readouts. -/
theorem residue_iff (F : Fin f → Fin n → Fin r) (a : Fin n → Int) :
    ¬ Recoverable F a ↔ ∃ x y, Same F x y ∧ a x ≠ a y := by
  rw [closure_iff]
  have : Decidable (∃ x y, Same F x y ∧ a x ≠ a y) := by unfold Same; exact inferInstance
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hne
    apply h
    intro x y hs
    by_cases e : a x = a y
    · exact e
    · exact absurd ⟨x, y, hs, e⟩ hne
  · intro ⟨x, y, hs, e⟩ h
    exact e (h x y hs)

/-- Indicator reports `r_j x = [x = j]`, `1 ≤ j < n`, with readout `0` at
record `0` and `1` elsewhere. -/
def indicator (n : Nat) (j x : Fin n) : Fin 2 := if x = j then 1 else 0
def indicatorReadout (n : Nat) (x : Fin n) : Int := if x.val = 0 then 0 else 1

/-- Sharpness: every family of indicators that omits `r_j` (for some `j ≠ 0`)
identifies records `0` and `j`, which differ in the readout. -/
theorem indicator_sharp (n : Nat) (hn : 0 < n) (j : Fin n) (hj : j.val ≠ 0)
    (F : Fin f → Fin n → Fin 2)
    (hF : ∀ i, ∃ k : Fin n, k.val ≠ 0 ∧ k ≠ j ∧ F i = indicator n k) :
    ¬ Recoverable F (indicatorReadout n) := by
  intro hr
  have h := (closure_iff F _).mp hr ⟨0, hn⟩ j (by
    intro i
    obtain ⟨k, hk0, hk, hFk⟩ := hF i
    rw [hFk]
    unfold indicator
    have h0 : ¬ (⟨0, hn⟩ : Fin n) = k := fun e => hk0 (by rw [← e])
    have hjk : ¬ j = k := fun e => hk e.symm
    rw [if_neg h0, if_neg hjk])
  unfold indicatorReadout at h
  rw [if_pos rfl, if_neg hj] at h
  omega

/-- Combining reports: `r₁ = (0, 0, 1)`, `r₂ = (0, 1, 1)`, readout `(0, 1, 0)`. -/
def r12 : Fin 2 → Fin 3 → Fin 2 := fun i x =>
  if i.val = 0 then (if x.val = 2 then 1 else 0) else (if x.val = 0 then 0 else 1)
def a3 : Fin 3 → Int := fun x => if x.val = 1 then 1 else 0

theorem combined_reports :
    ¬ Recoverable (fun _ : Fin 1 => r12 0) a3 ∧
    ¬ Recoverable (fun _ : Fin 1 => r12 1) a3 ∧ Recoverable r12 a3 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [closure_iff] <;> unfold Same <;> decide

/-- A faithful report always carries its readout. -/
theorem faithful_report (a : Fin n → Int) : ∃ g : Int → Int, ∀ x, a x = g (a x) :=
  ⟨id, fun _ => rfl⟩

/-- The copy protocol at a reunion. Records: departure `0`, reunion `1`. The
arrangement is `0` at both; tallies `C_A = (0, 2)`, `C_B = (0, 1)`. The
theorem records the return, the relative change of 1, and that each tally
is a function of itself. -/
def arrangement : Fin 2 → Fin 1 := fun _ => 0
def tallyA : Fin 2 → Int := fun x => if x.val = 1 then 2 else 0
def tallyB : Fin 2 → Int := fun x => if x.val = 1 then 1 else 0

theorem copy_protocol :
    arrangement 0 = arrangement 1 ∧
    (tallyA 1 - tallyB 1) - (tallyA 0 - tallyB 0) = 1 ∧
    (∃ g : Int → Int, ∀ x, tallyA x = g (tallyA x)) ∧
    (∃ g : Int → Int, ∀ x, tallyB x = g (tallyB x)) :=
  ⟨rfl, by decide, faithful_report tallyA, faithful_report tallyB⟩

open WalkHolonomy WalkHolonomy.Walk

/-- Relative offset: two potentials whose differences agree on every link
differ by one constant on everything a root reaches. -/
theorem relative_offset {p m : Nat} (G : Graph p m) (φ ψ : Fin p → Int)
    (hφ : ∀ e, G.w e = φ (G.tgt e) - φ (G.src e))
    (hψ : ∀ e, G.w e = ψ (G.tgt e) - ψ (G.src e)) (u v : Fin p) (γ : Walk G u v) :
    φ v - ψ v = φ u - ψ u := by
  have h1 := exact_tally G φ hφ γ
  have h2 := exact_tally G ψ hψ γ
  omega

/-- Counter lift: a full state that carries its counter `c` has link tallies
`c t - c s`, so every closed walk of the full state tallies zero. -/
theorem counter_lift {p m : Nat} (G : Graph p m) (c : Fin p → Int)
    (hc : ∀ e, G.w e = c (G.tgt e) - c (G.src e)) : ClosedZero G :=
  exact_closed_zero G ⟨c, hc⟩

/-- Tagged catalogue: passages tagged by participant, `Σ i : Fin 2, Fin 1`
(each participant one loop at the one report vertex), tallies `1` and `2`. -/
def taggedTally : (Σ _ : Fin 2, Fin 1) → Int := fun s => if s.1.val = 0 then 1 else 2

theorem tagged_catalogue :
    (∃ g : Fin 2 → Int, ∀ s, taggedTally s = g s.1) ∧
    ¬ ∃ g : Unit → Int, ∀ s, taggedTally s = g () := by
  refine ⟨⟨fun i => if i.val = 0 then 1 else 2, fun _ => rfl⟩, ?_⟩
  intro ⟨g, hg⟩
  have h0 := hg ⟨0, 0⟩
  have h1 := hg ⟨1, 0⟩
  simp [taggedTally] at h0 h1
  omega

/-- The ambiguity flag of a report for a readout. -/
def ambiguous (q : Fin n → Fin r) (a : Fin n → Int) (x : Fin n) : Bool :=
  decide (∃ y, q y = q x ∧ a y ≠ a x)

theorem ambiguity_flag_descends (q : Fin n → Fin r) (a : Fin n → Int) (x y : Fin n)
    (hq : q x = q y) : ambiguous q a x = ambiguous q a y := by
  unfold ambiguous
  by_cases hx : ∃ z, q z = q x ∧ a z ≠ a x
  · obtain ⟨z, hz, hza⟩ := hx
    rw [decide_eq_true ⟨z, hz, hza⟩]
    by_cases e : a z = a y
    · refine (decide_eq_true ⟨x, hq, ?_⟩).symm
      intro e2; exact hza (e.trans e2.symm)
    · exact (decide_eq_true ⟨z, hz.trans hq, e⟩).symm
  · rw [decide_eq_false hx]
    by_cases hy : ∃ z, q z = q y ∧ a z ≠ a y
    · exfalso
      obtain ⟨z, hz, hza⟩ := hy
      apply hx
      by_cases e : a z = a x
      · exact ⟨y, hq.symm, fun e2 => hza (e.trans e2.symm)⟩
      · exact ⟨z, hz.trans hq.symm, e⟩
    · exact (decide_eq_false hy).symm

/-- A fresh predicate: terms `T` on the old structure `S` say nothing about a
predicate `P` they do not mention; both the empty and the full expansion meet
them, and the two differ at every record. -/
theorem fresh_predicate_free {S : Type} (T : S → Prop) (s : S) (hs : T s) (x : Fin n) :
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => false) ∧
    (fun (_ : S × (Fin n → Bool)) => T s) (s, fun _ => true) ∧
    (fun _ : Fin n => false) x ≠ (fun _ : Fin n => true) x :=
  ⟨hs, hs, fun h => Bool.noConfusion h⟩

end OmegaCodex.Reasoning.ReportClosure
````

### `c3704b8b25726fa76f0a38dc76125383991a94d9:dag/derivations/08_spine/der_15022_continuation_recovery.md`
````markdown
---
id: "DER-15022"
code: "SPINE-TEST1C-CONTINUATION-RECOVERY"
title: "Exploratory H_participation: Finite Operational Continuation Recovery and Minimal Supplementary Channel Cardinality"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.ResidueRefinement"
lean_file: "lean4/WitnessedDifference/ResidueRefinement.lean"
parents:
  - "DER-13004"
  - "DER-13005"
  - "DER-15020"
  - "OWE-11004"
rust_checks:
  - "code/rust/src/spine/information/residue_refinement.rs"
  - "code/rust/checks/checks_g07/tests/test_residue_refinement.rs"
  - "code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs"
holds_on:
  - "S0_lean_core_host"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-15022: Exploratory Finite Operational Continuation Recovery (`OWE-11004` Stays Open)

Wave 2 Test 1c exploratory leg (`H_participation`) on pinned post-#337 base `17dab78b`.
This derivation isolates a strictly finite operational question about report descent and
supplementary channel cardinality: when two finite presentations produce identical transmitted
reports yet admit distinct continuation sets, what minimal supplementary channel restores
continuation-equivalence?

**Interpretive firewall:** This node makes **zero** phenomenal, mind, subjectivity, or
consciousness claims. All interpretive readings remain open inside `OWE-11004`.

## 1. Mathematical Statement

**Claim label: DERIVED (exploratory finite operational slice).** Layer: formal finite report
descent over `Reasoning.ReportDescent` (`DER-13005`).

Let `n, k : Nat`, `transmitted : Fin n -> K` (with `[DecidableEq K]`), and
`allowed : Fin n -> (Fin k -> Bool)` assign each state its boolean predicate of permitted next
continuations over `Fin k`. Define:

- `ContinuationEquiv allowed x y`: `forall u : Fin k, allowed x u = allowed y u`.
- `ContinuationDescends transmitted allowed`: existence of `dec : K -> (Fin k -> Bool)` with
  `dec (transmitted x) u = allowed x u` for all `x, u`.
- `RecoversContinuation transmitted supp allowed`: existence of a joint decoder from
  `(transmitted x, supp x)` (where `supp : Fin n -> Fin m`) recovering `allowed x`.

The Lean module `WitnessedDifference.ResidueRefinement` establishes:

1. **Constructive descent criterion (`continuation_descends_iff_fibre_constant`):**
   `ContinuationDescends transmitted allowed` holds if and only if `transmitted x = transmitted y`
   implies `ContinuationEquiv allowed x y` (established constructively via bounded lookup
   `findContinuation`, zero `Classical.choice`).
2. **Joint supplementary recovery (`recoversContinuation_iff_joint_fibre_constant`):**
   `RecoversContinuation transmitted supp allowed` holds if and only if `transmitted x = transmitted y`
   and `supp x = supp y` together imply `ContinuationEquiv allowed x y`.
3. **Exact pigeonhole channel lower bound (`continuation_channel_lower_bound`):**
   if one transmitted fibre `rho` contains `j` states with pairwise distinct continuation profiles,
   then any recovering supplementary channel `supp : Fin n -> Fin m` satisfies `j <= m`
   (by `ReportDescent.fin_injective_le`).
4. **Concrete `n = 2` and `n = 3` witnesses (`twoState_continuation_recovery_exact_min`,
   `threeState_continuation_recovery_exact_min`):**
   - For `n = 2, k = 2` with constant transmitted report `0` and profiles `[true, false]` vs
     `[false, true]`: `¬ ContinuationDescends`, no `m = 1` channel recovers, and the identity
     `m = 2` (`1`-bit) channel recovers.
   - For `n = 3, k = 2` with constant transmitted report `0` and `3` distinct profiles
     `[true, false]`, `[false, true]`, `[true, true]`: `¬ ContinuationDescends`, no `m < 3`
     channel recovers, and the identity `m = 3` channel recovers.

## 2. Lean 4 Correspondence and Dependencies

Module: `WitnessedDifference.ResidueRefinement` (`lean4/WitnessedDifference/ResidueRefinement.lean`).
Dependencies verified via `#print axioms` on all five `DER-15022` theorems: strictly within
`{propext, Quot.sound}` (zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `admit`,
zero `native_decide`).

## 3. Rust Replay and Statement-Mutation Checks

- Kernel: `code/rust/src/spine/information/residue_refinement.rs` (`ContinuationTable`,
  `recovers_with_channel`, `audit_minimal_recovery`; exact integers, zero floats, checked lookups
  returning typed `Refused`).
- Finite check suite: `code/rust/checks/checks_g07/tests/test_residue_refinement.rs`
  (`der15022_exploratory_finite_continuation_recovery`: verifies the `n = 2` witness `m_min = 2`,
  the `n = 3` witness `m_min = 3` with exhaustive falsification of all `2^3 = 8` binary
  supplementary channels, and a multi-fibre `n = 5` witness achieving `max_rho d_rho = 3`).
- Lean statement mutation (`code/rust/checks/checks_g09/tests/test_residue_refinement_mutations.rs`):
  `M06` (flipping `¬ ContinuationDescends cont3Transmitted cont3Allowed` to `ContinuationDescends`)
  — rejected by Lean 4.33.0 under `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 4. Terms and Claim Hygiene Summary

Terms: `S0_lean_core_host` only.

1. **What it supports:** In finite operational presentation tables, identical transmitted reports
   can admit distinct allowed continuation sets, continuation-equivalence descends iff
   `allowed` is fibre-constant on `transmitted`, and exact minimum supplementary channel
   cardinality equals the maximum number of distinct continuation profiles inside any transmitted
   fibre (`m_min = 2` on the 2-state witness, `m_min = 3` on the 3-state witness).
2. **What it does not support:** It does not support any phenomenal, experiential, mind, or
   consciousness interpretation (`OWE-11004` stays open), nor does it establish physical dynamics
   or empirical claims about biological or machine observers.
3. **Narrowest defensible claim:** Continuation-equivalence fails to descend whenever a single
   transmitted report fibre contains multiple distinct allowed continuation profiles, and restoring
   it requires a supplementary channel of cardinality at least the maximum fibre profile count.
4. **Next test needed:** Decide in Wave 2 synthesis whether this finite operational continuation
   model should remain an auxiliary `Reasoning.ReportDescent` corollary or connect to explicit
   multi-observer handoff channels in future work, while keeping `OWE-11004` strictly open.
````

### `c3704b8b25726fa76f0a38dc76125383991a94d9:lean4/WitnessedDifference/ResidueRefinement.lean (lines 3145-3372)`
````lean
/-- Allowed continuation set over `k` candidate next steps represented as a boolean predicate. -/
abbrev ContinuationProfile (k : Nat) : Type := Fin k → Bool

/-- Two states permit identical continuations. -/
def ContinuationEquiv {n k : Nat} (allowed : Fin n → ContinuationProfile k) (x y : Fin n) : Prop :=
  ∀ u : Fin k, allowed x u = allowed y u

/-- Allowed continuations descend through transmitted report `transmitted`. -/
def ContinuationDescends {n k : Nat} {K : Type}
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) : Prop :=
  ∃ dec : K → ContinuationProfile k, ∀ x : Fin n, ∀ u : Fin k, dec (transmitted x) u = allowed x u

/-- A supplementary channel `supp : Fin n → Fin m` recovers continuation-equivalence alongside
`transmitted`. -/
def RecoversContinuation {n k m : Nat} {K : Type}
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k) : Prop :=
  ∃ dec : K → Fin m → ContinuationProfile k,
    ∀ x : Fin n, ∀ u : Fin k, dec (transmitted x) (supp x) u = allowed x u

/-- Constructive continuation lookup on `Fin n` (zero `Classical.choice`). -/
def findContinuation {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) (ρ : K) :
    Nat → ContinuationProfile k
  | 0 => fun _ => false
  | idx + 1 =>
    if h : idx < n then
      if transmitted ⟨idx, h⟩ = ρ then allowed ⟨idx, h⟩
      else findContinuation transmitted allowed ρ idx
    else findContinuation transmitted allowed ρ idx

private theorem findContinuation_spec {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k)
    (hfc : ∀ x y : Fin n, transmitted x = transmitted y → ContinuationEquiv allowed x y)
    (x : Fin n) :
    ∀ idx : Nat, x.val < idx →
      ∀ u : Fin k, findContinuation transmitted allowed (transmitted x) idx u = allowed x u := by
  intro idx
  induction idx with
  | zero => intro hx; omega
  | succ m ih =>
    intro hx u
    unfold findContinuation
    by_cases hm : m < n
    · rw [dif_pos hm]
      by_cases he : transmitted ⟨m, hm⟩ = transmitted x
      · rw [if_pos he]; exact hfc _ _ he u
      · rw [if_neg he]
        apply ih
        by_cases hxm : x.val = m
        · exact absurd (congrArg transmitted (Fin.ext hxm.symm)) he
        · omega
    · rw [dif_neg hm]
      apply ih
      have := x.isLt
      omega

/-- Constructive descent criterion for allowed continuations (`DER-15022`). -/
theorem continuation_descends_iff_fibre_constant {n k : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (allowed : Fin n → ContinuationProfile k) :
    ContinuationDescends transmitted allowed ↔
      ∀ x y : Fin n, transmitted x = transmitted y → ContinuationEquiv allowed x y := by
  constructor
  · rintro ⟨dec, hdec⟩ x y hxy u
    rw [← hdec x u, ← hdec y u, hxy]
  · intro hfc
    exact ⟨fun ρ => findContinuation transmitted allowed ρ n,
      fun x u => findContinuation_spec transmitted allowed hfc x n x.isLt u⟩

theorem recoversContinuation_iff_joint_fibre_constant {n k m : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k) :
    RecoversContinuation transmitted supp allowed ↔
      ∀ x y : Fin n, transmitted x = transmitted y → supp x = supp y →
        ContinuationEquiv allowed x y := by
  constructor
  · rintro ⟨dec, hdec⟩ x y ht hs u
    rw [← hdec x u, ← hdec y u, ht, hs]
  · intro h
    have hfc : ∀ x y : Fin n, (transmitted x, supp x) = (transmitted y, supp y) →
        ContinuationEquiv allowed x y := fun x y hxy =>
      h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    obtain ⟨dec, hdec⟩ := (continuation_descends_iff_fibre_constant
      (fun x => (transmitted x, supp x)) allowed).mpr hfc
    exact ⟨fun ρ s => dec (ρ, s), hdec⟩

/-- Exact pigeonhole lower bound for the minimal supplementary channel recovering
continuation-equivalence (`DER-15022`): `j` distinct continuation profiles inside one transmitted
fibre require at least `j` supplementary channel states. -/
theorem continuation_channel_lower_bound {n k m j : Nat} {K : Type} [DecidableEq K]
    (transmitted : Fin n → K) (supp : Fin n → Fin m)
    (allowed : Fin n → ContinuationProfile k)
    (hrec : RecoversContinuation transmitted supp allowed)
    (ρ : K) (e : Fin j → Fin n)
    (he : ∀ i : Fin j, transmitted (e i) = ρ)
    (hdist : ∀ i1 i2 : Fin j, ContinuationEquiv allowed (e i1) (e i2) → i1 = i2) :
    j ≤ m := by
  apply fin_injective_le j m (fun i => supp (e i))
  intro i1 i2 hsupp
  apply hdist
  exact (recoversContinuation_iff_joint_fibre_constant transmitted supp allowed).mp hrec
    (e i1) (e i2) ((he i1).trans (he i2).symm) hsupp

/-- Concrete 2-state continuation witness (`n = 2, k = 2`): identical transmitted report `0`,
distinct allowed continuation sets (`[true, false]` vs `[false, true]`), minimal supplementary
channel cardinality `m_min = 2` (`1` bit). -/
def cont2Transmitted : Fin 2 → Fin 1 := fun _ => 0

def cont2Allowed : Fin 2 → ContinuationProfile 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true

theorem twoState_continuation_recovery_exact_min :
    ¬ ContinuationDescends cont2Transmitted cont2Allowed ∧
    (∀ supp : Fin 2 → Fin 1, ¬ RecoversContinuation cont2Transmitted supp cont2Allowed) ∧
    RecoversContinuation cont2Transmitted (fun x : Fin 2 => x) cont2Allowed := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hfc := (continuation_descends_iff_fibre_constant _ _).mp hd
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl ⟨0, by decide⟩
    exact Bool.noConfusion hfc
  · intro supp hrec
    have hle := continuation_channel_lower_bound cont2Transmitted supp cont2Allowed hrec
      0 (fun i => i) (fun _ => rfl) (by
        intro i1 i2 heq
        match i1, i2 with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩))
    omega
  · rw [recoversContinuation_iff_joint_fibre_constant]
    intro x y _ hxy u
    rw [hxy]

/-- Concrete 3-state continuation witness (`n = 3, k = 2`): identical transmitted report `0`,
`3` distinct allowed continuation sets (`[true, false]`, `[false, true]`, `[true, true]`),
minimal supplementary channel cardinality `m_min = 3`. -/
def cont3Transmitted : Fin 3 → Fin 1 := fun _ => 0

def cont3Allowed : Fin 3 → ContinuationProfile 2
  | ⟨0, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => false
  | ⟨1, _⟩, ⟨0, _⟩ => false
  | ⟨1, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, _ => true

theorem threeState_continuation_recovery_exact_min :
    ¬ ContinuationDescends cont3Transmitted cont3Allowed ∧
    (∀ m : Nat, m < 3 → ∀ supp : Fin 3 → Fin m,
      ¬ RecoversContinuation cont3Transmitted supp cont3Allowed) ∧
    RecoversContinuation cont3Transmitted (fun x : Fin 3 => x) cont3Allowed := by
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hfc := (continuation_descends_iff_fibre_constant _ _).mp hd
      ⟨0, by decide⟩ ⟨1, by decide⟩ rfl ⟨0, by decide⟩
    exact Bool.noConfusion hfc
  · intro m hm supp hrec
    have hle := continuation_channel_lower_bound cont3Transmitted supp cont3Allowed hrec
      0 (fun i => i) (fun _ => rfl) (by
        intro i1 i2 heq
        match i1, i2 with
        | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨2, _⟩, ⟨2, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨1, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨0, _⟩, ⟨2, _⟩ => exact Bool.noConfusion (heq ⟨1, by decide⟩)
        | ⟨2, _⟩, ⟨0, _⟩ => exact Bool.noConfusion (heq ⟨1, by decide⟩)
        | ⟨1, _⟩, ⟨2, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩)
        | ⟨2, _⟩, ⟨1, _⟩ => exact Bool.noConfusion (heq ⟨0, by decide⟩))
    omega
  · rw [recoversContinuation_iff_joint_fibre_constant]
    intro x y _ hxy u
    rw [hxy]

/-! ## 4. Dependency audit (`#print axioms`, strictly within `{propext, Quot.sound}`) -/

#print axioms same_appendReport_iff
#print axioms residueCount_eq_zero_iff_recoverable
#print axioms boundary_cases_residue_and_class
#print axioms residueCount_append_le
#print axioms classCount_le_n
#print axioms classCount_append_ge
#print axioms separatingStep_progress
#print axioms firstConflictIndicator_separating
#print axioms continuation_policy_terminates_le_n_sub_classCount
#print axioms singletonPrefix_residueCount
#print axioms singletonPrefix_sharp_n_sub_one
#print axioms le_two_pow_minBits
#print axioms minBits_le_of_le_two_pow
#print axioms minBits_small_values
#print axioms transcript_lower_bound
#print axioms alternatingBit_simultaneous_halving
#print axioms iterAlternating_residue_exp_decay
#print axioms iterAlternating_maxFibreValues_le_one
#print axioms recoverable_of_maxFibreValues_le_one
#print axioms iterAlternating_exact_optimal_termination
#print axioms residueCount_le_sq
#print axioms iterAlternating_normalized_rate_q
#print axioms mult20_countercheck_certified
#print axioms sampleDecode_sound
#print axioms sampleDecode_visited_exact
#print axioms unvisitedCount_mono
#print axioms distinct_draws_cover_all_fibres
#print axioms distinct_draws_worst_case_sharp
#print axioms nat_bernoulli_inv_bound
#print axioms q_one_sub_pow_mul_le_one
#print axioms q_one_sub_pow_le_inv
#print axioms named_fibre_miss_bound
#print axioms expected_missing_mass_bound
#print axioms all_fibre_union_miss_bound
#print axioms two_equiprobable_fibres_refutes_unscaled_all_fibre_bound
#print axioms without_replacement_binomial_le_iid
#print axioms record_append_residue_law
#print axioms duplicate_channel_stall
#print axioms drift_return_family_quadratic_residue
#print axioms drift_return_refutes_every_polynomial_decay
#print axioms fixed_capacity_modulo_collision
#print axioms continuation_descends_iff_fibre_constant
#print axioms recoversContinuation_iff_joint_fibre_constant
#print axioms continuation_channel_lower_bound
#print axioms twoState_continuation_recovery_exact_min
#print axioms threeState_continuation_recovery_exact_min

end WitnessedDifference.ResidueRefinement
````
~~~

</details>

## Public response

## 1. Existing result reused

**Yes. Two cue sequences can have the same present tally and give different answers to the same later request.** In the protocol below, the tally says “one `dum`.” Asking for `ta, ta` succeeds on one sequence and returns `unavailable` on the other. Preserving the answer to **every** request of length at most two costs exactly **three supplementary symbols, or two fixed bits**. The encoder attains that cost without seeing the later request, the tally, or the target profile.

**Source receipt — CHECKED · STRUCTURAL RESULT.** These are readings of the supplied excerpts, not fresh builds. Main is `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`; local N3 is `c3704b8b25726fa76f0a38dc76125383991a94d9`.

| Pin and path | Result reused |
|---|---|
| Main, `lean4/SideRecordMinimum.lean` | `side_bits_iff` gives the exact fixed-width criterion for an unrestricted side encoder. `cube`, `ones`, `cube_maxMult`, and `cube_minSideBits` supply the three-bit carrier, its tally, and the existing count for recovering the whole row. |
| Main, `lean4/WitnessedDifference/SequentialRetention.lean` | `adequate_iff_proper` tests a summary of an **earlier observation**, not a function of whatever the decoder eventually sees. `lookup_decodes` supplies the shared decoder on listed inputs. |
| Main, `lean4/Reasoning/ReportDescent.lean` and `lean4/Reasoning/ReportClosure.lean` | `descends_iff_fibre_constant` gives the collision criterion for the stated integer readout interface; `closure_iff` makes the obstruction relative to the chosen reports. |
| Local N3, `lean4/WitnessedDifference/ResidueRefinement.lean`, lines 3145–3372 | `continuation_descends_iff_fibre_constant`, `recoversContinuation_iff_joint_fibre_constant`, and `continuation_channel_lower_bound` concern supplied Boolean permission profiles. `threeState_continuation_recovery_exact_min` attains three symbols on its fixture. The accompanying record is `dag/derivations/08_spine/der_15022_continuation_recovery.md`. |

## 2. Precise missing connection

N3 takes a table of permissions as input. Here the input is instead an **operation**: requesting a syllable either advances the cue sequence or ends the trial as unavailable. From that operation we derive the table, its equivalence classes, and an update rule for the retained answers.

The rule has a practical meaning. Someone holding the depth-\((k+1)\) profile need not reconstruct the source sequence to answer what remains after requesting `ta`. To answer a remaining word \(w\), read the old entry for `ta` followed by \(w\). What needs separate work is showing that an encoder with the specified earlier access can deliver such a profile at the counting bound.

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Status and contribution |
|---|---|
| Three-position cue sequence \(s=(a,b,d)\); `ta` \(=0\), `dum` \(=1\) | **CHOSEN.** The eight rows are a finite test domain. A request is one operation in this model; counting requests is not measuring presence. |
| Request \(u\), transition \(T_u\), stopped state \(\bot\) | **CHOSEN.** If \(u=a\), rotate to \((b,d,a)\); otherwise go to \(\bot\). Every request at \(\bot\) stays there. Stopping ends this trial, not every trial on the device. |
| Outcome and question family \(\mathcal C_{\le k}\) | **CHOSEN.** A word returns `ok` if all requests succeed, `unavailable` otherwise. The empty word returns `ok` on a live state and `unavailable` at \(\bot\). All binary words of length at most \(k\) are fixed before encoding; each is evaluated from the same starting state. The worked horizon is \(k=2\). |
| \(\Pi_k\), equivalence \(\sim_k\), and residual profile | **FORCED_FROM**(transition, terminal outcome, question family). \(\Pi_k(z)[w]=\operatorname{result}(w,z)\); \(z\sim_k z'\) means pointwise equality. The residual after \(u\) reads the entries indexed by \(uw\). |
| Original report \(q=a+b+d\); earlier observation \(O_1=(a,d)\) | **CHOSEN.** A tally is retained separately. The side encoder reads only the first and last load symbols. It does not read the middle symbol, tally, profile, or later question. |
| Retention task, comparison class, cost | **CHOSEN.** Answer every listed word exactly from \(q\) and one deterministic fixed-width message \(\tau(O_1)\). The decoder and codebook are shared and unpriced. The request is supplied at decoding. No extra information arrives through timing, retries, message length, or other channels. No receiving-clock rate is asserted. |
| Faithful loading and phenomenal identification | **OWED** for an application to an actual exercise. A correct codebook does not establish that the load readings came from the claimed act or identify its particular manner of being present. |

**Composition — PROVED · STRUCTURAL RESULT, on paper.** For live and stopped states alike,
\[
z\sim_{k+1}z'
\quad\Longleftrightarrow\quad
\operatorname{result}(\epsilon,z)=\operatorname{result}(\epsilon,z')
\ \land\ 
\forall u\in\{0,1\},\ T_u(z)\sim_k T_u(z').
\]
In particular, an operation cannot succeed on just one of two depth-\((k+1)\)-equivalent states: the one-letter word would separate them. When it succeeds on both, their successors agree at depth \(k\).

## 4. Proof or counterexample

**Proof of composition.** For every word \(w\),
\[
\operatorname{result}(uw,z)=\operatorname{result}(w,T_u(z)).
\]
This holds on a mismatch too: both sides return `unavailable`. If \(|w|\le k\), then \(uw\) is an entry in the old profile, giving the forward direction. Conversely, every word of length at most \(k+1\) is either empty or has a first request \(u\) and a suffix of length at most \(k\). The two terms on the right of the equivalence cover exactly those cases.

**Worked protocol — CHECKED · STRUCTURAL RESULT, by hand.** The table lists **all** successful nonempty words through depth two. Every other listed request returns `unavailable`. The side code is computed from \(O_1\) alone: equal endpoints give `00`, endpoints \(01\) give `01`, and endpoints \(10\) give `10`.

| Loaded row | Tally \(q\) | Encoder sees \(O_1\) | Successful one-letter word | Successful two-letter word | Side code |
|---|---:|---|---|---|---|
| 000 | 0 | 00 | 0 | 00 | `00` |
| 001 | 1 | 01 | 0 | 00 | `01` |
| 010 | 1 | 00 | 0 | 01 | `00` |
| 011 | 2 | 01 | 0 | 01 | `01` |
| 100 | 1 | 10 | 1 | 10 | `10` |
| 101 | 2 | 11 | 1 | 10 | `00` |
| 110 | 2 | 10 | 1 | 11 | `10` |
| 111 | 3 | 11 | 1 | 11 | `00` |

The live depth-zero class contains all eight rows. At depth one the classes are the two first-symbol classes. At depth two they are
\[
\{000,001\},\quad\{010,011\},\quad\{100,101\},\quad\{110,111\}.
\]
The stopped state is a separate class already at depth zero and is not an initial load row.

**Separating continuation.** Rows \(001\) and \(010\) both report \(1\). Both accept the first `ta`. Their successors are \(010\) and \(100\), respectively: the next `ta` succeeds only on the first. Thus the tally fails even on two cases that agree on **every one-request test**. Exact depth-two recovery from the tally alone is **REFUTED · STRUCTURAL RESULT**.

**Exact retention — PROVED · STRUCTURAL RESULT, on paper.** In tally order \(0,1,2,3\), the distinct depth-two profile counts are \(1,3,3,1\). In fact, *within a tally fibre*, recovering the first two symbols also determines the third by subtraction. This is why the existing cube count applies; there is no new counting theorem here. Instantiating `side_bits_iff` with the seven-entry profile gives
\[
 b_{\min}=\min\{b:3\le 2^b\}=2,\qquad 2^1<3\le 2^2.
\]
That lower bound applies also to the restricted encoder. Attainment under the restriction does **not** follow from `sideIndex`: that construction can inspect the source and target. Instead, use the endpoint code in the table. In each of the two three-profile fibres the codes `00`, `01`, `10` occur once each. The decoder looks up the row with the delivered tally and code, then tests the requested word against the successful words in that row. An unused key is a lookup failure, not the outcome `unavailable`.

In `SequentialRetention` terms, the side summary is \(\tau(a,d)\); the decoder reads it with \(q\) to obtain the whole profile. Equivalently, on the product of rows and listed questions, the later input is \((q,w)\) and the query is \(\operatorname{result}(w,s)\). Every word is offered on every row, so answering all such queries and recovering the finite profile are equivalent. For comparison, depths zero and one cost zero and one fixed side bits respectively: at depth one keep the first load symbol, and tally \(1\) has rows with both first symbols.

**Strongest access objection.** What if the encoder read only the first symbol and the purported last-symbol reading was reconstructed afterward? Then \(001\) and \(010\) give the *same encoder input*, the same tally, and different answers to `ta, ta`. No width of message computed from that first symbol can repair the collision. The endpoint reading is a substantive acquisition term, not bookkeeping.

**Proposed Lean 4.33 proof text — NOT RUN.** The two imports are the core-only modules at the main pin. No N3 branch import is needed.

```lean
import SideRecordMinimum
import WitnessedDifference.SequentialRetention

namespace T02Cue

structure Tape where
  a : Bool
  b : Bool
  d : Bool
  deriving DecidableEq

inductive Out where
  | ok
  | unavailable
  deriving DecidableEq

def step (u : Bool) : Option Tape → Option Tape
  | none => none
  | some s =>
    if u = s.a then some ⟨s.b, s.d, s.a⟩ else none

def result : List Bool → Option Tape → Out
  | [], z => if z.isSome then .ok else .unavailable
  | u :: w, z => result w (step u z)

def Same (k : Nat) (x y : Option Tape) : Prop :=
  ∀ w : List Bool, w.length ≤ k → result w x = result w y

theorem residual {k : Nat} {x y : Option Tape}
    (h : Same (k + 1) x y) (u : Bool) :
    Same k (step u x) (step u y) := by
  intro w hw
  have hl : (u :: w).length ≤ k + 1 := Nat.succ_le_succ hw
  exact h (u :: w) hl

theorem same_succ {k : Nat} {x y : Option Tape} :
    Same (k + 1) x y ↔
      result [] x = result [] y ∧ ∀ u, Same k (step u x) (step u y) := by
  constructor
  · intro h
    exact ⟨h [] (Nat.zero_le _), residual h⟩
  · intro h w hw
    cases w with
    | nil => exact h.1
    | cons u w => exact h.2 u w (Nat.le_of_succ_le_succ hw)

def asTape : List Bool → Option Tape
  | [a, b, d] => some ⟨a, b, d⟩
  | _ => none

def rows := SideRecordMinimum.cube.filterMap asTape
def report (s : Tape) := SideRecordMinimum.ones [s.a, s.b, s.d]
def early (s : Tape) : Bool × Bool := (s.a, s.d)

def tag : Bool × Bool → Nat
  | (false, true) => 1
  | (true, false) => 2
  | _ => 0

def tests : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true],
   [true, false], [true, true]]

def profile (s : Tape) : List Out :=
  tests.map fun w => result w (some s)

-- Independent expected outputs, not just distinct profile keys.
def expected2 (s : Tape) (w : List Bool) : Out :=
  if w = [] ∨ w = [s.a] ∨ w = [s.a, s.b] then .ok else .unavailable

theorem entries :
    ∀ s ∈ rows, ∀ w ∈ tests, result w (some s) = expected2 s w := by
  decide

theorem classes :
    ∀ s ∈ rows, ∀ t ∈ rows,
      profile s = profile t ↔ (s.a, s.b) = (t.a, t.b) := by
  decide

theorem count_profiles :
    SideRecordMinimum.maxMult rows report profile = 3 := by decide

theorem side_width (b : Nat) :
    (∃ side, SideRecordMinimum.SideBitsRecover rows report profile b side) ↔
      3 ≤ 2 ^ b := by
  rw [SideRecordMinimum.side_bits_iff, count_profiles]

theorem tag_range (a d : Bool) : tag (a, d) < 3 := by
  cases a <;> cases d <;> decide

open WitnessedDifference.SequentialRetention

theorem early_ok : Adequate rows early report profile tag := by decide

theorem shared_table :
    ∀ s ∈ rows, lookup rows early report profile tag
      (tag (early s)) (report s) = some (profile s) :=
  lookup_decodes rows early report profile tag early_ok

#print axioms same_succ
#print axioms entries
#print axioms side_width
#print axioms shared_table

end T02Cue
```

## 5. Actual verification evidence

- **Paper receipt:** Eight initial rows, seven questions per row. The empty request succeeds on each row; the table gives the successful word at each positive length and thereby specifies all 56 entries. The separating pair, four classes, fibre counts, endpoint code, and integer width inequality were checked by hand. The prefix decomposition is a paper proof for each finite horizon, not an extrapolation from those entries.
- **Source receipt:** The supplied `AGENTS.md`, main-module text, N3 excerpt, and N3 derivation record were read. The N3 record reports dependency bounds within `{propext, Quot.sound}` and prior checks for its own statements. Those are not results for this proof text. The supplied G07 audit is secondary to the pinned declarations used above. `CONTRIBUTING.md`, unexcerpted files, and checkout state: **NOT_INSPECTED**.
- **Execution:** Lean elaboration, kernel build, dependency printout, Rust tests, mutation tests, and shell commands: **NOT RUN**. Actual dependencies of the proposed text: unavailable. Repository integration: **NOT_IMPLEMENTED** by this call. No edits, pilot, delegated calls, or repair calls. Spend, elapsed time, and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

Jeremy’s starting proposal concerns **naming or distinguishing as it occurs**, including its particular manner of being present. On route P, hearing `ta, ta` *as a correction* rather than rehearsing those syllables can be the experiential starting term of a case, **ASSUMED · PHENOMENAL STARTING TERM** if supplied by the person exercising it. The successful two-letter word does not supply that term. Reading its record afterward is another possible act, not participation in the earlier correcting.

Route U offers a serious alternative: give the operation and its replacement tests priority **in the order of specification**, before a physical or phenomenal reading. Replacing the second `ta` with `dum` exchanges which of the two tally-one rows accepts the request. That constrains a structural role. Whether it constrains an independently identifiable manner of hearing a correction is a **CONJECTURE · BRIDGE CLAIM**, **NOT_PROVED** here. Route D would need a reason to identify such a manner from terms not already given experiential meaning; the prefix rule does not provide one.

A presented silence, the absence of a specified acknowledgement on a trial, a missing log, and a proposed absence of experience are different claims. Neither a cue word nor a new name establishes that its purported exercise occurred. Nothing in the bit count measures felt unity or personal continuity. Jeremy’s objection to AGI/ASI as undefined absolutes concerns those notions themselves, not just their certification; it is his stated position, not a consequence of this result.

**Stopping verdict:** Keep the operational theorem and the restricted encoder. Recovery through the tally alone is **NOT_DERIVABLE_UNDER_STATED_TERMS**; recovery through the enriched record is exhibited. Stop at this continuation family.

**One bounded next action:** If separately authorized, replay this single proof text against the main pin, retaining the exact checker hash, the 56-entry functional check, actual kernel output, and dependency printout before using it as a dependency.

**Executive handoff.** Jeremy, a tally can preserve how many times a syllable was loaded while losing whether a second `ta` can follow the first. We can say both what must be retained and how to retain it: three side symbols suffice, computed from the first and last load readings before the question arrives. The update rule is to read the old answer for the requested prefix followed by the remaining word. The counting theorem already exists; the contribution here is deriving its target from the cue operation and meeting its bound with the encoder’s actual inputs. That settles a question about what the record lets someone answer next, not how saying or hearing the syllable was present to them.