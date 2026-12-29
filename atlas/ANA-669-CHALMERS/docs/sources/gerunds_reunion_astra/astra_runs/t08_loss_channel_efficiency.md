# T08_loss_channel_efficiency — Loss and efficiency

## Summary

**Question.** Do equal detector efficiencies determine the score when every issued trial stays in the denominator?

**Recorded result.** At single-detector efficiency 1/2 the 8/3 fixture gives 7/6 under independent erasure and 7/3 under shared all-or-none erasure.

**Review.** The joint click law matters even when the single rates agree. This is a paper calculation under the specified fallback.

Manifest position 19 of 21. Model `gpt-6.2-astra`, effort `xhigh`, response `resp_06589e294370ea1a016aff67c3044087d2b459241d5ad881e1`. The submitted prompt is 165681 UTF-8 bytes and the public reply is 21249 UTF-8 bytes.

| Original | SHA-256 |
| --- | --- |
| [Request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t08_loss_channel_efficiency_request.json) | `0ca237d186d36b189f0a7172abcf8bafb5d5c83e19e7534e3c25074e13abcb33` |
| [Response envelope](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t08_loss_channel_efficiency_response.json) | `5e99d7aa0848d40dc92b571b8b3603345a788c76051aea254dac9a3c6d0311a0` |
| [Public output](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t08_loss_channel_efficiency_output.md) | `61b93be4a03ad064cbd601900145da6c038a2b1906082c717382af251be50dce` |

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
# TASK CONTEXT & MANDATORY RETURN CONTRACT (T08_loss_channel_efficiency)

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
# ASSIGNED TARGET (T08_loss_channel_efficiency)

8. A loss-channel theorem with honest efficiency assumptions
Central question: Which detector-loss assumptions actually determine the all-trial Bell score?
The team’s \(82.84\%\) calculation is correct for its independent-erasure, ideal-singlet benchmark. Equal marginal efficiencies alone do not justify it.
For unbiased underlying outcomes and setting- and outcome-independent erasure flags, let \(\eta_A,\eta_B\) be marginal detection probabilities and \(p_{AB}\) their joint probability. Then:
\[ S' = p_{AB}S_0+ 2(1-\eta_A-\eta_B+p_{AB}). \]Independent losses give \(p_{AB}=\eta_A\eta_B\). Shared all-or-none losses give a different result.
Here is the exact countercontrol I checked using the existing \(S_0=8/3\) table:
Loss process
Each wing’s efficiency
All-trial score
Independent erasures
\(1/2\)
\(7/6\)
Shared all-or-none erasure
\(1/2\)
\(7/3\)
Every trial is counted in both cases. One violates CHSH; the other does not. The marginal efficiency is identical.
The broader literature also does not treat \(82.8\%\) as a universal detector-efficiency requirement. [Phys. Rev. A](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.47.R747?utm_source=chatgpt.com)
Completion criterion: Define the local loss/default transformation, prove normalization and locality preservation, derive the simplified formula under its actual hypotheses, and include both controls.
Stop condition: Reject any substitution of \(\eta_A\eta_B\) for the joint detection probability without an independence premise.
This is more informative than another numerical check of \(0.828427\).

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
### `experiments/gerunds_reunion_astra/G05_output.md`
````markdown
# G05 — A Bell–CHSH extension to the reunion experiment

**Target and conclusion.** At reunion, match each ship record to a planet record by a trial identifier fixed before either measurement. The new question is not *how much time passed?* or *can we decode both records?* It is: **Can the outcome probabilities for all four setting pairs come from one setting-independent distribution of shared past information, with each station responding locally?**

Such an account predicts \(|S|\le 2\), even for stochastic devices. An imported singlet benchmark predicts \(S=2\sqrt2\) with the same trial protocol and with neither station’s outcome marginal depending on the remote setting. Unequal proper times are needed for neither result. They matter when certifying **which physical events were spacelike separated**, not when proving the inequality.

## 1. Source audit and scope

Repository pin for every path below: [`dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`](https://github.com/dbccpage/omega_codex/tree/40baab7b09c37182eba90b447afddadae48c2daa). **CHECKED** here means checked against the supplied excerpts or named ledger entries. A declaration named in a module header is not a newly inspected proof body. Repository `AGENTS.md`, contribution instructions, unexcerpted files, external repositories, and the current checkout were inaccessible: **NOT_INSPECTED**. There was no fresh kernel build or repository-wide Bell search.

| Pinned path | Declarations or entries | Reuse and limit |
|---|---|---|
| `lean4/Reasoning/WalkHolonomy.lean` | `Graph`, `Walk`, `tally_append`, `tally_reverse`, `exact_iff_closed_zero`, `reunion_scream` | Common-unit path tallies compose; the reunion fixture gives \(40-2=38\). A formal reverse subtracts a tally; it does not reverse aging. No setting or probability law here. |
| `lean4/Reasoning/ReportDescent.lean`; `lean4/Reasoning/ReportClosure.lean` | `descends_iff_fibre_constant`, `answers_iff_joint_descent`, `fibre_memory_bound`; `Same`, `Recoverable`, `closure_iff`, `residue_iff`, `faithful_report`, `relative_offset` | Use fibre constancy to check whether the delivered reports determine the declared query. A faithful tally answers its own query; failure through one report is not failure through every report. |
| `lean4/WitnessedDifference/SequentialRetention.lean`; `lean4/SideRecordMinimum.lean` | `adequate_iff_proper`, `lookup_decodes`, `adequate_of_decoder`; `side_bits_iff`, `sideIndex`, `tableDecoder` | A local summary may be read with a later remote report. An exact fixed-width side-record minimum needs a specified finite list, summary, profile, and shared decoder; it is not a Bell bound. |
| `lean4/OccurrenceLadder.lean` | `EvModel`, `ObservableNow`, `WitnessedAt`, `reread_makes_observable_retroactively` | Distinguish registration, a retained receipt, and what is decodable later. Minting or renaming an identifier does not produce an outcome event. |
| `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` | `LocalGlobalSystem`, `no_global_of_obstruction`, `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty`, `contextualityCompleteInstance` | The header identifies finite Mermin–Peres, GHZ, and Specker valuation examples and `H1Z2` witnesses via `WitnessedDifference.CechContextCohomology`. That imported module was not separately inspected. Completeness is an additional hypothesis; no probabilistic CHSH instance follows from the header. |
| `lean4/WitnessedDifference/MixingClassification.lean` | `classification`, `anisotropic_not_norm`, `quarter_turn_iff` | A classification of separable integer readouts under a specified mixing operation, not a two-qubit composition or measurement rule. |
| `dag/next_owed.md`; `dag/terms_ledger.md` | `OWE-11003`, `OWE-11004`; `S4_retention_state_bit` | Physical calibration and phenomenal identification are distinct obligations. A supplied retention term discharges neither. |

The mathematical source rows have role **STRUCTURAL RESULT**; the two obligations concern a **PHYSICAL BENCHMARK** and a **BRIDGE CLAIM**, respectively.

**Primary literature.** [Bell, *On the Einstein Podolsky Rosen paradox* (1964)](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195) uses the spin example’s perfect equal-direction anticorrelation and local sign responses in deriving a three-direction inequality. [Clauser, Horne, Shimony and Holt (1969)](https://doi.org/10.1103/PhysRevLett.23.880) give the four-setting-pair test that does not require observed perfect anticorrelation. Below I derive the modern *conditional-probability* formulation, not a transcription of Bell 1964; see also [Clauser and Horne (1974)](https://doi.org/10.1103/PhysRevD.10.526) for probabilistic objective local models. **Erratum audit:** the supplied S9 identifies the [CHSH erratum, *Phys. Rev. Lett.* **24**, 549 (1970)](https://doi.org/10.1103/PhysRevLett.24.549). Its citation is **CHECKED** against S9; its correction text is **NOT_INSPECTED** here. The historical audit is incomplete on that point. No original apparatus formula, count-rate substitution, or claim about what the erratum changed is used as a premise.

## 2. Terms and assumptions

Here **PROVED** means a paper consequence of named terms, not a Lean receipt. **S** = STRUCTURAL RESULT; **B** = PHYSICAL BENCHMARK. The probability model, spacetime, and finite comparison tables are scoped hosts for this test, not proposed starting terms for all occurrence.

| Term and status | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** one source, stations \(A,B\), fixed run of \(N\) scheduled attempts, two settings per station, binary signed outcomes | One undecomposed trial is a scheduled attempt, not necessarily a detected pair. The schedule supplies the count. Identifiers are assigned without consulting settings or outcomes. | ASSUMED; B |
| **CHOSEN:** local clocks, calibration, event regions, digitized timestamps, gate edges, local outcome assignment, record codebook | Make causal auditing and later decoding separate tasks. Clock origins are offsets; rate ratios are scales. The gate schedule fixes its own timing origin. No physical action boundary term is needed. | ASSUMED; B |
| **CHOSEN:** \(\lambda\), normalized nonnegative law, local response kernels | \(\lambda\) includes relevant shared past information and pre-choice device state. The weighting law is an assumption, not forced by a tally. | ASSUMED local hypothesis; S |
| **CHOSEN:** \(P(x,y)>0\) for every pair and \(P(\lambda\mid x,y)=P(\lambda)\) | Makes all four conditionals meaningful and supplies **one common mixture** for them. Does not require uniform settings or independence of \(x\) and \(y\) from each other. | ASSUMED local hypothesis; S |
| **CHOSEN:** \(P(a,b\mid x,y,\lambda)=P(a\mid x,\lambda)P(b\mid y,\lambda)\) | Local factorization, not merely equality of observed marginals. Spacelike separation motivates testing it; separation does not prove it or setting independence. | ASSUMED local hypothesis; S |
| **CHOSEN for this run:** fresh independent fair setting bits at the two wings, conditionally jointly uniform given prior history and pre-choice state | Simplifies the statistical test. No independence of device states, outcomes, or wins across trials is assumed. | ASSUMED; B |
| **CHOSEN:** product readout \(ab\) and signs \(+,+,+,-\) on \(00,01,10,11\). **FORCED_FROM**(common mixture, local kernels, these signs): local bound | Specifies exactly which statistic the reunion records must support. | PROVED below; S |
| **CHOSEN for comparison only:** two-qubit tensor product, singlet including its relative minus sign, calibrated axes, local projectors, Born weights | Supplies a different prediction. The state’s relative phase is not a clock offset. **OWED** for an actual run: preparation, transport, timing, and readout evidence. | ASSUMED inputs; B |

“Smallest” here concerns **setting and outcome alphabet sizes**, not the fewest trials or least costly apparatus. The task is to distinguish consistent single-station marginals from a joint local completion among bipartite, no-signalling setting tables. With just one setting at \(A\), one can sample \(a\) from its common marginal and then sample each potential \(b_y\) from \(P(b\mid a,y)\); zero-mass \(a\)'s do not matter. The other wing is symmetric. A one-valued outcome alphabet on a wing is trivial. Two settings and two outcome values on each wing suffice, as the benchmark below shows.

## 3. One trial: events, records, and separation

Publish the run key, slot numbers, station-specific gates, sign convention, and deadline rule **before** the run. The source attempts one preparation per slot. The key tells each station which attempt its gate serves; it does not tell it which setting to choose.

| Event | Record fields |
|---|---|
| Source preparation/emission \(P_i\) | `(run, slot i, source, local τ_prep, preparation/emission status, protocol version)`. A scheduled attempt is not evidence of successful emission. |
| Setting choice \(C_{ji}\), \(j=A,B\) | `(run, i, station, local τ_choice, setting bit, calibration version)`. Audit the earliest point at which setting information could leave the choice device. |
| Outcome registration \(O_{ji}\) | Local gate, raw click pattern, local registration time, binary sign and assignment flag. Exactly one accepted click: use its channel sign. No click, double click, or ambiguous pattern: latch \(+1\) locally by the deadline. |
| Local retention \(L_{ji}\) | Seal the keyed setting, sign, flags, timestamps, and version with a local retention timestamp and integrity check. This is a record **of** the registration, not the registration itself. |
| Transmission \(T_{ji}\), reception \(R_{ji}\) | Send the sealed payload with key and local send time; record receiving-clock arrival time and integrity status. Retransmission carries the same key and payload, not a new trial. |
| Comparison \(K\) | In the common future, timestamp the join against the original slot list. Decode both station rows, check integrity and timing, and tabulate \(N_{xy}^{ab}\). A human need not have watched or read either outcome. |

```text
C_A(x) ──→ O_A(a) ←── system ── P_i ── system ──→ O_B(b) ←── C_B(y)
              │                                      │
          retain A                               retain B
              │ send                                 │ send
              ▼                                      ▼
          receive A ────────→ compare slot i ←──── receive B
```

**Worked flat causal audit — PROVED conditional on the calibration envelopes; B.** Use an inertial chart only for this calculation. Put the source at \(0\) and the stations at \(-600\) and \(+600\) m, each station’s active region within 1 m of its nominal position. Relative to emission at \(t=0\), light reaches either nominal station at \(2.0014\,\mu\mathrm{s}\). Set the following *outer* envelopes, including synchronization error, jitter, switching, and the no-click latch:

- earliest setting availability through choice completion at either wing: \([1.40,1.50]\,\mu\mathrm{s}\);
- outcome gate through irreversible binary registration: \([1.90,2.30]\,\mu\mathrm{s}\).

For **both** \(C_A\) versus \(O_B\) and \(C_B\) versus \(O_A\), \(d\ge1198\) m and \(|\Delta t|\le0.90\,\mu\mathrm{s}\). Thus
\[
d^2-c^2\Delta t^2\ \ge\ (1198\ {\rm m})^2-(269.82\ {\rm m})^2>0 .
\]
The time margin is at least \(1198\,{\rm m}/c-0.90\,\mu\mathrm{s}>3.09\,\mu\mathrm{s}\). Store local proper times; calibration places their uncertainties in this chart. A bit available on an earlier cable or a default latched later than claimed requires **redoing the audit with those events**. Later report exchange is allowed.

**Transfer to ship and planet — obligation, not a completed audit; B.** Run the gates during separated dwell, not at the reunion point. Place a source with paths to both stations, schedule emissions and local gates using the two source-to-station null routes, and calibrate the measurement frames after transport. In G01’s ideal static radial benchmark, \(\tau_j=N_jt+\beta_j\). The least radial coordinate light time between fixed radii is
\[
\mathcal T_{PM}=\int_{r_P}^{r_M}\frac{dr}{cN(r)^2}.
\]
Convert each local choice and outcome envelope using its **own** offset and lapse. Require the largest absolute cross-event coordinate-time difference in **each direction** to be strictly less than the least light time over the actual spatial envelopes, with positive residual margin after uncertainties. For moving stations the obligation is to exclude intersection with the remote event region’s causal future **and** past in the chosen metric. Neither a redshift factor nor equal clock readings supplies that certificate.

The retained G01 distinction is exact: V compares **40 Julian years with 2 planet-hours**, \(R=175{,}320\); H compares **40 hours with 2 planet-hours**, \(R=20\). Round-trip readings are \(R(2\,\mathrm h)+T_M\) and \(2\,\mathrm h+T_P\), with travel contributions separate. For a stationary ship-to-planet video path of delay \(\mathcal T\), the planet reception window \([t_1,t_2]\) images the **retarded** ship interval \([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\), not the ship interval ending at reunion. None of these conversions reassigns a Bell slot.

**Pairing and exclusions.** Include every scheduled slot, including failed emissions and no-clicks. Do not match equal local timestamps, remove slow reports, require two clicks, or fit a coincidence window after seeing signs. A missing packet is *not* a locally latched \(+1\). Recover it from the sealed copy; if a setting or latch is irrecoverable, the fixed-run analysis is incomplete and makes no rejection. A failed causal audit withholds the spacelike-test interpretation; it does not authorize pruning offending rows. No outcome-based exclusions or retries of whole runs until success.

The record task is to recover the keyed setting/sign pairs and the flags and times needed for this audit. The decoder uses the shared field widths, units, deadline rule, sign codebook, and slot list. If \(L\) bits must cross a link of usable bandwidth \(\mathcal B\) bits per **receiving proper second**, the transfer requires \(\int\mathcal B\,d\tau_{\rm rec}\ge L\), counting information-bearing arrival times, end markers, and other side channels or disabling them. A steady signal map can compress a long emission interval into a short reception interval. There is no transmission-time floor set by the man’s elapsed years.

## 4. Local bound, completion, and finite data

**PROVED — STRUCTURAL RESULT.** Define
\[
E_{xy}=\sum_{a,b=\pm1}ab\,P(a,b\mid x,y),\qquad
S=E_{00}+E_{01}+E_{10}-E_{11}.
\]
At fixed \(\lambda\) put \(u_x=\sum_a aP(a\mid x,\lambda)\), \(v_y=\sum_b bP(b\mid y,\lambda)\). All lie in \([-1,1]\). Factorization gives the integrand \(u_xv_y\); setting independence gives the **same** normalized measure for all four integrals. Pointwise,
\[
|u_0(v_0+v_1)+u_1(v_0-v_1)|
\le |v_0+v_1|+|v_0-v_1|
=2\max(|v_0|,|v_1|)\le2.
\]
Integration proves \(\boxed{|S|\le2}\). No deterministic-device premise was used.

**Smallest eventual finite theorem signature** (mathematical statement, **NOT_IMPLEMENTED** here). Fix \(T=\{\pm1\}^4\), with \(t=(A_0,A_1,B_0,B_1)\), and \(g(t)=A_0(B_0+B_1)+A_1(B_0-B_1)\). The only input needed is a nonnegative weight on the 16 rows:
\[
\forall w:T\to\mathbb R_{\ge0},\qquad
\left|\sum_t w(t)g(t)\right|\le 2\sum_t w(t).
\]
Indeed \(g(t)=\pm2\), according as the surviving term has positive or negative sign. To apply the signature to stochastic devices, construct
\[
w(t)=\int d\rho(\lambda)
       \prod_{x=0}^1 P(A_x=t_{A_x}\mid x,\lambda)
       \prod_{y=0}^1 P(B_y=t_{B_y}\mid y,\lambda),
\]
where each factor denotes the corresponding *local kernel evaluated at the row value*. Summing out the unused coordinates gives exactly \(P(a,b\mid x,y)\); \(\sum_t w(t)=1\). Conversely a normalized \(w\) implements a local model by drawing a row independently of the settings and reading its two selected coordinates. This completion is a mathematical coupling, not four registrations on one trial. There is no difficulty forming an ordinary joint law of the **actually selected** \(x,y,a,b\); it is the common four-response completion that is at issue.

**Memory and sampling.** Let \(h=H_{i-1}\) contain the relevant prior trial history. With memory require \(P_i(\lambda_i\mid x,y,h)=P_i(\lambda_i\mid h)\), positive setting-pair probabilities given \(h\), and the same local factorization conditional on \((\lambda_i,h)\). The proof then holds given \(h\). If setting propensities vary with history, naive pooling can mix histories differently in the four cells. This run instead specifies \(P_i(x,y\mid\lambda_i,h)=1/4\).

The empirical \(\widehat E_{xy}=\sum_{a,b}abN_{xy}^{ab}/N_{xy}\) requires \(N_{xy}>0\); \(\widehat S>2\) is **not** a logical refutation. A predeclared one-sided test for the orientation below counts wins \(ab=(-1)^{xy}\) in the fixed \(N\) attempts. Conditional on any past, the local win probability is \(1/2+S_i(h)/8\le3/4\). Hence the upper tail for observed wins is bounded by the \(\mathrm{Binomial}(N,3/4)\) upper tail: at each step increasing the conditional win probability to \(3/4\) can only increase the tail, by backward induction. This does not assert independent devices or iid wins. No sample, significance level attained, or experimental violation is reported here.

## 5. No-signalling and the imported quantum comparison

The operational marginal requirements are
\[
\sum_b P(a,b\mid x,y)=P(a\mid x),\qquad
\sum_a P(a,b\mid x,y)=P(b\mid y).
\]
The common local mixture implies them by normalization of the remote kernel. **The converse is REFUTED** by the following distribution; the distinction is about statistics, not about who knows a result.

**Worked quantum benchmark — ASSUMED physical model; prediction PROVED from its terms; PHYSICAL BENCHMARK.** Prepare
\(\lvert\psi^-\rangle=(\lvert01\rangle-\lvert10\rangle)/\sqrt2\).
Measure the Pauli observable along the chosen local Bloch direction, with projectors \((I+a\,\mathbf n\cdot\boldsymbol\sigma)/2\) and analogously for \(b\). Choose
\[
\mathbf n_0=\hat z,\quad \mathbf n_1=\hat x,\qquad
\mathbf m_0=-(\hat z+\hat x)/\sqrt2,\quad
\mathbf m_1=(-\hat z+\hat x)/\sqrt2 .
\]
Each reduced state is \(I/2\). On the singlet, \(Z\otimes Z\) and \(X\otimes X\) have eigenvalue \(-1\), and the crossed expectations vanish. The tensor-product Born readout therefore gives
\[
P(a,b\mid x,y)=\tfrac14(1-ab\,\mathbf n_x\!\cdot\!\mathbf m_y),\qquad
(E_{00},E_{01},E_{10},E_{11})=(1,1,1,-1)/\sqrt2.
\]
Both marginals are \(1/2\); \(S=2\sqrt2\). This is the ideal delivered-pair, ideal-readout prediction, **not** a prediction of \(2\sqrt2\) for arbitrary losses with the deadline assignment. The inspected programme material does not supply this preparation and readout chain. Redshift, retention, report loss, and Gaussian-integer mixing do not derive it.

**Strongest protocol objection: seemingly unbiased record loss can manufacture a violation.** Let a classical source share three independent fair values: guessed settings \(u,v\in\{0,1\}\) and a sign \(r\). \(A\) clicks only if \(x=u\), returning \(r\); \(B\) clicks only if \(y=v\), returning \(r(-1)^{uv}\). All response decisions are local. Every setting pair has the *same* double-click rate \(1/4\). Yet on double-clicks \(ab=(-1)^{xy}\) always, giving \(S=4\) and uniform single-wing sign marginals in the selected data. Selection has changed the shared-state distribution differently for each context. On **all** trials with the proposed \(+1\) default, \(E_{xy}=[1+(-1)^{xy}]/4\) and \(S=3/2\). Thus even equal efficiencies, exact slot matching, and no-signalling marginals do not rescue a two-click-only analysis. **PROVED; STRUCTURAL RESULT**, not a claim about the travellers’ hardware.

## 6. Integration verdict

**Recommendation: add only a sound probability-marginal obstruction to the plan.** For a fixed family \(P_{xy}\), map the four setting pairs to the indices of `LocalGlobalSystem`; take the specified context distributions as local data, single-wing marginalization as overlap comparison, and a normalized nonnegative \(w\) with the four prescribed marginals as a global section. Restriction is marginalization. The strict witness \(|S(P)|>2\) is sound because applying that linear statistic after restriction would exceed its bound on every convex mixture of deterministic rows. It is **not** a completeness witness in one fixed orientation; [Fine (1982)](https://doi.org/10.1103/PhysRevLett.48.291) concerns the full binary compatibility problem, not the sufficiency of passing this one test.

In fact **all four outcome pairs have positive probability in each singlet context above**. No row is ruled out merely by checking which outcomes are possible. It is the *weights* that cannot be glued. This is why neither the existing valuation examples nor the existence of a decoder for the reunion reports proves the Bell result. A classical candidate retaining setting independence and local factorization obeys CHSH. A physical attribution of contrary data to failure of that account requires the trial, causal, and statistical audits.

**Phenomenal scope.** Jeremy’s **FIRST-PERSON ANCHOR** is exercising a distinction, including its particular manner of being present—not labeling a supplied man or world. G01’s main route P takes that manner as a **CHOSEN, ASSUMED PHENOMENAL STARTING TERM**. Its serious alternative U gives occurring distinction priority *in the order of specification*, not priority in physical time; the proposed dual interpretation remains a **CONJECTURE; BRIDGE CLAIM**. A route D identification from non-experiential terms is **OWED**, not furnished by CHSH. A presented absence, no click in a specified gate, a missing receipt, and a proposed absence of experience are four different claims. Neither a signed outcome nor its faithful report identifies presence, particular character, felt unity, participation, or continuity. Such identification is **NOT_DERIVABLE_UNDER_STATED_TERMS** without a bridge; no universal impossibility or actual philosophical zombie is thereby proved.

The reunion and starting proposal are Jeremy’s; this protocol is a planning recommendation. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for Bell factorization or the singlet. Jeremy’s objection to AGI/ASI as undefined absolutes remains his stated position, not a theorem of this test.

**Work record.** Supplied-source inspection and paper calculations only. No repository edits, build, pilot, claim allocation, external tool runs, or delegated model calls. Spend, elapsed time, and runtime configuration: unavailable.

### Executive handoff

Keep G01’s clocks and retarded video map. Add one scheduled pair attempt, two fresh local setting choices, two binary latches including no-click defaults, and an eventual keyed join per trial. Certify choice-to-remote-registration separation in both directions; the flat design has more than \(3.09\,\mu\mathrm{s}\) margin. The corresponding ship/planet margin is **NOT_PROVED** until worldlines and device envelopes are specified.

The new result concerns a common nonnegative weighting of 16 local response tables. It is independent of successful decoding and of conscious access. The singlet benchmark violates its bound without changing either remote marginal. Do not commission a new gluing framework, infer entanglement from elapsed time, or claim a completed erratum review.

**Smallest next proof:** write one finite sign certificate for normalized \(w\):
\[
2-S(\operatorname{marg}w)=4\sum_{t:g(t)=-2}w(t).
\]
**Stop** when the two cases \(B_0=B_1\) and \(B_0=-B_1\) account for all 16 coefficients and substitution of the four benchmark marginals would require a negative right-hand side. That suffices for the selected sound obstruction; no implementation or completeness claim is needed.
````

### `experiments/gerunds_reunion_astra/G09_bell_marginal_integration_output.md`
````markdown
# G09 — Finite Bell integration: reuse, no patch

**The requested probability-marginal model already exists at the supplied revision.** `ChshRepairFloor.IsLocal` asks whether one list of nonnegative weights on the sixteen local response tables reproduces every cell of all four contexts. The negative fixture is exactly `isoT 3 2` at denominator 12. The positive fixture is exactly `uniformT` at denominator 16, with the requested weight \(1/16\) on each response table.

The distinction is numerical: **the two fixtures have identical supports and identical single-wing marginals, but only one has a common nonnegative completion.** No new Bell module, probability framework, or solver is needed. **Focused Lean verification: NOT RUN.**

## 1. Sources, terms, and maps

The source pin throughout is `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, as supplied. **CHECKED — STRUCTURAL RESULT** below means checked against the supplied declaration bodies or the identified finite receipt, not a fresh checkout or kernel build. G05 is the earlier planning output at `40baab7b09c37182eba90b447afddadae48c2daa`; its proposed implementation is not evidence that the implementation is missing at the newer pin.

Unless qualified otherwise, declaration names below belong to `WitnessedDifference.ChshRepairFloor` in `lean4/WitnessedDifference/ChshRepairFloor.lean`.

| Terms | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** two settings and two signed outcomes per wing; `Assign` with fields `a0`, `a1`, `b0`, `b1` | Gives four contexts and sixteen candidate response tables. A table is a mathematical coupling, not four registrations on one trial. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** positive common denominator \(D\), `Nat` weight numerators, `Int` cell and score arithmetic | Represents exact rational probabilities. Normalization is `total m = D`; nonnegativity comes from the weight type. \(D\) is a numerical scale, not a clock or physical calibration. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** one weighting for every setting pair; each wing reads only its selected coordinate | Expresses the common-mixture and local-response terms of G05. Four independently chosen context weightings are not a completion. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** product readout and CHSH signs \(+,+,+,-\). **FORCED_FROM**(`agree`, `marg`, common weighting, these signs): score and deficit | Tests the weights, not just which outcomes are possible. No distribution of setting frequencies is needed to score the four conditional laws. | PROVED on paper; STRUCTURAL RESULT |
| **OWED** for an experimental reading: preparation, trial selection, calibration and causal audit. **OWED** separately: phenomenal identification | Neither obligation is discharged by a marginal table. No offset, phase, spacetime, or physical boundary term enters this calculation. | PHYSICAL BENCHMARK and BRIDGE CLAIM, respectively; NOT_PROVED here |

**Cell map.** Encode a positive outcome as bit 1 (`sgn true = 1`), a negative outcome as bit 0. For settings \(x,y\) and outcome bits \(u,v\), the context and cell are
\[
c=2x+y,\qquad j=4c+2u+v<16.
\]
Thus the requested display order \((++,+-,-+,--)\) uses offsets **\(3,2,1,0\)**, not \(0,1,2,3\). For list \(m\), `marg m j` adds precisely the numerators whose `alice` and `bob` outputs equal the cell bits. Dividing by \(D\) gives the context probability. Normalization is **per context**: `local_context_total` gives `ctxTotal l c = D` for \(c<4\) when `IsLocal D l`.

**Global-completion map.** Given rational \(w\), clear its denominators and list each `Assign` with numerator \(D w(t)\). Conversely, from a list, sum the numerators of all entries with the same assignment and divide by \(D\); omitted assignments have weight zero. This handles repetitions without treating them as additional response tables. `IsLocal D p` is exactly existence of such a list at scale \(D\), with `p j = marg m j` required only for \(j<16\).

**Overlap maps.** Put \(Q(x,y,u,v)=p(8x+4y+2u+v)\) on bits. For shared \(A_x\), sum over \(v\) and compare across \(y\); for shared \(B_y\), sum over \(u\) and compare across \(x\). These are exactly `aliceMarg 2 Q` and `bobMarg 2 Q` in `lean4/WitnessedDifference/NoSignallingCore.lean`, namespace `WitnessedDifference.NoSignallingCore`. Disjoint contexts restrict to total mass on the empty overlap. `NoSignalling` expresses the single-wing equalities; it does **not** assert `IsLocal`.

## 2. Sign certificate and fixtures

**PROVED on paper — STRUCTURAL RESULT.** `K` is G05’s \(g(t)\): it is `chshInt (toGlobal t)` from `lean4/WitnessedDifference/EmpiricalModel.lean`. The exact disjunction, rather than just the upper bound, is `deterministic_chsh` in `lean4/WitnessedDifference/SignedBellReconstruction.lean`, under the field-for-field map from `Assign` to its `Assignment`.

With the four assignment bits read most significant first in order \(A_0,A_1,B_0,B_1\), `deterministic_scores` in `lean4/CognitiveWarfare/ProbabilisticGluing.lean` gives the \(+2\) indices
\[
0,1,4,6,9,11,14,15.
\]
The complementary eight have score \(-2\). The supplied receipt independently records `basis_identity_2_minus_g_eq_4_indicator_all_16` for these sixteen rows. `score_cons` supplies the step from a point score to a weighted-list score. Consequently, with \(M_-\) the **numerator mass on rows of score \(-2\)**, not the mass of negative weights,
\[
2\,\texttt{total}(m)-\texttt{score}(\texttt{marg}\ m)=4M_-.
\]
Dividing by \(D=\texttt{total}(m)>0\) gives the requested normalized certificate. No separate named gap theorem in the repository is needed for this reuse result.

| Fixture | Context probabilities in requested order | Single-wing probabilities | \(E_{00},E_{01},E_{10},E_{11}\) | \(S\) |
|---|---|---|---|---:|
| `isoT 3 2`, \(D=12\) | \(00,01,10:(5,1,1,5)/12;\quad 11:(1,5,5,1)/12\) | \(6/12,6/12\) on either wing | \(2/3,2/3,2/3,-2/3\) | \(8/3\) |
| `uniformT`, \(D=16\) | All four: \((4,4,4,4)/16\) | \(8/16,8/16\) on either wing | \(0,0,0,0\) | \(0\) |

**Worked negative fixture.** `isoT 3 2` has numerator `3 + 2 * coeff j`, hence every cell is strictly positive. Each context sums to 12. In context \(00\) the correlation numerator is \(5-1-1+5=8\); in \(11\) it is \(1-5-5+1=-8\). Equivalently, `iso_score 3 2` gives score numerator 32. A completion would therefore require normalized mass \((2-8/3)/4=-1/6\) on the eight minus-score rows. This contradicts nonnegativity. At the native scale the direct source specialization is `iso_not_local 3 2 (by decide) 12`.

**Positive control.** The first conjunct `uniform_extension_not_matched.1` is `IsLocal 16 uniformT`. Its proof supplies **`allAssign.map (1, ·)`**, not merely a list with the same score. `uniform_marg 1 j` gives numerator 4 in each cell: fixing the two selected responses leaves four choices for the other two. The minus-score mass is \(8/16=1/2\), so the same certificate reads \(2-0=4(1/2)\). This establishes existence, not unique reconstruction.

Both fixture rows are **CHECKED — STRUCTURAL RESULT** against `section7_bell_rational_fixtures` in the supplied receipt. The implication “full support and consistent overlaps imply a common nonnegative weighting” is **REFUTED — STRUCTURAL RESULT** by the first row.

**Strongest implementation objection: exclusion at denominator 12 alone could be a lattice artifact.** In particular, the `D` in `iso_not_local 3 2 … D` varies while the *numerator table stays fixed*. That quantifier alone is not a rescaling argument. For any purported rational completion, choose a common denominator \(12k\), \(k>0\), clearing all sixteen weights. Its numerator table must agree on the sixteen cells with `scaleT k (isoT 3 2)`. By `score_scale` and `iso_score` its score is \(32k\); by `local_score_bound` it is at most \(24k\). This excludes **all rational completions**, not merely those whose denominators divide 12. It is not a report of a Lean theorem over `Real`.

## 3. Fit to the existing obstruction machinery

The following is a field-level mapping to `LocalGlobalSystem` in `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`, for fixed valid numerator data \(p\) at scale \(D>0\). It is a reuse specification, **NOT_IMPLEMENTED** here as a new wrapper.

| Schema field | Finite Bell interpretation |
|---|---|
| `Idx` | `Fin 4`, the setting-pair index \(c\). |
| `LocalSec c` | A vector \(v:\mathrm{Fin}\ 4\to\mathrm{Int}\) with \(v(o)=p(4c+o)\) for each outcome offset. It is inhabited by the specified context itself. |
| `GlobalSec` | The subtype of lists \(m\) with `total m = D` and `∀ j, j < 16 → p j = marg m j`. Its `Nonempty` proposition is equivalent to `IsLocal D p` by unpacking and repacking the witness. |
| `restrict c` | Return \(o\mapsto\texttt{marg}\ m\ (4c+o)\), using the global cell equations. |
| `ObstructionWitness` | `PLift (2 * (D : Int) < score p)`, a type as required by the schema. |
| `sound_obstruction` | Unpack a purported global list; the upper half of `local_score_bound D p` contradicts the strict witness. |

`LocalGlobalSystem.no_global_of_obstruction` packages this last implication. There is **no overlap field** in the schema: one must still compare the single-wing sums. Nor does absence of this one oriented witness construct a global list. For example, reversing Alice’s outcome signs in the negative fixture gives \(S=-8/3\): it passes the upper test but violates the lower bound. A `CompleteLocalGlobalSystem` with this witness would be incorrect for general context tables.

Two nearby results clarify the distinction. `FiniteSupportGluing.Supported` in `lean4/CognitiveWarfare/Source/FiniteSupportGluing.lean` asks whether a global assignment uses permitted local outcomes. Here **every** assignment does so, for both fixtures. `OmegaCodex.Reasoning.ReportDescent.descends_iff_fibre_constant` in `lean4/Reasoning/ReportDescent.lean` asks whether a readout is determined by a specified report. Even receiving every probability cell exactly would leave the negative fixture obstructed. Neither result needs modification.

## 4. Focused verification record

- **Fresh Lean command:** none — **NOT RUN**. **Exit status:** unavailable; no process was started. **Revision:** supplied pin above. **Repository patch:** none. **Fresh `#print axioms` output:** unavailable.
- **Governance:** supplied root `AGENTS.md` read. `CONTRIBUTING.md`, any additional applicable proof policy, the actual checkout and installed toolchain were **NOT_INSPECTED**; no shell or repository tool was available. The source identifies a Lean 4.33 core host; that is not an observed runtime configuration.
- **Prior finite check:** `independent_verification_receipt.json` records `pwsh -NoProfile -File experiments/gerunds_reunion_astra/verify_independent_claims.ps1`, checker SHA-256 `70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`. The relevant groups are `g05_16_row_chsh_sign_certificate` and `section7_bell_rational_fixtures`. Neither the command nor the hash was independently rerun here; the receipt expressly excludes a Lean build.
- No tracked edits, delegated calls, gate changes, or publication actions. Spend, elapsed time and actual model configuration: unavailable.

**One bounded next action:** after checking the contribution instructions in an isolated checkout at the pin, run the following **unverified scratch check**, not a new repository module. It tests the common-denominator objection as well as the two source specializations. Proposed command from the pinned Lake project directory, with the text below saved outside the repository as `/tmp/G09Review.lean`:

```sh
lake build +WitnessedDifference.ChshRepairFloor +WitnessedDifference.NoSignallingCore &&
  lake env lean /tmp/G09Review.lean
```

```lean
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.NoSignallingCore

namespace G09Review
open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.NoSignallingCore (aliceMarg bobMarg)

private def q (x y a b : Nat) : Int := isoT 3 2 (8*x + 4*y + 2*a + b)

theorem negativeCells : ∀ x y : Fin 2,
    ctxTotal (isoT 3 2) (2*x.val + y.val) = 12 ∧
    (∀ a b : Fin 2, 0 < q x.val y.val a.val b.val) ∧
    (∀ a : Fin 2, aliceMarg 2 q x.val y.val a.val = 6) ∧
    (∀ b : Fin 2, bobMarg 2 q x.val y.val b.val = 6) ∧
    (q x.val y.val 1 1 - q x.val y.val 1 0 -
     q x.val y.val 0 1 + q x.val y.val 0 0 =
       if x.val = 1 ∧ y.val = 1 then -8 else 8) := by decide

theorem controls :
    (∀ D, ¬ IsLocal D (isoT 3 2)) ∧ IsLocal 16 uniformT ∧
    score (isoT 3 2) = 32 ∧ score uniformT = 0 :=
  ⟨iso_not_local 3 2 (by decide), uniform_extension_not_matched.1,
   iso_score 3 2, by decide⟩

theorem scaledExclusion (k : Nat) (hk : 0 < k) :
    ¬ IsLocal (12*k) (scaleT k (isoT 3 2)) := by
  intro hl
  have h := (local_score_bound _ _ hl).2
  rw [score_scale, iso_score, Int.natCast_mul] at h
  change (k : Int) * 32 ≤ 2 * (12 * (k : Int)) at h
  omega

#print axioms negativeCells
#print axioms controls
#print axioms scaledExclusion
end G09Review
```

## Executive handoff

**Stop at reuse.** The existing `marg` map and `IsLocal` predicate already express the requested completion problem. The negative fixture has no rational nonnegative completion at any common denominator; the positive control has precisely the requested uniform sixteen-row witness. What remains is a focused kernel receipt, not new Bell mathematics.

This is a **STRUCTURAL RESULT**. The reunion and the **FIRST-PERSON ANCHOR** of distinguishing as an occurring act, including its particular manner of being present, are Jeremy’s. The G05 protocol is a planning proposal; neither commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for the algebra. On route P, experiential presence is a chosen **PHENOMENAL STARTING TERM**. On the serious alternative U, occurring distinction has priority in the *order of specification*, not in physical time; the proposed physical and phenomenal readings remain a **CONJECTURE — BRIDGE CLAIM**. Route D would owe a derivation from terms not already experiential. Presence, particular character, felt unity, participation and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from these probability tables. The result neither establishes a quantum preparation nor changes Jeremy’s stated objection to AGI/ASI as undefined absolutes.
````

### `experiments/gerunds_reunion_astra/FINAL_TEAM_REPORT.md`
````markdown
# Final Team-Validated Consolidated Report: `gerunds_reunion_astra`

**Deliverable:** `experiments/gerunds_reunion_astra/FINAL_TEAM_REPORT.md`  
**Date (UTC):** 2026-11-19  
**Swarm Synthesis Role:** Stage 4 (`report_synthesizer`), consolidating Stage 1–3 outputs (`00`–`11` in `experiments/gerunds_reunion_astra/team_review/`) and primary-source/git/script verifications across Philosopher of Science #1 (`07`), Philosopher of Science #2 (`08`), Physicist #1 (`09`), Physicist #2 (`10`), Lean 4 & Rust Developer (`00`, `11`), and Adversarial Falsifier (`06`).  
**Repository Baseline:** `c:\Users\a343o\source\repos\omega_codex` (read-only inspection of `origin/main`, `N1`–`N4`, and isolated `$env:TEMP` Lean 4.33 / `pwsh` execution; zero preserved files modified, zero working-tree changes outside this deliverable and agent scratch).  
**Terms & Claim Discipline:** Every result below holds only on declared **terms** (`Terms`, `supplies_terms`, `holds_on`, `receipt` per `AGENTS.md`), separates formal distinction, structural obstruction, operational specification, and performed witnessing, and strictly partitions all six evidence kinds (`source_inspection`, `exact_finite_check`, `paper_proof`, `kernel_build`, `stipulated_case`, `reported_result`).

---

## 1. Where We Are

### 1.1 State of `experiments/gerunds_reunion_astra/`

The experiment directory preserves its complete historical record untouched alongside the new `team_review/` deliverables (`00`–`11`) and this final report:

- **Primary discussion & working notes (`3` Markdown files):**
  - `gerunds_reunion_master_notes_and_astra_prompts.md` (`338,768` B, SHA-256 `27f8117a0bdceb750281027a72612cb81a2e5cc5376662063a9c0efd928cdd6d`, embedded Archives A–F and prompts `G00`–`G07`).
  - `calculus_of_gerunds_gemini_prompt_pack.md` (`61,002` B, SHA-256 `6492e4ddc8ecdc3e84c9fc360c7e84647772c717a17f22941920ab231b1cb3e5`, local copy of review v0.2 retaining Jeremy's Section 12 naming correction).
  - `reunion_problem_working_note_v01.md` (`48,464` B, SHA-256 `954fb454421ae3e18818a856ba3d974411284830be7eb69c89de6b2c3ce071c7`, separate four-object reunion worked example).
- **Codex Astra (`gpt-6.2-astra`) packets & manifest (`11` runs, `33` request/response/output files + `run_manifest.json`):**
  - `G01`–`G07`, `G03_addendum`, `G06_followup`, `G07_pinned_neon`, and `G09_bell_marginal_integration`, plus `run_manifest.json` (`9,997` B, `updated_utc`: `2026-11-19T19:34:06.3784962Z`). All 11 runs executed with tools disabled (`cached: false`), and `G09` records `origin_main_baseline_sha = c2459e8700cea40e0d9287dcf48fd0f267dbc50c`.
- **Prior syntheses, review packets & reviews (`8` Markdown files):**
  - `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET.md`, `REVIEW_PACKET_v2.md`, `REVIEW_G01_G03.md`, `REVIEW_G04_G07.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, and `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`.
- **Verification / export scripts & preserved receipts (`4` `.ps1` + `4` output artifacts, plus `4` prompt-runner `.ps1` scripts):**
  - `verify_finite_checks.ps1` $\to$ `finite_verification_receipt.json` (`736` B, SHA-256 `438427c8f0d1b1e6c8c4995e124c184fe40c02f06bd866c68757d253d2d6a80f`).
  - `verify_g04_g07_and_neon.ps1` $\to$ `g04_g07_and_neon_receipt.json` (`2,176` B, SHA-256 `cf6b3d728aea89265136201b3d9065b28a38a50a9cbbfbf8230191d3b8a86000`).
  - `verify_independent_claims.ps1` (`28,689` B, SHA-256 `284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`, `2026-11-19T19:38:13.463Z`) $\to$ `independent_verification_receipt.json` (`8,408` B, SHA-256 `5f2639f5b00f986b845d5679f13b4df811aba780ca4789c2840283c4b446d4f6`, `2026-11-19T19:38:18.792Z`).
  - `export_n2_n4_bundle.ps1` $\to$ `N2_N4_EVIDENCE_BUNDLE.md` (`139,490` B, SHA-256 `c9b0bf79e471aa9b66088b0254cce5d325e6b815268d9d5c642ae680cfa6f17b`).
  - Runner scripts (`run_gerunds_prompts.ps1`, `run_g03_addendum.ps1`, `run_next_astra_tests.ps1`, `run_g09_bell_integration.ps1`) and Stage 1–3 swarm reviews (`team_review/00_*` through `11_*`).

### 1.2 Git Topology: `origin/main` and `N1`–`N4`

Read-only `git rev-parse`, `git merge-base`, and `git show` inspection establishes the exact commit layout:

| Tag | Full 40-Char SHA | Ancestor of `origin/main`? | Branch / Merge-Base | Verified Role (`source_inspection`) |
|---|---|---|---|---|
| `origin/main` | `c2459e8700cea40e0d9287dcf48fd0f267dbc50c` | `true` (`HEAD`) | `remotes/origin/main` | Stage 10 integration (`DER-14900..14901`, `#344`); baseline for `G09`. |
| `N1` | `40baab7b09c37182eba90b447afddadae48c2daa` | `true` | `origin/main` (merge-base `40baab7b...`) | **PR #339 baseline snapshot** (`3` lines in `code/rust/src/spine/information/relativity_stage7.rs`); `DER-14602` (`QuadraticPathHolonomy.lean`) was already merged prior to `40baab7b`. |
| `N2` | `57939fb502e184eef8c064774130b3e9aa3b4ac9` | `false` | Local `w1/gate0-correspondence` (forks `17dab78bac882bfba8a4562b76df6bfb1da43496`) | Gate 0 (`DER-15009`): `FiniteCorrespondenceGate.lean` (`0` `sorry`/`axiom`), Rust mirror, tests, no committed `lean_receipts/*.json`. |
| `N3` | `c3704b8b25726fa76f0a38dc76125383991a94d9` | `false` | Local `w2/t1c-reasoning-refinement` (forks `17dab78b...`) | Test 1c (`DER-15020..15022`): `ResidueRefinement.lean` (`0` `sorry`/`axiom`), Rust mirror, tests, no committed `lean_receipts/*.json`. |
| `N4` | `41ef3500ac107382b4c7d69f6a09a178f726033d` | `false` | Local `w2/t4-engine-adapter` (forks `17dab78b...`) | Test 4 (`DER-15050`): `EngineObstructionGate.lean` (`0` `sorry`/`axiom` declarations), Rust mirror, `anomalon#1715` link, no committed `lean_receipts/*.json`. |

All 13 primary/secondary Lean 4.33 modules referenced across `G01`–`G09` (within the 18-module `origin/main` Bell/holonomy/descent inventory inspected across `03`/`04`) are **byte-identical** between `40baab7b` (`N1`) and `c2459e87` (`origin/main`), sit in `lakefile.toml` roots, contain zero `sorry`/`admit`/`axiom` declarations, and match **7 committed repository receipts** (`Lean 4.33.0`, axioms `["Quot.sound", "propext"]`) across **5 `dag/derivations/` parent directories** with **4 Linux (`x86_64-unknown-linux-gnu`) and 3 Windows (`x86_64-w64-windows-gnu`) target triples** (verified directly via `git show c2459e87:...`, resolving the `2 Linux / 5 Windows` miscount in `06` and `11` and the `4` directory miscount in `06`).

### 1.3 Read-Only `.ps1` Re-Run Outcomes & Discovered Verification Defects

Copying `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` into an isolated `$env:TEMP` sandbox and executing via `pwsh -NoProfile -File` produced **exit code `0`** on all three scripts, leaving all preserved receipt SHA-256 hashes unchanged and matching every preserved JSON field (modulo `checked_utc`, sibling-receipt hashes inside `$env:TEMP`, and unordered `@{}` hashtable key order). However, Stage 1–3 audits uncovered **eight concrete verification defects**:

1. **Tautological `Group 7` check (`verify_independent_claims.ps1:199-203` & `verify_g04_g07_and_neon.ps1:64-68`):** `$g06FoilBitDecodes` groups a 2-row hardcoded table by `"$($_.byte)|$($_.foil_side)"`, which takes 2 distinct keys (`card_centre_selected|left_dark` vs `card_centre_selected|right_light`). Every group is a singleton regardless of `predicted_sign` or `order` (`order` is dead metadata, and the `byte`-only 0-bit collision is never tested). R3a confirmed `$g06FoilBitDecodes` still returns `True` when both `predicted_sign` entries are replaced with `"WRONG"`.
2. **`Group 4` fixture substitution (`verify_finite_checks.ps1:55-68` vs `verify_independent_claims.ps1:96-109`):** `verify_finite_checks.ps1` checks `G03_addendum_output.md:48-49`'s exact inputs (`f=swap, g=const(1), u=v=w=0` and `changed_middle` `u=0,v=1,v'=0,w=1`), whereas `verify_independent_claims.ps1` silently substitutes `(f=id, g=const(1), u=0,v=1,w=0)` and `(u=0,v=0,v'=1,w=0)`.
3. **`verify_g04_g07_and_neon.ps1` hardcoded postselection & `null` sign:** Lines `121–124` hardcode `$selE = @(1,1,1,-1)` and `$allE_num = @(1,1,1,0)` instead of enumerating the 8 `(u,v,r)` tuples (fixed in `verify_independent_claims.ps1`), and line `62` sets `NoWarrantedJudgement.predicted_sign = $null` while granting `entry_premises` (fixed to `"+"` in `verify_independent_claims.ps1:186` and `G06_followup_output.md:14`).
4. **In-place receipt overwrite default & unordered serialization:** All three `.ps1` scripts overwrite `.json` receipts directly in `$OutDir` (no `--check-only` or `--out` switch), and the first two serialize unordered `@{}` hashtables.
5. **`G09` stale `checker_sha256` drift (`19:34:06Z`–`19:38:18Z`):** `G09_bell_marginal_integration_output.md:79` (completed `19:34:06.339Z`, request at `19:30:09.320Z`) records `verify_independent_claims.ps1` SHA-256 `70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`, whereas the preserved script (`19:38:13.463Z`) and `independent_verification_receipt.json` (`19:38:18.792Z`) carry `284b761d...` — an unflagged edit 4 minutes after `G09` finished.
6. **`export_n2_n4_bundle.ps1` LF-normalization mismatch:** Lines `16–20` join `git show` lines with `"`n"` lacking trailing newlines (`Get-TextSha256`), so bundle hashes differ from raw `git cat-file blob` SHA-256s (e.g., `N2:FiniteCorrespondenceGate.lean` raw `60,288` B SHA-256 `44c5f1002333dbb269c3a08e7f944f4455a9438258727ef3588ce7c54d1c6ad7` vs bundle `59,251` chars SHA-256 `bac95ee7b396e35d6cc67943085895f973cc130178f7fc7721d5977f44dd0fbb`).
7. **Phantom Python script reference:** `REVIEW_SYNTHESIS_AND_RECEIPTS.md:133,147` prescribes `python verify_finite_claims.py --output independent_verification.json`, which does not exist and contradicts `AGENTS.md` (*"holds no Python"*).
8. **Receipt directory & target-triple layout at `c2459e87`:** Verified directly across **5** `dag/derivations/` parent subdirectories (`03_finite_obstruction`, `08_spine`, `09_information`, `12_reasoning`, `integration`), split **4 Linux** (`wdp_chsh_repair_floor_verification.json`, `signed_bell_reconstruction/lean.json`, `reasoning_walk_holonomy_verification.json`, `reasoning_report_descent_verification.json`) and **3 Windows** (`no_signalling_core/lean.json`, `wdp_local_global_obstruction_schema_verification.json`, `wdp_quadratic_path_holonomy_verification.json`).

### 1.4 Corpus-Wide Legacy `Terms` & Claim Hygiene Drift

A read-only regex scan across all 23 preserved `.md` files in `experiments/gerunds_reunion_astra/` confirms that **18 preserved historical files** (primary notes, Astra outputs `G01`–`G07` / `G03_addendum` / `G09`, v1 syntheses/reviews) retain deprecated A-word terminology or forbidden hype words (often inside negated statements), whereas `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`, `REVIEW_PACKET.md`, `G06_followup_output.md`, and `N2_N4_EVIDENCE_BUNDLE.md` have `0` exact hits under the 5-term / 14-hype lexicon. All preserved files remain untouched per `AGENTS.md` and `ORIGINAL_REQUEST.md` R4. Within `team_review/`, `00`–`10` have `0` hits; `11_lean_rust_dev_revised.md` contains `2` literal audit-quote hits (one forbidden P-verb quote and one legacy A-word quote). This final report holds strictly at **`0` hits** under both whole-word and substring regex scans.

---

## 2. What We Derived (Strictly Separated from Assumed, Stipulated, and Reported)

### 2.1 Comparative Epistemic Partition

| Category | Definition | What Falls Here in This Evaluation |
|---|---|---|
| **Derived (`kernel_build`, `exact_finite_check`, `paper_proof`)** | Statements checked by Lean 4.33 kernel, exact finite/rational scripts, or conditional paper derivations from explicit terms. | Isolated Lean 4.33 builds (`G09Review` `12 * k` exclusion, R3a's zero-axiom `CrossCheck.cross_exclusion`, `N4` `EngineObstructionGate` 25 theorems, repaired `Type 0` `ProbeN1_ok` / `CrossCheck.reunion_phase_descent`); non-tautological `.ps1` arithmetic Groups `1`–`6`, `8`–`14`; R2's 1-orientation CHSH blind-spot counterexample (`S_std = 0`, `S_alt = 8/3`); $\eta_{\text{crit}} = 2(\sqrt{2}-1)$; `G01` stationary GR bounds & `2 - S = 4 m_-` identity. |
| **Assumed (Explicit Terms / Scope)** | Domain hypotheses required for a derivation to have force (`Terms`, `holds_on`). | Common-measure setting independence & local factorization (`G05`); stationary Schwarzschild metric & $N_M \ll 1$ near-horizon expansion ($r_s \gg 2R\ell_P \approx 20\text{ m}$, `G01`); fixed slot alignment `F b_u = b_v f` and identical middle look `v` (`G03_addendum`); `A : Type 0` and `[DecidableEq A]` (`N1`); symmetric detection efficiency $\eta$ (`G05`). |
| **Stipulated (`stipulated_case`)** | Toy fixtures, narrative vignettes, and oracle columns fixed by hand to exercise models. | Four-object reunion story, Cases V ($R = 175{,}320$) & H ($R = 20$), camera grant; `G04` 3-row table; 5-state 25-pair two-look table (`foil_given` oracle bit); external `H_i` accuracy/link term outside $\Gamma_c$; `G06` 3-case grey card (`entry_premises_status = "assumed_for_this_case"`); `G05` `+1`-latch rule & imported singlet $S = 2\sqrt{2}$. |
| **Reported (`reported_result`)** | Unreproduced telemetry, unexecuted test counts, or external-repo claims cited in docs. | Unfinished `N2` & `N3` Lean builds; **all** `N2`–`N4` Rust (`4/4`) and Lean mutation (`6/6`) test counts; `anomalon#1715` (`da87c7b3dea`, draft PR, `60` cases, `261` Rust / `66` pytest, `OWE-11000` open) & `TFQM@8938928218`; historical `2026-11-11` Python-era `test_chsh_repair_floor_mutations.json`; `run_manifest.json` API telemetry; 1970 CHSH erratum inspection (`REVIEW_G04_G07.md:189`). |

### 2.2 Findings Partitioned Strictly Across the 6 Evidence Kinds

#### 1. `source_inspection`
- **`origin/main@c2459e87` & `N1@40baab7b`:** Byte-identical across the 7 primary Lean 4.33 modules (`total / non-blank` lines verified via `git show c2459e87`):
  - `lean4/WitnessedDifference/ChshRepairFloor.lean` (`861 / 734`, SHA-256 `816813f7490a95c85784e10108d60109b4b756d8d5b8650edc3b53de9c3370dc`)
  - `lean4/WitnessedDifference/NoSignallingCore.lean` (`274 / 239`, SHA-256 `e9c5714fdd436b13a4a6df472b99a1af4c51ff151669f77e9b8a01f61a6b0e91`)
  - `lean4/WitnessedDifference/SignedBellReconstruction.lean` (`244 / 213`, SHA-256 `6b1d61521d653d9dfcb20a8f662a2215456c498b2a8c7596459645a58dd8d826`)
  - `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` (`671 / 600`, SHA-256 `5b0ffcaf838a83b15ad4710adb3b641767a2bc4bfb92f894f6c1fb418ef06427`; lines `87–94` define `LocalGlobalSystem` with **no** overlap-compatibility field)
  - `lean4/Reasoning/WalkHolonomy.lean` (`225 / 183`, SHA-256 `a6ed1cf1a45a94dd16e7a9f0f51348a61d8c42bb130d550f78cbe5d3a30d2cc9`)
  - `lean4/Reasoning/ReportDescent.lean` (`233 / 204`, SHA-256 `caf5f2220bade7199aa8260745efb5639c73d6f76f689ae83a75e89aeecc3d2e`)
  - `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` (`358 / 323`, SHA-256 `fc0d2ce2eff159ba42a8601f4b24a3abcefa46e60abee6f4e3285c605c27a1a1`)
- **Expanded `origin/main` inventory (`13` / `14` / `18` / `19` reconciliation):** Beyond the 7 primary modules, `00`/`01` inspected 6 secondary modules (`ReportClosure.lean` `237/208`, `PathAction.lean` `340/275`, `QuadraticPathSum.lean` `364/326`, `SideRecordMinimum.lean` `592/501`, `OccurrenceLadder.lean` `669/564`, `SequentialRetention.lean` `307/260`), and `03`/`04` inspected additional `origin/main` modules (`CechContextCohomology.lean` `740` total, `EmpiricalModel.lean` `175`, `EmpiricalRepair.lean` `125`, `ProbabilisticGluing.lean` `581`, `FiniteSupportGluing.lean`, `TsirelsonOperatorSOS.lean`, `ContextualFractionCertificates.lean`, `NoisyTriangleMarginals.lean`, `BellFragmentBoundary.lean`, `BellFragmentGluing.lean`, `MixingClassification.lean`, `Paper003Bell.lean`, `SheafContextuality.lean`). All inspected `origin/main` Lean files contain `0` `sorry`/`admit`/`axiom` declarations.
- **7 committed `origin/main@c2459e87` Lean receipts (`7/7` raw blob SHA-256 matches, `4` Linux / `3` Windows triples across `5` `dag/derivations/` subdirs):**
  1. `dag/derivations/integration/lean_receipts/wdp_chsh_repair_floor_verification.json` (`x86_64-unknown-linux-gnu`)
  2. `dag/derivations/03_finite_obstruction/signed_bell_reconstruction/lean.json` (`x86_64-unknown-linux-gnu`)
  3. `dag/derivations/12_reasoning/lean_receipts/reasoning_walk_holonomy_verification.json` (`x86_64-unknown-linux-gnu`)
  4. `dag/derivations/12_reasoning/lean_receipts/reasoning_report_descent_verification.json` (`x86_64-unknown-linux-gnu`)
  5. `dag/derivations/09_information/no_signalling_core/lean.json` (`x86_64-w64-windows-gnu`)
  6. `dag/derivations/08_spine/lean_receipts/wdp_local_global_obstruction_schema_verification.json` (`x86_64-w64-windows-gnu`)
  7. `dag/derivations/08_spine/lean_receipts/wdp_quadratic_path_holonomy_verification.json` (`x86_64-w64-windows-gnu`)
- **Primary-text & script audits:** `G03_addendum_output.md:146,150` returns `Candidate — REVISE` (not `ACCEPTED`) and awaits Jeremy's card test; `G03_addendum_output.md:57-83` keeps `H_i` outside $\Gamma_c$; `G06_followup_output.md:17,21` flags introspection perturbation and circularity risk; `G06_output.md:76` hardcodes $g(s) = [s_\ell < s_c]$; and all eight verification/bundle/lexical defects documented in §1.3–§1.4 are directly verified in source.

#### 2. `exact_finite_check`
- **Isolated `.ps1` re-runs (exit `0`, semantic JSON match against preserved receipts):** Supports Groups `1`–`6` and `8`–`14`:
  - `G03_addendum` pointed 2-element algebra: `32/32` composition, `32/32` reindexing, `8/8` + `32/32` enriched concordance, and non-bijective / changed-middle counterexamples (noting `Group 4` input substitution between `verify_finite_checks.ps1:55-68` and `verify_independent_claims.ps1:96-109`).
  - `G04` fixed-input 3-row collision (`1` input $\to$ `3` targets) & `1`-bit / `3`-valued tag repairs; 25-pair two-look table (`4` licensed, `21` unlicensed, `"LR"` fibre mixes `Some(1)` and `None`, `word_only_decoder_exists = false`; **noting `foil_given` is a stipulated oracle column**).
  - `G06` 3-row sign consistency (`"+"` under granted entry premises, correcting `verify_g04_g07_and_neon.ps1:62` `null`), **excluding `Group 7` (`$g06FoilBitDecodes`), which is disqualified as a tautological 2-key grouping**.
  - `G05` 16 deterministic CHSH rows (`8` `+2`, `8` `-2`), `2W - S_num = 4 * m_minus` exact identity, 8-tuple `(u,v,r)` postselection (`S_post = 4` vs `S_all = 3/2`, `1/4` double-click rate, uniform `1/2` marginals), and exact flat causal margin `9281867878 / 2997924580000000` (`4640933939 / 1498962290000000`) s $\in (3.09\,\mu\mathrm{s}, 3.10\,\mu\mathrm{s})$.
  - `N1` `m = 1..80` sweep (`{1, 2, 19, 38}`), `{+1, -1}` (`z=-1, m=4, d=2`) period-vs-order counterexample, `116` vs `44` walk domain distinction, `N4` `(0,1)` lex-first table check, and Section 7 rational Bell fixtures (`isoT 3 2` at `D = 12`: normalized, positive $\ge 1/12$, uniform `1/2` marginals, `S = 8/3`, `2 - S = -2/3`; `uniformT` at `D = 16`: `S = 0`).
- **R2 & R3a independent `pwsh` exact checks:**
  - **1-orientation CHSH blind-spot counterexample (`F-02`):** $P_{00} = P_{10} = P_{11} = (5,1,1,5)/12$, $P_{01} = (1,5,5,1)/12$ at `D = 12` yields `E = (2/3, -2/3, 2/3, 2/3)`, `ChshRepairFloor.score p = 0` (`|score p| = 0 <= 24`), yet $S_{\text{alt}} = E_{00} - E_{01} + E_{10} + E_{11} = 8/3 > 2$.
  - **`G05` `+1`-latch threshold (`F-08`) & `G01` numerical spot-check (`10`):** Under symmetric efficiency $\eta$ on $|\psi^-\rangle$, $S(\eta) = 2\sqrt{2}\eta^2 + 2(1-\eta)^2$ hits `2.000000000000` at $\eta_{\text{crit}} = 2(\sqrt{2}-1) \approx 0.828427$; independent `pwsh` evaluation confirms `G01` benchmark constants ($D_{1,V} = 11.696623\text{ ly}$, $D_{1,H} = 2.902011\text{ ly}$, $\Delta\tau_{\text{jump}} = 1.748095\times 10^{-16}\text{ s}$, $\ell_{P,V} = 57.039\,\mu\mathrm{m}$, $\ell_{P,H} = 0.526316\text{ m}$), though `.ps1` receipts contain **zero** `G01` checks.
  - **Raw git blob vs LF-stripped bundle hash (`F-06`):** `N2:FiniteCorrespondenceGate.lean` raw `60,288` B (`44c5f100...`) vs bundle `59,251` chars (`bac95ee7...`).

#### 3. `paper_proof`
- **`G01` GR & channel benchmarks (no `.ps1` checks):** Stationary lapse map $\tau_M^{\text{emit}} = R\tau_P^{\text{receive}} + (\beta_M - R\beta_P - N_M\mathcal{T})$; refutation of equal nonzero travel legs below Ship 1; near-horizon $a_P D_1 \simeq (R-1)c^2$ (implicitly requiring $N_M \simeq R\ell_P / (2 r_s) \ll 1$, i.e., $r_s \gg \frac{1}{2}R\ell_P \approx 5\text{ m}$ or $r_s \gg 2R\ell_P \approx 20\text{ m}$); static cap $D_1 \ge c^2 \ln(R)/a_{\max}$ (`~11.70 ly` V, `~2.90 ly` H at $1g$); ISCO circular-geodesic ratio $\sqrt{2}$; ballistic jump $gHT/(3c^2) \simeq 1.75 \times 10^{-16}\text{ s}$; and $\int \mathcal{B}\,d\tau_P \ge \log_2 M$ refuting an unconditional 40-year receiving floor in that comparison class.
- **`G03_addendum` pointed-set algebra:** $\mathbb{Z}_2$ XOR composition/reindexing on marked 2-element sets and unmarked symmetry obstruction (`otherwise unmarked`); **comparing rule $\Gamma_c \vdash_c$ remains `REVISE` pending `H_i` and co-givenness tests**.
- **`G05` & `G09`:** Under setting independence and local factorization, $|S| \le 2$, $2 - S = 4m_- \ge 0$ (distinct from signed `ChshRepairFloor.negMass`), $\mathrm{Binomial}(N, 3/4)$ memory bound, and `+1`-latch threshold $\eta > 2(\sqrt{2}-1) \approx 0.828427$; Case V ($R = 175{,}320$) coordinate lapse amplification $R(\Delta\tau_P / N_M)$ leaves curved-spacetime Bell spacelike separation (`OWE-11003`) open; `Real` LP/Farkas transfer (`Assign -> ℝ`) remains unformalized in Lean.

#### 4. `kernel_build`
All fresh kernel checks were executed in **isolated `$env:TEMP` sandboxes** under pinned Lean `4.33.0` (`0` repo-committed receipts generated inside `omega_codex`; `0` `cargo test --offline` or `OMEGA_TEST_LEAN_MUTATIONS=1` runs):
- **PASS — `origin/main@c2459e87` + `G09Review.lean` (R2 & R3a):** `lake build WitnessedDifference.ChshRepairFloor WitnessedDifference.NoSignallingCore` (`EXIT=0`, `5` jobs) + `lake env lean G09Review.lean` (`EXIT=0`). `#print axioms`: `G09Review.negativeCells` (`[]`), `G09Review.controls` (`[propext, Quot.sound]`), `G09Review.scaledExclusion` (`[propext, Quot.sound]`, scoped strictly to syntactic denominators `12 * k`, `k > 0`).
- **PASS — `origin/main@c2459e87` + `CrossCheck.cross_exclusion` (R3a):** Compiled `∀ D > 0, (∀ j < 16, 12 * l j = D * isoT 3 2 j) → ¬ IsLocal D l` (`EXIT=0`, **zero axioms**), closing arbitrary rational common denominators `D > 0` in `$env:TEMP` (not yet committed to `origin/main`).
- **PASS — `N4@41ef3500` `WitnessedDifference.EngineObstructionGate` (R2 & R3a):** `lake build` exited `0` (`17` jobs); all `25` `#print axioms` commands (`lines 901–925`) lie strictly in `{propext, Quot.sound}`.
- **MIXED — `N1@40baab7b` `ReunionPhaseReadout` probes (R2 & R3a):** Literal `G07_pinned_neon` snippet (`ProbeN1.lean`) **FAIL** (`EXIT=1` on `Fin 2` `match` reduction, `C.pow z 0 = C.one`, and missing Mathlib `fin_cases`); `Type g` probe (`ProbeN1_uni.lean`) **FAIL** (`EXIT=1`, confirming `ReportDescent.Descends` requires `Type 0`); core-Lean repaired `ProbeN1_ok.lean` / `CrossCheck.reunion_phase_descent` (`A : Type`, `[DecidableEq A]`) **PASS** (`EXIT=0`, `[propext, Quot.sound]`).
- **`NOT COMPLETED / NOT RUN`:** Isolated `lake build` for `N2` (`FiniteCorrespondenceGate.lean`) and `N3` (`ResidueRefinement.lean`) exceeded R2's bounded build window; **zero** `cargo test --offline`, **zero** `OMEGA_TEST_LEAN_MUTATIONS=1`, and **zero** live `EngineObstructionGate.decideTable` runs executed.

#### 5. `stipulated_case`
Four-object reunion story (`C_3 = C_1`, 40 yr vs 2 hr, DNA, tree rings, scream, camera grant); `G04` 3-row table; 5-state 25-pair two-look fixture including the unauthenticated `foil_given` oracle column; external `H_i` accuracy/link premise outside $\Gamma_c$; `G06`/`G06_followup` 3-case grey card (`entry_premises_status = "assumed_for_this_case"`); flat 1198 m / $0.90\,\mu\mathrm{s}$ setup, `+1`-latch rule, and imported singlet $|\psi^-\rangle$ ($S = 2\sqrt{2}$).

#### 6. `reported_result`
`run_manifest.json` API telemetry; historical `2026-11-11` Python-era `test_chsh_repair_floor_mutations.json` receipt on `origin/main`; `N2` (`40` theorems, `4/4` Rust, `6/6` mutations) and `N3` (`46` `#print axioms`, `der_15022` `5` theorems, `M06` mutation) build/test claims; `N4` Rust (`4/4`) and mutation (`6/6`) claims; external `anomalon#1715` (`da87c7b3dea`, unmerged draft PR, `60` frozen cases, `261` Rust / `66` pytest, `OWE-11000` open) and `TFQM@8938928218` port provenance; and unarchived 1970 CHSH erratum inspection (`REVIEW_G04_G07.md:189`).

---

## 3. What Still Is Contested (+ Complete `F-01`–`F-10` Falsification Resolution Ledger)

### 3.1 Falsification Objection Resolution Ledger (`F-01` – `F-10`)

Every objection raised in `06_adversarial_falsification_report.md` was independently checked and responded to across Stage 3 (`07`–`11`). None was dismissed; `F-01`–`F-06`, `F-08`–`F-10` are **Resolved / Conceded** as boundary corrections, while the underlying scientific/philosophical questions surfaced by `F-01`, `F-02`, `F-03`, `F-07`, and `F-08` remain **Open / Contested** pending future work:

| ID | Severity | Objection Summary | Specialist Dispositions (`07`–`11`) | Final Team Status & Resolution |
|---|---|---|---|---|
| **`F-01`** | `CRITICAL` | Premature `"ACCEPTED"` label on `G02 + G03_addendum` (`CONSOLIDATED_v2` §0/§4); `H_i` off-sheet outside $\Gamma_c$; `foil_given` oracle column in `.ps1`. | `07` Endorse/Revise; `08`–`11` Concede/Endorse. | **Conceded (Boundary Resolved; Empirical Test Open):** Withdraw `"ACCEPTED"`; classify `G02 + G03_addendum` as **`REVISE / conditional on unexecuted co-givenness test`** (`G03_addendum_output.md:146,150`); reclassify `H_i` & `foil_given` as `stipulated_case`. |
| **`F-02`** | `CRITICAL` | `01:168`'s `\|score p\| > 2*D` fix fails `IsLocal D p` (`P00=P10=P11=(5,1,1,5)/12`, `P01=(1,5,5,1)/12` gives `S_std = 0`, `S_alt = 8/3`); `LocalGlobalSystem` lacks overlap field. | `07` **Concede & Retract**; `08`–`11` Endorse/Revise. | **Conceded & Resolved:** `07` formally retracted `01:168`; team requires all **8 CHSH facets + `NoSignallingCore.NoSignalling` + nonnegativity** for $(2,2,2)$ `CompleteLocalGlobalSystem` completeness. |
| **`F-03`** | `MAJOR` | `G09Review` & `N4` already pass isolated Lean 4.33 builds; `scaledExclusion` covers only syntactic `12 * k`; zero `Real` LP/Farkas transfer. | `07`–`11` Concede/Revise (`11` compiled `CrossCheck.cross_exclusion`). | **Conceded & Partially Resolved:** Upgraded `G09Review` & `N4` to isolated `kernel_build` PASS; R3a compiled zero-axiom `CrossCheck.cross_exclusion` in `$env:TEMP` (arbitrary `D > 0`); repo-committed receipt & `Real` LP/Farkas boundary remain open. |
| **`F-04`** | `MAJOR` | Tautological `Group 7` check (`g06FoilBitDecodes` groups 2 rows by 2 distinct `byte\|foil_side` keys); `Group 4` substitution; hardcoded `$selE`/`$allE_num`; `null` sign; in-place overwrite. | `07`–`11` Concede/Endorse (`11` verified `"WRONG"` still returns `True`). | **Conceded & Resolved (Audit):** Disqualified `Group 7` as a functional test; documented `Group 4` substitution, `verify_g04_g07_and_neon.ps1` bugs, and in-place mutation hazard for future script repair. |
| **`F-05`** | `MAJOR` | `N2`–`N4` sit unmerged off `17dab78b`; `N1` (`40baab7b`) is PR #339 (not `DER-14602` origin); `N2`/`N3`/Rust/mutation/external metrics unexecuted. | `07`–`11` Endorse/Revise. | **Conceded & Resolved:** Relabeled `40baab7b` as PR #339 baseline; upgraded `N4` Lean to isolated `kernel_build` PASS; kept `N2`/`N3` builds and all Rust/mutation/`anomalon#1715`/`TFQM` claims strictly as `reported_result`. |
| **`F-06`** | `MAJOR` | `export_n2_n4_bundle.ps1` LF-stripped hash mismatch (`44c5f100...` vs `bac95ee7...`); `G09` stale `70f19504...` hash; `-05:00`/UTC drift; phantom `verify_finite_claims.py`. | `07`–`11` Endorse/Concede. | **Conceded & Resolved:** Standardized UTC timeline (`19:30:09Z` / `19:34:06Z` / `19:38:13Z` / `19:38:18Z`), documented LF-stripped bundle hashes, `G09` 4-minute script drift, and non-existent Python script. |
| **`F-07`** | `MAJOR` | Route P drifts from "naming as occurring" to visual card; `G06_followup:17,21` introspection perturbation & circularity risk; `Route U` $g(s)=[s_\ell < s_c]$ collapses toward `Route D`. | `07`–`11` Endorse & Sharpen / Concede. | **Conceded (Scope Resolved; Core `OWE-11004` Open):** Scoped `G06_followup` strictly as a narrow visual-salience control; kept `Route U` uncertified against `Route D`; elevated `H_i` `Terms` & non-perceptual naming case. |
| **`F-08`** | `MAJOR` | Unchecked `G01` GR numerics ($N_M \ll 1$ assumption); `G05` `+1`-latch $\eta_{\text{crit}} = 2(\sqrt{2}-1)$; Case V lapse amplification; `N1` Lean elaboration sensitivity (`Type 0` + `03`-vs-`05` priority clash). | `07`–`11` Concede & Revise. | **Conceded & Resolved:** Marked `G01` GR numerics as `paper_proof` lacking `.ps1` checks; verified $\eta_{\text{crit}} \approx 0.828427$ & Case V lapse amplification; integrated `ProbeN1` / `CrossCheck.reunion_phase_descent` (`Type 0`); demoted `ReunionPhaseReadout.lean` to `#10` / optional. |
| **`F-09`** | `MINOR` | Cross-specialist line counts (`total` vs `non-blank`), module counts (`7/13/14/18`), receipt subdirs/triples, and priority conflicts. | `07`–`11` Concede/Revise (`10` & primary `git show` fixed `06`'s triple count). | **Conceded & Resolved:** Standardized dual `total / non-blank` line counts, reconciled 18-module inventory, verified **5** `dag/derivations/` subdirs with **4 Linux / 3 Windows** triples at `c2459e87`, and unified Top-10 priorities. |
| **`F-10`** | `MINOR` | Omitted audit of preserved corpus lexical drift (`Terms` A-word headers & hype tokens). | `07`–`11` Endorse/Concede (`11` ran full 23+12 file regex scan). | **Conceded & Resolved:** Documented legacy lexical drift in 18 preserved `.md` files (left untouched) while enforcing `0` hits in `FINAL_TEAM_REPORT.md`. |

### 3.2 What Remains Genuinely Contested or Open

1. **Co-Givenness Non-Vacuity & `H_i` Shared-Sheet `Terms` (`G02 + G03_addendum`, `F-01`):** Until Jeremy tests an unchanged two-mark card without inferring co-given foil from answer words (`G03_addendum_output.md:150`) and specifies what two-party sheet attestations can ground `H_i` without an outside viewer, `G02 + G03_addendum` stays `REVISE` and `foil_given` stays an oracle stipulation.
2. **`OWE-11004` Presence, Visual-Card Drift, & `Route U` vs `Route D` (`F-07`):** `G06_followup` asks whether paleness contrast stands out alongside outline on a pre-registered 3-patch card, while leaving open (a) whether asking induces a fresh exercise (`line 21`), (b) how `ConspicuousOnlyByOutline` separates non-circularly from `NoWarrantedJudgement` (`line 17`), (c) whether `Route U` has any specification that avoids hardcoding $g(s) = [s_\ell < s_c]$ and collapsing into `Route D`, and (d) how *naming as an occurring act of distinction* works in non-perceptual exercises (remembering, reading, continuity).
3. **8-Facet $(2,2,2)$ Completeness & `LocalGlobalSystem` Overlap Gap (`F-02`):** `LocalGlobalObstructionSchema.LocalGlobalSystem` has no overlap-compatibility field, and its `G09` witness captures only 1 of 8 CHSH facets (`|score p| > 2*D` captures 2). Upgrading from soundness (`no_global_of_obstruction`) to `CompleteLocalGlobalSystem` remains open in repo Lean code.
4. **Cross-Multiplied Rational Exclusion & `Real` LP/Farkas Boundary (`F-03`):** R3a compiled zero-axiom arbitrary-`D` exclusion (`CrossCheck.cross_exclusion`) in `$env:TEMP`, closing `scaledExclusion`'s syntactic `12 * k` restriction experimentally, but neither a repo-committed receipt nor a `Real`-valued convex-mixture (`Assign -> ℝ`) LP/Farkas transfer exists for irrational singlet violations ($S = 2\sqrt{2}$).
5. **Curved-Spacetime Bell Timing & `+1`-Latch Efficiency (`OWE-11003`, `F-08`):** `G05`'s flat margin (`> 3.09 us`) does not settle Case V ($R = 175{,}320$), where planet clock jitter amplifies to $R(\Delta\tau_P / N_M)$ against $\mathcal{T}_{PM} = \int dr / (c N(r)^2)$, and `G05`'s deterministic `+1` latch fails singlet violation below $\eta_{\text{crit}} = 2(\sqrt{2}-1) \approx 82.84\%$.
6. **Priority of `ReunionPhaseReadout.lean` (`F-08`, `F-09`):** Resolved operationally by consensus: because R2/R3a already compiled the `Type 0`, `[DecidableEq A]` `Fin 2` adapter in `$env:TEMP` (`ProbeN1_ok` / `CrossCheck.reunion_phase_descent`) and it adds no new physics or `OWE-11003`/`OWE-11004` resolution, it sits at **#10 (optional/subordinate)** behind Bell completeness, `Terms`/`H_i`, `N2`–`N4` audits, and curved-Bell physics.

---

## 4. The Best Ten Next Targets

### 4.1 Chosen Cross-Disciplinary Balance (`4 Formal Lean 4 / Rust & Verification : 3 Physics : 3 Philosophy / Terms`)

Reconciling `07`/`08`/`10`/`11` (`4:3:3` or `3:3:4`) against `09` (`3:4:3`), the team adopts a **4 Formal Lean 4 / Rust & Verification Hygiene : 3 Physics Derivations : 3 Philosophical Foundations & `Terms` Semantics** portfolio:
- **Why `4` Formal/Verification (`#2, #5, #7, #10`):** Two high-severity verification gaps (`F-02` 8-facet + `NoSignalling` bridge and `F-05` unverified `N2`/`N3`/Rust/mutation suites) plus script defects (`F-04`/`F-06`) require concrete Lean/Rust/PowerShell deliverables, while `ReunionPhaseReadout.lean` sits strictly at `#10` (optional) so it never displaces Bell polytope completeness.
- **Why `3` Physics (`#4, #6, #9`):** Directly targets `OWE-11003` curved-spacetime Bell envelopes + $\eta_{\text{crit}}$ (`F-08`), exact rational quantum Bell realizations (`TsirelsonOperatorSOS` $\to$ `ChshRepairFloor`), and quantum-clock vs. side-record visibility.
- **Why `3` Philosophy / `Terms` (`#1, #3, #8`):** Prevents formalizing ungrounded oracles (`H_i`, `foil_given`, `F-01`) or mistaking narrow visual-salience controls (`G06_followup`) for `OWE-11004` (`F-07`).

### 4.2 Ranked Top-10 Next Targets

| Rank | Lane & Addresses | Objective | Dependencies / `Terms` | Task / Comparison-Class / Cost-Measure (for Lower Bounds) | Exact Acceptance Verification Gate |
|---:|---|---|---|---|---|
| **1** | **Philosophy / `Terms`** (`F-01`) | Formalize the shared two-party `Terms` / `Receipt` / `H_i` boundary without outside viewers, separating `Field only` syntactic descent from `Linked` source provenance. | `AGENTS.md` § Terms (`Terms`, `supplies_terms`, `holds_on`), `G03_addendum` $\Gamma_c$, `DER-13000`. | *Task:* Distinguish ascribed-report decoding vs. authenticated-source judgement; *Class:* two-party shared-sheet protocols without outside viewers; *Cost:* explicit attestation terms on $\Gamma_c$. | Signed specification note replacing `H_i` / `foil_given` oracle columns with explicit two-party attestation fields (`PASS` only if zero unencoded outside-viewer premises remain). |
| **2** | **Lean 4 / Bell Completeness** (`F-02`, `F-03`) | Upstream `CrossCheck.cross_exclusion` (`∀ D > 0, 12*l j = D*isoT 3 2 j → ¬ IsLocal D l`), add `NoSignalling 2 2 2 2` checks on `isoT 3 2` / `uniformT`, and build an 8-facet CHSH + `NoSignalling` `CompleteLocalGlobalSystem` witness on `origin/main@c2459e87`. | `ChshRepairFloor.lean`, `NoSignallingCore.lean`, `LocalGlobalObstructionSchema.lean`, Lean `4.33.0` core. | *Task:* Rational local polytope membership for `(2,2,2)` tables at denominator `D > 0`; *Class:* nonnegative `16`-row `Assign` decompositions; *Cost:* exact integer/rational CHSH facets (`8`) + overlap constraints. | `lake build` exit `0`, zero `sorry`/`axiom`, `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}\}$, `F-02` counterexample (`S_std=0, S_alt=8/3`) rejected, committed `.json` receipt + `OMEGA_TEST_LEAN_MUTATIONS=1` pass. |
| **3** | **Philosophy / Phenomenology** (`F-01`, `F-07`) | Execute Jeremy's co-givenness & outline-vs-paleness checks (`G03_addendum:150`, `G06_followup:27`) and construct one non-perceptual "naming as occurring" worked case (`OWE-11004`). | Jeremy's direct review, `gerunds_reunion_master_notes` §1, `calculus_of_gerunds_gemini_prompt_pack` §12. | *Task:* Discriminate co-given foil / tonal prominence without retroactive circularity or introspection shift; *Class:* finite first-person exercises without spatial card grids. | Recorded human evaluation resolving `G03_addendum` (`REVISE` $\to$ `ACCEPT` or `REJECT`) + one worked non-visual case (remembering/reading) specifying `Terms`, `Receipt`, and failure modes. |
| **4** | **Physics / Relativistic Bell** (`F-08`) | Compute coupled Schwarzschild radial null delay $\mathcal{T}_{PM} = \int_{r_P}^{r_M} dr / (c N(r)^2)$ against lapse-amplified jitter $R(\Delta\tau_P / N_M)$ for Case H ($R=20$) & Case V ($R=175{,}320$) jointly with `+1`-latch threshold $\eta > 2(\sqrt{2}-1)$ (`OWE-11003`). | `G01` metric/hover bounds ($N_M \ll 1$, $a_{\max}$), `G05` timing & `+1`-latch protocol. | *Task:* Spacelike-separated Bell rounds achieving $S(\eta) > 2$; *Class:* stationary Schwarzschild hover/orbital pairs with deterministic `+1` deadline latching; *Cost:* proper jitter $\Delta\tau_P, \Delta\tau_M$, radial separation $D_1$, efficiency $\eta$. | Exact rational/interval Rust or `.ps1` script checking $\mathcal{T}_{PM} > \max(\Delta\tau_M/N_M, R\Delta\tau_P/N_M)$ and $S(\eta) = 2\sqrt{2}\eta^2 + 2(1-\eta)^2 > 2$ across Case H/V parameter grids. |
| **5** | **Lean 4 / Rust Gate Audit** (`F-05`) | Execute clean isolated `lake build`, `cargo test --offline`, and `OMEGA_TEST_LEAN_MUTATIONS=1` across `N2` (`57939fb5`), `N3` (`c3704b8b`), and `N4` (`41ef3500`), generate missing `lean_receipts/*.json`, and audit `anomalon#1715` / `TFQM@8938928218`. | Isolated git worktrees of `N2`–`N4`, pinned Lean `4.33.0`, Cargo offline cache. | — | All 3 branches pass `lake build` (zero `sorry`/extra axioms), `cargo test --offline -p checks_g07` (`4/4` each), and mutation-kill suites (`6/6`), with SHA-256-matched `lean_receipts/*.json` written before any merge. |
| **6** | **Physics / Quantum-to-Polytope** (`F-03`) | Bridge `TsirelsonOperatorSOS.rational_instance` ($S = 14/5$) to `ChshRepairFloor.repair_floor` / `signed_negativity_floor`, separating $m_-$ from `negMass`, and bound or formalize the `Real` (`Assign -> ℝ`) LP/Farkas transfer. | `TsirelsonOperatorSOS.lean`, `ChshRepairFloor.lean`, `SignedBellReconstruction.lean`. | *Task:* Certify minimal $L^1$ repair / signed negativity on quantum Bell tables; *Class:* exact rational realizations (`D=5`) vs `Real` convex mixtures (`S = 2\sqrt{2}`); *Cost:* `repair_floor` / `cost`. | Compiled Lean bridge deriving positive `repair_floor` & `signed_negativity_floor` for `TsirelsonOperatorSOS.rational_instance` ($S=14/5$), plus explicit interval enclosure (`uncertain_floor`) or `Real` Farkas boundary note for $2\sqrt{2}$. |
| **7** | **Verification Hygiene & `G01` Checks** (`F-04`, `F-06`, `F-08`) | In an authorized slice preserving historical receipts, fix `Group 7` (check `byte`-only 0-bit collision & `order -> sign` derivation), align `Group 4`, add `--check-only`/`--out` + `[ordered]@{}`, fix `export_n2_n4_bundle.ps1` to hash raw `git cat-file blob` streams, and add exact rational/interval `G01` GR checks ($11.70\text{ ly}$, $2.90\text{ ly}$, $1.75\times 10^{-16}\text{ s}$, $N_M \ll 1$). | Historical receipts preserved read-only; `pwsh` / Rust exact arithmetic. | — | Negative mutation control passes (`Group 7` fails when `predicted_sign = "WRONG"` or when `byte`-only collision is hidden); raw git blob SHA-256 matches `44c5f100...`; `G01` GR check script exits `0`. |
| **8** | **Philosophy / Method (`Route U` vs `Route D`)** (`F-07`) | Specify non-collapsing `Route U` criteria (avoiding hardcoded $g(s) = [s_\ell < s_c]$ and unbridged sensitivity-to-foil identification) or formally retire `Route U` in favor of explicit `Route P` / `Route D` separation. | `G03_addendum_output.md` §5, `G06_output.md:76`, `S4_retention_state_bit` status. | — | Written adversarial criterion showing either (a) a pre-object asymmetric act-specification without hardcoded flank selection, or (b) explicit retirement of `Route U` with `S4_retention_state_bit` disposition updated. |
| **9** | **Physics / Quantum-Clock Visibility** (`04`) | Formalize exact rational / `CheckedGaussInt` two-path clock interferometry ($P_+ = \frac{1}{2}[1 + \operatorname{Re}(e^{i\phi}\langle r_1 \mid r_2 \rangle)]$) linking `QuadraticPathHolonomy` phase transport to `SideRecordMinimum` record-induced visibility loss. | `reunion_problem_working_note_v01` §4, `QuadraticPathHolonomy.lean`, `SideRecordMinimum.lean`, `relativity_stage7.rs`. | *Task:* Distinguish two trajectories via clock phase vs retained record; *Class:* finite-dimensional Gaussian-integer clock + record spaces; *Cost:* `side_bits` / record distinguishability vs visibility contrast. | Rust (`cargo test --offline`) + Lean module reproducing exact visibility collapse when orthogonal side records store path bits vs full interference when no record is retained. |
| **10** | **Lean 4 / Optional Regression Leaf** (`F-08`, `F-09`) | *(Explicitly subordinate to #1–#9)* Upstream `ReunionPhaseReadout.lean` (`A : Type 0`, `[DecidableEq A]`, core-Lean `Fin 2` unfolding from `ProbeN1_ok` / `CrossCheck.reunion_phase_descent`) only if a downstream `N1` consumer requests it. | `N1@40baab7b` (`WalkHolonomy`, `ReportDescent`), `G07_pinned_neon`. | *Task:* Recover `Fin 2` route from phase `q(x)`; *Class:* cyclic `PhaseCarrier` readouts; *Cost:* modulus `m` vs faithful order `d` (`{1,2,19,38}` excluded, `m=4` conditional on `C.pow z 2 != C.one`). | `lake build` exit `0`, `[propext, Quot.sound]`, committed receipt + `OMEGA_TEST_LEAN_MUTATIONS=1` rejecting `m=19` and `z=-1, m=4`. |

---

## 5. The 4-Part Artifact Summary

1. **What it supports:**
   - (`source_inspection`) Against `origin/main@c2459e87` (and PR #339 baseline `40baab7b`), 13+ inspected Lean 4.33 modules (`ChshRepairFloor`, `NoSignallingCore`, `SignedBellReconstruction`, `LocalGlobalObstructionSchema`, `WalkHolonomy`, `ReportDescent`, `QuadraticPathHolonomy`, and companions) contain zero `sorry`/`admit`/`axiom` declarations and match 7 committed repository receipts across **5** `dag/derivations/` parent directories (**4 Linux / 3 Windows** triples). Unmerged local branches `N2`–`N4` (`57939fb5`, `c3704b8b`, `41ef3500`) fork from `17dab78b` with zero `sorry`/extra `axiom` declarations and zero committed `lean_receipts/*.json`.
   - (`kernel_build` in isolated `$env:TEMP`) Lean 4.33 compiles `G09Review.lean` against `c2459e87` (`negativeCells` zero axioms; `controls` & `scaledExclusion` at syntactic `12 * k` `[propext, Quot.sound]`), R3a's zero-axiom arbitrary-`D` `CrossCheck.cross_exclusion`, repaired `Type 0` `N1` `Fin 2` phase-descent (`ProbeN1_ok` / `CrossCheck.reunion_phase_descent`, `[propext, Quot.sound]`), and `N4@41ef3500` `EngineObstructionGate.lean` (`17` jobs, `25` `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}\}$).
   - (`exact_finite_check`) Re-running all three `.ps1` scripts in `$env:TEMP` exits `0` with preserved receipts unchanged and matching JSON payloads across Groups `1`–`6` and `8`–`14` (**excluding `Group 7`**, exposed as a tautological 2-key grouping). Independent `pwsh` checks verify `F-02`'s counterexample (`S_std = 0`, `S_alt = 8/3 > 2`), `G05`'s `+1`-latch threshold $\eta_{\text{crit}} = 2(\sqrt{2}-1) \approx 0.828427$, `G01` numerical constants, and `export_n2_n4_bundle.ps1`'s LF-stripped hash discrepancy (`bac95ee7...` vs `44c5f100...`).
   - (`paper_proof`) `G01` conditional GR tradeoffs (`D_1 >= c^2 ln(R)/a_max`, $\int \mathcal{B}\,d\tau_P \ge \log_2 M$), `G03_addendum` pointed 2-element $\mathbb{Z}_2$ parity algebra, and `G05` stochastic CHSH bound ($2 - S = 4m_- \ge 0$, $\mathrm{Binomial}(N, 3/4)$).
2. **What it does not support:**
   - `"ACCEPTED"` status for `G02 + G03_addendum` (its own verdict at `G03_addendum_output.md:146` is `Candidate — REVISE`; `H_i` and `foil_given` are unauthenticated `stipulated_case` premises off the shared two-party sheet $\Gamma_c$);
   - Any functional test from `Group 7` (`g06FoilBitDecodes`), completeness of 1-facet (`2*D < score p`) or 2-sided (`|score p| > 2*D`) `LocalGlobalSystem` witnesses for $(2,2,2)$ Bell locality (`F-02`), repo-committed `G09Review`/`N4` receipts, or `Real`-valued (`Assign -> ℝ`) Bell exclusion in Lean;
   - Fresh `kernel_build` for `N2` (`FiniteCorrespondenceGate.lean`) or `N3` (`ResidueRefinement.lean`), any `cargo test --offline` or `OMEGA_TEST_LEAN_MUTATIONS=1` execution across `origin/main` or `N2`–`N4`, `.ps1` exact checks for `G01` GR numerics, or external `anomalon#1715` / `TFQM@8938928218` verification (`reported_result` only);
   - Resolution of `OWE-11003` (curved-spacetime Bell calibration under Case V $175{,}320\times$ lapse amplification and $\eta > 82.84\%$) or `OWE-11004` (phenomenal presence, participation, "naming as occurring," or non-collapsing `Route U`, with `G06_followup` restricted to a narrow visual-salience control).
3. **The narrowest defensible claim:**
   - Across `experiments/gerunds_reunion_astra/` and read-only `origin/main@c2459e87` / `N1@40baab7b` / `N4@41ef3500`, isolated Lean 4.33 kernel runs confirm `G09Review` (`12 * k` exclusion), arbitrary-`D` `CrossCheck.cross_exclusion`, `Type 0` `Fin 2` phase-descent, and `N4` `EngineObstructionGate`, while read-only `.ps1` re-runs support the non-tautological finite/rational checks (`Group 7` excluded, `foil_given` flagged as an oracle stipulation); meanwhile, `G02 + G03_addendum` remains `REVISE` pending co-givenness testing and shared-sheet `H_i` terms, full $(2,2,2)$ Bell polytope completeness requires 8 CHSH facets + `NoSignalling` (`|score p| > 2*D` falsified), `N2`/`N3`/Rust/mutation runs remain unexecuted (`reported_result`), and both `OWE-11003` and `OWE-11004` remain open.
4. **The next test needed:**
   - **(a) Foundational (`F-01`, `F-07`):** Obtain Jeremy's non-circularity check on `G03_addendum:150` and `G06_followup:27`, formalize shared-sheet `H_i` provenance `Terms` without outside viewers, and construct one non-perceptual "naming as occurring" worked case (`Targets #1, #3`); and **(b) Formal / Physics (`F-02`, `F-03`, `F-05`, `F-08`):** Compile and commit a scoped `origin/main` Lean 4.33 receipt covering `CrossCheck.cross_exclusion`, `NoSignalling 2 2 2 2` on `isoT 3 2` / `uniformT`, and an 8-facet + `NoSignalling` `CompleteLocalGlobalSystem` check (`Target #2`), execute isolated `lake build` + `cargo test --offline` + `OMEGA_TEST_LEAN_MUTATIONS=1` across `N2`–`N4` (`Target #5`), and verify Case V/H Schwarzschild $\mathcal{T}_{PM}$ vs $R\Delta\tau_P/N_M$ envelopes alongside exact `G01` GR checks (`Targets #4, #7`).

````

## Supplied Repository Modules (Read-Only via `git show`)
### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/NoSignallingCore.lean`
````lean
/-!
# No-signalling marginal invariance, local channels, and non-product correlations (Milestone 6.3)

Core-only Lean 4.33 module (zero imports; exact integer tables, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal distinction and structural obstruction on finite two-wing input/output tables
`P : Nat → Nat → Nat → Nat → Int` (`P x y a b`, where `x < nX`, `y < nY`, `a < nA`, `b < nB`).

Main results:
1. **Product and shared-randomness tables satisfy no-signalling**:
   * If `pA x` has constant outcome sum `mA` and `pB y` has constant outcome sum `mB`, the product
     table `P x y a b = pA x a * pB y b` has marginals `mB * pA x a` and `mA * pB y b` independent
     of the distant input (`product_is_noSignalling`).
   * No-signalling tables are closed under integer linear combinations (`add_noSignalling`,
     `scale_noSignalling`), so any finite shared-randomness mixture of local tables satisfies
     no-signalling (`shared_mixture_noSignalling`).
2. **Local post-processing on one wing preserves the distant wing's marginal**:
   * Applying a mass-preserving integer kernel `K : Nat → Nat → Int` (`Σ_{b'} K b b' = mK` for all
     `b < nB`) to Bob's outcome multiplies Alice's marginal by `mK` (`local_bob_kernel_marginal`),
     preserving Alice's no-signalling (`local_bob_kernel_preserves_alice_ns`).
3. **No-signalling is strictly broader than product and deterministic-mixture tables**:
   * Shared-coin table `coinTable`: nonnegative and no-signalling, yet no integer or rational
     factorization `coinTable 0 0 a b = pA a * pB b` exists (`coinTable_noSignalling_not_product`,
     via `p00 * p11 = 1 ≠ 0 = p01 * p10`).
   * Popescu–Rohrlich anti-correlation table `prTable`: nonnegative and no-signalling, achieving
     CHSH score `8` out of `8`, whereas every one of the `16` deterministic local strategies
     `(a0, a1, b0, b1) ∈ Bool^4` achieves at most `6` (`prTable_exceeds_all_deterministic`).
   * Signalling witness `sigTable`: fails the Boolean no-signalling gate (`sigTable_refused`).
-/

namespace WitnessedDifference.NoSignallingCore

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  unfold sumRange
  induction (List.range n) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  unfold sumRange
  induction (List.range n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  unfold sumRange
  induction (List.range n) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => F i j)) =
      sumRange n (fun j => sumRange m (fun i => F i j)) := by
  unfold sumRange
  induction (List.range m) with
  | nil =>
    induction (List.range n) with
    | nil => rfl
    | cons _ ys ih =>
      simp only [List.map_nil, List.sum_nil] at ih ⊢
      simp only [List.map_cons, List.sum_cons, ← ih]
      rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction (List.range n) with
    | nil => rfl
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, ← ihy]
      omega

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  unfold sumRange
  have hmap : (List.range n).map f = (List.range n).map g := by
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.mp hi)
  rw [hmap]

def aliceMarg (nB : Nat) (P : Nat → Nat → Nat → Nat → Int) (x y a : Nat) : Int :=
  sumRange nB (fun b => P x y a b)

def bobMarg (nA : Nat) (P : Nat → Nat → Nat → Nat → Int) (x y b : Nat) : Int :=
  sumRange nA (fun a => P x y a b)

structure NoSignalling (nX nY nA nB : Nat) (P : Nat → Nat → Nat → Nat → Int) : Prop where
  alice_indep : ∀ x y1 y2 a, x < nX → y1 < nY → y2 < nY → a < nA →
    aliceMarg nB P x y1 a = aliceMarg nB P x y2 a
  bob_indep : ∀ x1 x2 y b, x1 < nX → x2 < nX → y < nY → b < nB →
    bobMarg nA P x1 y b = bobMarg nA P x2 y b

def checkNoSignalling (nX nY nA nB : Nat) (P : Nat → Nat → Nat → Nat → Int) : Bool :=
  (List.range nX).all (fun x =>
    (List.range nY).all (fun y1 =>
      (List.range nY).all (fun y2 =>
        (List.range nA).all (fun a => aliceMarg nB P x y1 a == aliceMarg nB P x y2 a)))) &&
  (List.range nX).all (fun x1 =>
    (List.range nX).all (fun x2 =>
      (List.range nY).all (fun y =>
        (List.range nB).all (fun b => bobMarg nA P x1 y b == bobMarg nA P x2 y b))))

theorem checkNoSignalling_sound {nX nY nA nB : Nat} {P : Nat → Nat → Nat → Nat → Int}
    (hc : checkNoSignalling nX nY nA nB P = true) : NoSignalling nX nY nA nB P := by
  unfold checkNoSignalling at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hA, hB⟩ := hc
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have h1 := (List.all_eq_true.mp hA) x (List.mem_range.mpr hx)
    have h2 := (List.all_eq_true.mp h1) y1 (List.mem_range.mpr hy1)
    have h3 := (List.all_eq_true.mp h2) y2 (List.mem_range.mpr hy2)
    have h4 := (List.all_eq_true.mp h3) a (List.mem_range.mpr ha)
    exact beq_iff_eq.mp h4
  · intro x1 x2 y b hx1 hx2 hy hb
    have h1 := (List.all_eq_true.mp hB) x1 (List.mem_range.mpr hx1)
    have h2 := (List.all_eq_true.mp h1) x2 (List.mem_range.mpr hx2)
    have h3 := (List.all_eq_true.mp h2) y (List.mem_range.mpr hy)
    have h4 := (List.all_eq_true.mp h3) b (List.mem_range.mpr hb)
    exact beq_iff_eq.mp h4

/-! ## 1. Product and shared-randomness closure -/

def prodTable (pA pB : Nat → Nat → Int) (x y a b : Nat) : Int :=
  pA x a * pB y b

theorem product_is_noSignalling (nX nY nA nB : Nat) (pA pB : Nat → Nat → Int) (mA mB : Int)
    (hmA : ∀ x, x < nX → sumRange nA (pA x) = mA)
    (hmB : ∀ y, y < nY → sumRange nB (pB y) = mB) :
    NoSignalling nX nY nA nB (prodTable pA pB) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a _ hy1 hy2 _
    unfold aliceMarg prodTable
    rw [sumRange_mul_left, sumRange_mul_left, hmB y1 hy1, hmB y2 hy2]
  · intro x1 x2 y b hx1 hx2 _ _
    unfold bobMarg prodTable
    rw [sumRange_mul_right, sumRange_mul_right, hmA x1 hx1, hmA x2 hx2]

theorem add_noSignalling {nX nY nA nB : Nat} {P Q_tab : Nat → Nat → Nat → Nat → Int}
    (hP : NoSignalling nX nY nA nB P) (hQ : NoSignalling nX nY nA nB Q_tab) :
    NoSignalling nX nY nA nB (fun x y a b => P x y a b + Q_tab x y a b) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have hp := hP.alice_indep x y1 y2 a hx hy1 hy2 ha
    have hq := hQ.alice_indep x y1 y2 a hx hy1 hy2 ha
    unfold aliceMarg at hp hq ⊢
    rw [sumRange_add, sumRange_add, hp, hq]
  · intro x1 x2 y b hx1 hx2 hy hb
    have hp := hP.bob_indep x1 x2 y b hx1 hx2 hy hb
    have hq := hQ.bob_indep x1 x2 y b hx1 hx2 hy hb
    unfold bobMarg at hp hq ⊢
    rw [sumRange_add, sumRange_add, hp, hq]

theorem scale_noSignalling {nX nY nA nB : Nat} {P : Nat → Nat → Nat → Nat → Int} (w : Int)
    (hP : NoSignalling nX nY nA nB P) :
    NoSignalling nX nY nA nB (fun x y a b => w * P x y a b) := by
  refine ⟨?_, ?_⟩
  · intro x y1 y2 a hx hy1 hy2 ha
    have hp := hP.alice_indep x y1 y2 a hx hy1 hy2 ha
    unfold aliceMarg at hp ⊢
    rw [sumRange_mul_left, sumRange_mul_left, hp]
  · intro x1 x2 y b hx1 hx2 hy hb
    have hp := hP.bob_indep x1 x2 y b hx1 hx2 hy hb
    unfold bobMarg at hp ⊢
    rw [sumRange_mul_left, sumRange_mul_left, hp]

/-! ## 2. Local wing post-processing commutes with the distant marginal -/

def applyBobKernel (nB : Nat) (P : Nat → Nat → Nat → Nat → Int) (K : Nat → Nat → Int)
    (x y a b' : Nat) : Int :=
  sumRange nB (fun b => P x y a b * K b b')

theorem local_bob_kernel_marginal (nB nB' : Nat) (P : Nat → Nat → Nat → Nat → Int)
    (K : Nat → Nat → Int) (mK : Int)
    (hK : ∀ b, b < nB → sumRange nB' (fun b' => K b b') = mK) (x y a : Nat) :
    aliceMarg nB' (applyBobKernel nB P K) x y a = aliceMarg nB P x y a * mK := by
  unfold aliceMarg applyBobKernel
  rw [sumRange_swap]
  have hcongr : sumRange nB (fun b => sumRange nB' (fun b' => P x y a b * K b b')) =
      sumRange nB (fun b => P x y a b * mK) := by
    apply sumRange_congr
    intro b hb
    rw [sumRange_mul_left, hK b hb]
  rw [hcongr, sumRange_mul_right]

theorem local_bob_kernel_preserves_alice_ns {nX nY nA nB nB' : Nat}
    {P : Nat → Nat → Nat → Nat → Int} {K : Nat → Nat → Int} {mK : Int}
    (hK : ∀ b, b < nB → sumRange nB' (fun b' => K b b') = mK)
    (hP : NoSignalling nX nY nA nB P)
    (x y1 y2 a : Nat) (hx : x < nX) (hy1 : y1 < nY) (hy2 : y2 < nY) (ha : a < nA) :
    aliceMarg nB' (applyBobKernel nB P K) x y1 a =
      aliceMarg nB' (applyBobKernel nB P K) x y2 a := by
  rw [local_bob_kernel_marginal nB nB' P K mK hK,
      local_bob_kernel_marginal nB nB' P K mK hK,
      hP.alice_indep x y1 y2 a hx hy1 hy2 ha]

/-! ## 3. Non-product and non-local no-signalling witnesses -/

/-- Classical shared-coin correlation: `a = b` on `2 × 2 × 2 × 2`. -/
def coinTable (_x _y a b : Nat) : Int :=
  if a == b then 1 else 0

theorem coinTable_noSignalling_not_product :
    checkNoSignalling 2 2 2 2 coinTable = true ∧
    NoSignalling 2 2 2 2 coinTable ∧
    ∀ (d : Int), d ≠ 0 → ¬ ∃ (pA pB : Nat → Int),
      ∀ a b, a < 2 → b < 2 → d * coinTable 0 0 a b = pA a * pB b := by
  have hc : checkNoSignalling 2 2 2 2 coinTable = true := by decide
  refine ⟨hc, checkNoSignalling_sound hc, ?_⟩
  intro d hd ⟨pA, pB, hfac⟩
  have e00 := hfac 0 0 (by decide) (by decide)
  have e01 := hfac 0 1 (by decide) (by decide)
  have e11 := hfac 1 1 (by decide) (by decide)
  have c00 : coinTable 0 0 0 0 = 1 := rfl
  have c01 : coinTable 0 0 0 1 = 0 := rfl
  have c11 : coinTable 0 0 1 1 = 1 := rfl
  rw [c00, Int.mul_one] at e00
  rw [c01, Int.mul_zero] at e01
  rw [c11, Int.mul_one] at e11
  have hprod : (pA 0 * pB 0) * (pA 1 * pB 1) = (pA 0 * pB 1) * (pA 1 * pB 0) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [← e00, ← e11, ← e01, Int.zero_mul] at hprod
  rcases Int.mul_eq_zero.mp hprod with hz | hz <;> exact hd hz

/-- Popescu–Rohrlich correlation box: `a ⊕ b = x · y` on `2 × 2 × 2 × 2`. -/
def prTable (x y a b : Nat) : Int :=
  if a < 2 && b < 2 then
    if xor (a == 1) (b == 1) == (x == 1 && y == 1) then 1 else 0
  else 0

def chshWinCount (P : Nat → Nat → Nat → Nat → Int) : Int :=
  sumRange 2 (fun x => sumRange 2 (fun y =>
    sumRange 2 (fun a => sumRange 2 (fun b =>
      if xor (a == 1) (b == 1) == (x == 1 && y == 1) then P x y a b else 0))))

def detTable (a0 a1 b0 b1 : Bool) (x y a b : Nat) : Int :=
  let ax := if x == 0 then a0 else a1
  let by_ := if y == 0 then b0 else b1
  if (a == (if ax then 1 else 0)) && (b == (if by_ then 1 else 0)) then 2 else 0

def allBools : List Bool := [false, true]

/-- `prTable` has row total `2` per `(x, y)` pair (matching `detTable` normalization), obeys
`NoSignalling`, and achieves `chshWinCount = 8`, whereas every one of the 16 deterministic tables
achieves at most `6`. -/
theorem prTable_exceeds_all_deterministic :
    checkNoSignalling 2 2 2 2 prTable = true ∧
    NoSignalling 2 2 2 2 prTable ∧
    chshWinCount prTable = 8 ∧
    (allBools.all fun a0 => allBools.all fun a1 =>
      allBools.all fun b0 => allBools.all fun b1 =>
        decide (chshWinCount (detTable a0 a1 b0 b1) ≤ 6)) = true := by
  have hc : checkNoSignalling 2 2 2 2 prTable = true := by decide
  exact ⟨hc, checkNoSignalling_sound hc, by decide, by decide⟩

/-- Direct signalling witness (`a = y`): rejected by `checkNoSignalling`. -/
def sigTable (_x y a b : Nat) : Int :=
  if a == y && b == 0 then 1 else 0

theorem sigTable_refused : checkNoSignalling 2 2 2 2 sigTable = false := by
  decide

end WitnessedDifference.NoSignallingCore
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/ChshRepairFloor.lean`
````lean
import WitnessedDifference.EmpiricalModel
import WitnessedDifference.EmpiricalRepair

/-!
# CHSH repair floor over the sixteen local assignments (core Int)

Source: CW (cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence) at
revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, paper
`papers/003_bell_positive_extensions_and_projection_residuals`, files read in full:
`lean4/Bell/CHSH.lean` (`coefficient`, `score`, `K`, `tv`, `deterministic_values`,
`marginal_score`, `mixture_bound`, `positive_extension_chsh`, `signed_chsh_bound`,
`signed_negativity_lower_bound`, `score_lipschitz`, `chsh_repair_lower_bound`,
`uncertain_repair_lower_bound`, `uncertainty_excludes_extension`, `isotropic`,
`isotropic_score`, `isotropic_nonlocal`), `lean4/Bell/Extension.lean` (`PositiveExtension`,
`LocalModel`, `deterministicExtension`, `local_positive_extension`,
`positive_extension_local`, `positive_extension_iff_local`), `lean4/Bell/Averaging.lean`
(`AveragedModel`, `positive_extension_iff_averaged`), `code/bell_certificates.py` (`check`,
`isotropic`) and `code/tests/test_bell_certificates.py`. The legacy is Mathlib, `Real` and
`Classical`; this module is a Lean 4.33 core-only reconstruction, written from the
statements, not a copy.

Layer: structural obstruction (a table whose CHSH score exceeds `2` has no nonnegative
extension over the sixteen deterministic assignments, and its distance to every such table is
bounded below), with formal-distinction fixtures on declared isotropic tables. It is not an
operational specification, not a performed witnessing, and it says nothing about quantum
realisability, experiments or real-valued tables.

Carrier and scale. A table is `Nat -> Int`, read on the cells `j < 16`: setting bits
`x = j/8 % 2`, `y = j/4 % 2`, outcome bits `a = j/2 % 2`, `b = j % 2`. All tables are
rational data with cleared denominators: a table at scale `D` has probabilities `p j / D`.
`coeff j = (-1)^(x y) sgn(a) sgn(b)`, `score p = sum_j coeff j * p j` (so the CHSH value is
`score p / D`), `l1 p q = sum_j |p j - q j|` (so the uniform-setting total variation with
the 1/2 factor is `TV = l1 / (8 D)`). An assignment `Assign` is four Bools (`a0 a1 b0 b1`),
one per party-setting, so there are exactly sixteen. A local table at scale `D`
(`IsLocal D l`) is the marginal of a finite `List (Nat x Assign)` of Nat weights with total
`D` (Nat weights over the common denominator `D`).

Content.
* `score_point`, `score_cons`: the score of a mixture is `sum w * K omega` with
  `K omega = chshInt (toGlobal omega)` of `EmpiricalModel`. `mixture_bound`: every finite list
  mixture satisfies `-2 D <= score <= 2 D` (CHSH in `[-2, 2]`), from
  `EmpiricalModel.chsh_deterministic_le`; `local_score_bound` restates it for `IsLocal`.
* `score_lipschitz`: for every pair of tables, `|score p - score q| <= l1 p q`, that is
  `|S(p) - S(q)| <= 8 TV(p, q)`; no normalisation or sign condition on either table.
* `repair_floor`: for every table `p` and every local `l` at scale `D`,
  `|score p| - 2 D <= l1 p l`, that is `|S(p)| - 2 <= 8 TV(p, l)`.
* `uncertain_floor`, `uncertainty_excludes`: with a supplied enclosure `l1 obs act <= E`
  (`TV(obs, act) <= eps`, `E = 8 D eps`), every local `l` has
  `|score obs| - 2 D - E <= l1 act l`, and `2 D + E < |score obs|` excludes every local
  `act` at scale `D`.
* `local_context_total`: every local table at scale `D` has context sums `D`;
  `prBox_not_local` (PR box at scale 2, score 8) has no local form at any scale.
* `signed_negativity_floor`: for signed Int weights, `|score| - 2 * total <= 4 * negMass`
  (the legacy `signed_negativity_lower_bound`, `(|S| - 2)/4 <= N`).
* Finite stochastic local models (`Hidden`, `Normalized A B`, `stoch`): `fine_forward` states
  that a finite list of hidden values with Nat weights and Nat response tables normalised to
  `A` and `B` gives, after scaling by `A*B`, a local table at scale `A*B*(A*B*W)`;
  this is the general direction, one way only. `local_iff_stochastic` states `IsLocal D l` iff
  `l` is a stochastic model with responses normalised to `1`, that is deterministic 0/1
  responses, and total weight `D`; both of its directions are re-encodings. `stochastic_chsh_bound`
  gives the CHSH bound for every normalised stochastic model at scale `A*B*W`.
* Isotropic family `isoT n i` (visibility `v = i/n`, scale `4n`, entry `n + i coeff j`):
  `iso_score` (score `16 i`, CHSH `4 v`, every `n`); `iso_not_local` (every `n`, `2i > n`, that
  is `v > 1/2`: no local form at any scale); `iso_local_below_half` (every `n`, `2i <= n`: the
  table is local at its own scale `4n`, with weight `i` on each of the eight `K = 2`
  assignments and `n - 2i` on each of the four setting-independent assignments
  `diagAssign`); `iso_matched` (stated for even `n = 2h` only, `v >= 1/2`: the local table `halfLocal h` at visibility 1/2 has
  `l1 = 16 (i - h)`, and for every `k` every local table at scale `k * 8h` is at `l1` at least
  `k * 16 (i - h)` from `k` times the isotropic table; so the minimum TV is `(2v - 1)/4`).
* Fixtures: `isotropic34_matched` (v = 3/4 at scale 16: `l1 = 16`, TV `1/8`, matched by the
  floor), `isotropic34_not_local`, `isotropic34_uncertainty_remainder` (TV enclosure `1/16`
  leaves TV at least `1/16` to every local table), `isotropic34_uncertainty_excludes` (any
  `act` with `l1 < 16`, TV below `1/8`, is not local), `isotropic34_exclusion_sharp`,
  `isotropic27_margin_explained` (v = 27/50 at scale 200: the local table at visibility 1/2 is
  at TV `1/50`, so an enclosure of `1/50` explains the whole margin),
  `isotropic_one_signed_extension` and `isotropic_one_not_local` (v = 1: a signed extension
  with weights 3/16 and -1/16, negative mass 1/2, attaining the signed floor, but no local
  form), `uniform_extension_not_matched` (the uniform local table is at TV `3/8`, not the
  optimum), `isotropic_low_visibility_local` (v = 0, 1/8, 2/8, 3/8, 4/8 at the legacy scale 32,
  and v = 1/3 at scale 12). The v = i/8 checks of the legacy test are the cases `h = 4` of
  `iso_matched` (i >= 4) and `n = 8` of `iso_local_below_half` (i <= 4).

Minimum and lower bounds.
* `repair_floor`, `uncertain_floor`: TASK repair a table `p` (or the unknown `act` within the
  enclosure) to a local table; COMPARISON CLASS every local table at the same scale `D`,
  that is every rational mixture of the sixteen assignments whose weights have denominator
  dividing `D` (every rational local table, after a common rescaling); COST MEASURE the
  uniform-setting total variation `l1 / (8 D)`.
* `iso_matched`, `isotropic34_matched`, `isotropic27_margin_explained`: TASK the same repair of
  the isotropic table; COMPARISON CLASS every local table at scale `k * 8h` for every `k`
  (all rational local tables); COST MEASURE `l1 / (8 D)`. The minimum is attained by an
  explicit local table, so the floor is the exact minimum over rational local tables.
* `signed_negativity_floor`: TASK represent a table as a signed mixture of the sixteen
  assignments; COMPARISON CLASS every finite list of Int weights; COST MEASURE negative mass.
* The bounds `mixture_bound`, `local_score_bound`, `stochastic_chsh_bound` are value ranges,
  not minima.

Admissions, by name: `S0_lean_core_host`; chosen carrier (cells and tables `Nat -> Int` read
below 16 with bit decoding, assignments four Bools, mixtures as lists); cleared denominators
(Nat weights over a common denominator `D`, rational data only, no real-valued statement);
uniform setting weights `1/4` and the 1/2 factor of TV, built into `l1 / (8 D)`; supplied data
(the enclosure `E` in `uncertain_floor` and `uncertainty_excludes`; the declared isotropic and
PR tables); `DecidableEq` on `Assign`, `Nat`, `Int`, Bool; kernel decisions (`decide`) for the
16-cell fixtures.

Differences from the legacy. (1) The legacy is over `Real` with Mathlib, `Classical` and
`Fintype` sums; here every statement is over Int at an explicit scale, so it covers rational
tables only. (2) `PositiveExtension` is carried as `IsLocal` (Nat-weighted lists over the
sixteen assignments); the legacy `positive_extension_iff_local` for arbitrary finite setting
and outcome types is restated for the CHSH scenario only, as `fine_forward` (finite
stochastic models with Nat weights and Nat responses, at the scale `A*B`) and
`local_iff_stochastic`; the `AveragedModel` version (`positive_extension_iff_averaged`, latent
carrier with a linear averaging functional) is not carried. (3) The legacy states the floor as
`max 0 (|S| - 2)/8 <= TV`; here `|score p| - 2 D <= l1 p l` with `0 <= l1` (`l1_nonneg`)
separately. (4) The isotropic check of `bell_certificates.py` (`check` with primal `q`,
dual `c = coeff/8`, beta `= 2/8`) is replaced by the general `iso_matched`: its lower half is
`repair_floor` (the dual certificate with `8 max |c| = 1` is the floor itself), its upper half
is the explicit local table. The forged-witness tests (scaled dual, forged optimum, wrong
feasible extension) become `uniform_extension_not_matched` and the mutation test; the
context-normalisation and inexact-input tests have no counterpart, since the floor needs no
normalisation and all data are Int. (5) For `v <= 1/2` the legacy extension `(1 + v K)/16`
is replaced by an integer one at scale `4n`: the `K = 2` assignments with weight `i` and the
four setting-independent assignments with weight `n - 2i`.

Related: the sibling module `WitnessedDifference.ContextualFractionCertificates` carries an L1
weak duality on the same 16-cell CHSH incidence; `repair_floor` is its instance with dual
`+-coeff` and level `-2`, and its isotropic fixtures are points of `iso_matched`. Cited, not
imported.

Not carried: Fine's theorem for general finite scenarios, the averaged model, the chained and
three-party tables, contextual fraction, quantum realisations.

Countermodels for the hypotheses: `floor_needs_local` (PR box against itself: the floor fails
without `IsLocal`); `exclusion_needs_enclosure` (without `l1 obs act <= E` a local `act`
would be excluded); `exclusion_needs_violation` (without the strict violation a local `act`
would be excluded); `isotropic34_exclusion_sharp`, `isotropic27_margin_explained` (with
equality `2 D + E = |score obs|` a local `act` exists, so the inequality must be strict);
`iso_matched_needs_visibility` (`v < 1/2`: `l1` is not `16 (i - h)`); `iso_half_local`
(`v = 1/2` is local, so `iso_not_local` needs the strict bound);
`below_half_needs_visibility` (`2i <= n + 1` admits `v = 3/5`, not local); `context_total_needs_range`
(context index 4 reads cells outside the table); `fine_needs_normalization` (responses that
sum to 2 while 1 is claimed give score 8 against bound 2).
-/

namespace WitnessedDifference.ChshRepairFloor

open WitnessedDifference.EmpiricalModel (GlobalAssignment chshInt IsBinaryPM1 chsh_deterministic_le)
open WitnessedDifference.EmpiricalRepair (sum sum_add sum_mul sum_congr sum_le sum_zero)

/-- Setting and outcome bits of cell `j < 16`: `x = j/8 % 2`, `y = j/4 % 2`, `a = j/2 % 2`, `b = j % 2`. -/
def xb (j : Nat) : Bool := j / 8 % 2 == 1
def yb (j : Nat) : Bool := j / 4 % 2 == 1
def ab (j : Nat) : Bool := j / 2 % 2 == 1
def bb (j : Nat) : Bool := j % 2 == 1

def sgn (b : Bool) : Int := if b then 1 else -1

def coeffB (x y a b : Bool) : Int := (if x && y then -1 else 1) * sgn a * sgn b

/-- CHSH coefficient of cell `j`: `(-1)^(x y) sgn(a) sgn(b)`. -/
def coeff (j : Nat) : Int := coeffB (xb j) (yb j) (ab j) (bb j)

/-- CHSH score of a table at its own scale: `sum_j coeff j * p j`. -/
def score (p : Nat → Int) : Int := sum 16 (fun j => coeff j * p j)

def absI (z : Int) : Int := if z < 0 then -z else z

/-- L1 distance over the sixteen cells; the uniform-setting TV at scale `D` is `l1 / (8 D)`. -/
def l1 (p q : Nat → Int) : Int := sum 16 (fun j => absI (p j - q j))

/-- A deterministic local assignment: one outcome per party and setting (sixteen in all). -/
structure Assign where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
deriving DecidableEq, Repr

def alice (ω : Assign) (x : Bool) : Bool := if x then ω.a1 else ω.a0
def bob (ω : Assign) (y : Bool) : Bool := if y then ω.b1 else ω.b0

def agree (ω : Assign) (j : Nat) : Bool :=
  alice ω (xb j) == ab j && bob ω (yb j) == bb j

def ind (ω : Assign) (j : Nat) : Int := if agree ω j then 1 else 0

def toGlobal (ω : Assign) : GlobalAssignment := ⟨sgn ω.a0, sgn ω.a1, sgn ω.b0, sgn ω.b1⟩

/-- CHSH value of an assignment, through `EmpiricalModel.chshInt` on its `±1` image. -/
def K (ω : Assign) : Int := chshInt (toGlobal ω)

theorem toGlobal_pm1 (ω : Assign) : IsBinaryPM1 (toGlobal ω) := by
  rcases ω with ⟨a0, a1, b0, b1⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [toGlobal, sgn] <;> split <;> simp

theorem score_point (ω : Assign) : score (ind ω) = K ω := by
  rcases ω with ⟨a0, a1, b0, b1⟩
  revert a0 a1 b0 b1
  decide

/-- Marginal table of a Nat-weighted list of assignments. -/
def marg : List (Nat × Assign) → Nat → Int
  | [], _ => 0
  | (w, ω) :: m, j => (if agree ω j then (w : Int) else 0) + marg m j

def total : List (Nat × Assign) → Nat
  | [] => 0
  | (w, _) :: m => w + total m

theorem xb_mod (j : Nat) : xb (j % 16) = xb j := by
  unfold xb; rw [show j % 16 / 8 % 2 = j / 8 % 2 by omega]

theorem yb_mod (j : Nat) : yb (j % 16) = yb j := by
  unfold yb; rw [show j % 16 / 4 % 2 = j / 4 % 2 by omega]

theorem ab_mod (j : Nat) : ab (j % 16) = ab j := by
  unfold ab; rw [show j % 16 / 2 % 2 = j / 2 % 2 by omega]

theorem bb_mod (j : Nat) : bb (j % 16) = bb j := by
  unfold bb; rw [show j % 16 % 2 = j % 2 by omega]

theorem coeff_mod (j : Nat) : coeff (j % 16) = coeff j := by
  simp only [coeff, xb_mod, yb_mod, ab_mod, bb_mod]

theorem agree_mod (ω : Assign) (j : Nat) : agree ω (j % 16) = agree ω j := by
  unfold agree; rw [xb_mod, yb_mod, ab_mod, bb_mod]

theorem marg_mod (m : List (Nat × Assign)) (j : Nat) : marg m (j % 16) = marg m j := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    simp only [marg, agree_mod, ih]

theorem score_cons (w : Nat) (ω : Assign) (m : List (Nat × Assign)) :
    score (marg ((w, ω) :: m)) = (w : Int) * K ω + score (marg m) := by
  have h : score (marg ((w, ω) :: m))
      = sum 16 (fun j => (coeff j * ind ω j) * (w : Int) + coeff j * marg m j) := by
    apply sum_congr
    intro j _
    simp only [marg, ind]
    cases agree ω j <;> simp [Int.mul_add, Int.mul_comm]
  rw [h, sum_add, sum_mul, ← score_point, Int.mul_comm]
  rfl

theorem mixture_bound (m : List (Nat × Assign)) :
    -2 * (total m : Int) ≤ score (marg m) ∧ score (marg m) ≤ 2 * (total m : Int) := by
  induction m with
  | nil => exact ⟨by decide, by decide⟩
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    have hk := chsh_deterministic_le (toGlobal ω) (toGlobal_pm1 ω)
    have hw : (0 : Int) ≤ w := Int.natCast_nonneg w
    have h1 : (w : Int) * K ω ≤ (w : Int) * 2 := Int.mul_le_mul_of_nonneg_left hk.2 hw
    have h2 : (w : Int) * (-2) ≤ (w : Int) * K ω := Int.mul_le_mul_of_nonneg_left hk.1 hw
    rw [score_cons]
    simp only [total]
    exact ⟨by omega, by omega⟩

theorem coeff_pm1 (j : Nat) : coeff j = 1 ∨ coeff j = -1 := by
  have h : ∀ x y a b : Bool, coeffB x y a b = 1 ∨ coeffB x y a b = -1 := by decide
  exact h _ _ _ _

theorem term_le (c d : Int) (hc : c = 1 ∨ c = -1) : c * d ≤ absI d := by
  unfold absI
  rcases hc with rfl | rfl <;> split <;> omega

theorem score_sub (p q : Nat → Int) :
    score p - score q = sum 16 (fun j => coeff j * (p j - q j)) := by
  have h : sum 16 (fun j => coeff j * (p j - q j))
      = sum 16 (fun j => coeff j * p j + (coeff j * q j) * (-1)) := by
    apply sum_congr
    intro j _
    rw [Int.mul_sub]; omega
  rw [h, sum_add, sum_mul]
  unfold score; omega

theorem score_lipschitz (p q : Nat → Int) :
    score p - score q ≤ l1 p q ∧ score q - score p ≤ l1 p q := by
  have h1 : score p - score q ≤ l1 p q := by
    rw [score_sub]
    exact sum_le _ _ _ (fun j _ => term_le _ _ (coeff_pm1 j))
  have h2 : score q - score p ≤ l1 p q := by
    rw [score_sub]
    have : l1 p q = sum 16 (fun j => absI (q j - p j)) := by
      apply sum_congr
      intro j _
      unfold absI; split <;> split <;> omega
    rw [this]
    exact sum_le _ _ _ (fun j _ => term_le _ _ (coeff_pm1 j))
  exact ⟨h1, h2⟩

theorem l1_nonneg (p q : Nat → Int) : 0 ≤ l1 p q := by
  have h := sum_le 16 (fun _ => (0 : Int)) (fun j => absI (p j - q j))
    (fun j _ => by unfold absI; split <;> omega)
  rw [sum_zero] at h
  exact h

theorem l1_self (p : Nat → Int) : l1 p p = 0 := by
  have h : l1 p p = sum 16 (fun _ => (0 : Int)) := by
    apply sum_congr
    intro j _
    unfold absI; split <;> omega
  rw [h, sum_zero]

/-- `l` is local at scale `D`: on the sixteen cells it is the marginal of a Nat-weighted list
of assignments with total weight `D`. -/
def IsLocal (D : Nat) (l : Nat → Int) : Prop :=
  ∃ m : List (Nat × Assign), total m = D ∧ ∀ j, j < 16 → l j = marg m j

theorem local_score_bound (D : Nat) (l : Nat → Int) (hl : IsLocal D l) :
    -2 * (D : Int) ≤ score l ∧ score l ≤ 2 * (D : Int) := by
  rcases hl with ⟨m, hD, hm⟩
  have h : score l = score (marg m) := sum_congr _ _ _ (fun j hj => by rw [hm j hj])
  rw [h, ← hD]
  exact mixture_bound m

theorem repair_floor (D : Nat) (p l : Nat → Int) (hl : IsLocal D l) :
    absI (score p) - 2 * (D : Int) ≤ l1 p l := by
  have hb := local_score_bound D l hl
  have hs := score_lipschitz p l
  unfold absI; split <;> omega

theorem uncertain_floor (D : Nat) (E : Int) (obs act l : Nat → Int)
    (hE : l1 obs act ≤ E) (hl : IsLocal D l) :
    absI (score obs) - 2 * (D : Int) - E ≤ l1 act l := by
  have hb := local_score_bound D l hl
  have h1 := score_lipschitz obs act
  have h2 := score_lipschitz act l
  unfold absI; split <;> omega

theorem uncertainty_excludes (D : Nat) (E : Int) (obs act : Nat → Int)
    (hE : l1 obs act ≤ E) (hv : 2 * (D : Int) + E < absI (score obs)) :
    ¬ IsLocal D act := by
  intro ha
  have h := uncertain_floor D E obs act act hE ha
  rw [l1_self] at h
  omega

def allAssign : List Assign :=
  [false, true].flatMap fun a0 => [false, true].flatMap fun a1 =>
  [false, true].flatMap fun b0 => [false, true].map fun b1 => ⟨a0, a1, b0, b1⟩

def ctxTotal (l : Nat → Int) (c : Nat) : Int := l (4 * c) + l (4 * c + 1) + l (4 * c + 2) + l (4 * c + 3)

theorem ind_ctx (ω : Assign) (c : Nat) :
    ind ω (4 * c) + ind ω (4 * c + 1) + ind ω (4 * c + 2) + ind ω (4 * c + 3) = 1 := by
  have h : ∀ ω : Assign, ∀ c, c < 4 →
      ind ω (4 * c) + ind ω (4 * c + 1) + ind ω (4 * c + 2) + ind ω (4 * c + 3) = 1 := by
    intro ω; rcases ω with ⟨a0, a1, b0, b1⟩; revert a0 a1 b0 b1; decide
  have hm : ∀ j, ind ω (j % 16) = ind ω j := fun j => by
    simp only [ind, agree_mod]
  have h := h ω (c % 4) (Nat.mod_lt _ (by decide))
  rw [← hm (4 * (c % 4)), ← hm (4 * (c % 4) + 1), ← hm (4 * (c % 4) + 2),
    ← hm (4 * (c % 4) + 3)] at h
  rw [← hm (4 * c), ← hm (4 * c + 1), ← hm (4 * c + 2), ← hm (4 * c + 3)]
  rw [show 4 * c % 16 = 4 * (c % 4) % 16 by omega, show (4 * c + 1) % 16 = (4 * (c % 4) + 1) % 16 by omega,
    show (4 * c + 2) % 16 = (4 * (c % 4) + 2) % 16 by omega,
    show (4 * c + 3) % 16 = (4 * (c % 4) + 3) % 16 by omega]
  exact h

theorem local_context_total (D : Nat) (l : Nat → Int) (hl : IsLocal D l) (c : Nat) (hc : c < 4) :
    ctxTotal l c = D := by
  rcases hl with ⟨m, hD, hm⟩
  subst hD
  unfold ctxTotal
  rw [hm _ (by omega), hm _ (by omega), hm _ (by omega), hm _ (by omega)]
  clear hm
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    have h := ind_ctx ω c
    simp only [ind] at h
    simp only [marg, total]
    revert h
    cases agree ω (4 * c) <;> cases agree ω (4 * c + 1) <;> cases agree ω (4 * c + 2) <;>
      cases agree ω (4 * c + 3) <;> simp <;> omega

/-- PR box at scale 2: entry 1 when `a xor b = x and y`. -/
def prBox (j : Nat) : Int := if (ab j != bb j) == (xb j && yb j) then 1 else 0

theorem prBox_score : score prBox = 8 := by decide

theorem prBox_not_local (D : Nat) : ¬ IsLocal D prBox := by
  intro h
  have hc := local_context_total D prBox h 0 (by decide)
  have hb := local_score_bound D prBox h
  have h0 : ctxTotal prBox 0 = 2 := by decide
  rw [prBox_score] at hb
  omega

theorem floor_needs_local : ¬ (absI (score prBox) - 2 * (2 : Nat) ≤ l1 prBox prBox) := by decide

def scaleT (k : Nat) (p : Nat → Int) : Nat → Int := fun j => (k : Int) * p j

theorem score_scale (k : Nat) (p : Nat → Int) : score (scaleT k p) = (k : Int) * score p := by
  have h : score (scaleT k p) = sum 16 (fun j => coeff j * p j * (k : Int)) := by
    apply sum_congr
    intro j _
    simp only [scaleT]
    rw [Int.mul_comm (k : Int), Int.mul_assoc]
  rw [h, sum_mul, Int.mul_comm]
  rfl

/-- Isotropic table at visibility `i / n`, at scale `4 * n`: entry `n + i * coeff j`. -/
def isoT (n : Nat) (i : Int) (j : Nat) : Int := (n : Int) + i * coeff j

theorem iso_score (n : Nat) (i : Int) : score (isoT n i) = 16 * i := by
  have h : score (isoT n i) = sum 16 (fun j => coeff j * (n : Int) + (coeff j * coeff j) * i) := by
    apply sum_congr
    intro j _
    simp only [isoT]
    rw [Int.mul_add, Int.mul_comm i, Int.mul_assoc]
  rw [h, sum_add, sum_mul, sum_mul]
  have h1 : sum 16 coeff = 0 := by decide
  have h2 : sum 16 (fun j => coeff j * coeff j) = 16 := by decide
  rw [h1, h2]
  omega

/-- The eight assignments with `K = 2`, each with weight `h`. -/
def halfMix (h : Nat) : List (Nat × Assign) := (allAssign.filter (fun ω => K ω == 2)).map (h, ·)

theorem marg_map_const (h : Nat) (L : List Assign) (j : Nat) :
    marg (L.map (h, ·)) j = (h : Int) * marg (L.map (1, ·)) j := by
  induction L with
  | nil => simp [marg]
  | cons ω L ih =>
    simp only [List.map_cons, marg, ih]
    cases agree ω j <;> simp [Int.mul_add]

theorem total_map_const (h : Nat) (L : List Assign) :
    total (L.map (h, ·)) = h * L.length := by
  induction L with
  | nil => rfl
  | cons ω L ih => simp only [List.map_cons, total, ih, List.length_cons, Nat.mul_succ]; omega

theorem halfMix_total (h : Nat) : total (halfMix h) = 8 * h := by
  unfold halfMix; rw [total_map_const]
  have : (allAssign.filter (fun ω => K ω == 2)).length = 8 := by decide
  rw [this, Nat.mul_comm]

theorem halfMix_marg (h : Nat) (j : Nat) :
    marg (halfMix h) j = (h : Int) * (2 + coeff j) := by
  rw [← marg_mod, ← coeff_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  unfold halfMix; rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg ((allAssign.filter (fun ω => K ω == 2)).map (1, ·)) j = 2 + coeff j := by
    decide
  rw [hc j hj]

/-- The local table at visibility `1/2`, scale `8 * h`. -/
def halfLocal (h : Nat) (j : Nat) : Int := (h : Int) * (2 + coeff j)

theorem halfLocal_local (h : Nat) : IsLocal (8 * h) (halfLocal h) :=
  ⟨halfMix h, halfMix_total h, fun j _ => (halfMix_marg h j).symm⟩

theorem marg_append (m m' : List (Nat × Assign)) (j : Nat) :
    marg (m ++ m') j = marg m j + marg m' j := by
  induction m with
  | nil => simp [marg]
  | cons e m ih => rcases e with ⟨w, ω⟩; simp only [List.cons_append, marg, ih]; omega

theorem total_append (m m' : List (Nat × Assign)) : total (m ++ m') = total m + total m' := by
  induction m with
  | nil => simp [total]
  | cons e m ih => rcases e with ⟨w, ω⟩; simp only [List.cons_append, total, ih]; omega

theorem uniform_marg (w : Nat) (j : Nat) :
    marg (allAssign.map (w, ·)) j = (w : Int) * 4 := by
  rw [← marg_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg (allAssign.map (1, ·)) j = 4 := by decide
  rw [hc j hj]

/-- The four assignments whose outcomes do not depend on the setting (`a0 = a1`, `b0 = b1`). -/
def diagAssign : List Assign :=
  [⟨false, false, false, false⟩, ⟨false, false, true, true⟩, ⟨true, true, false, false⟩,
    ⟨true, true, true, true⟩]

theorem diag_marg (w : Nat) (j : Nat) : marg (diagAssign.map (w, ·)) j = (w : Int) := by
  rw [← marg_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg (diagAssign.map (1, ·)) j = 1 := by decide
  rw [hc j hj, Int.mul_one]

theorem iso_local_below_half (n i : Nat) (hi : 2 * i ≤ n) : IsLocal (4 * n) (isoT n i) := by
  refine ⟨halfMix i ++ diagAssign.map (n - 2 * i, ·), ?_, ?_⟩
  · rw [total_append, halfMix_total, total_map_const]
    have : diagAssign.length = 4 := by decide
    rw [this]; omega
  · intro j _
    rw [marg_append, halfMix_marg _ j, diag_marg _ j]
    simp only [isoT]
    have : ((n - 2 * i : Nat) : Int) = (n : Int) - 2 * (i : Int) := by omega
    rw [this, Int.mul_add]; omega

theorem coeff_ctx0 : coeff 0 + coeff 1 + coeff 2 + coeff 3 = 0 := by decide

theorem iso_not_local (n : Nat) (i : Int) (hi : (n : Int) < 2 * i) (D : Nat) :
    ¬ IsLocal D (isoT n i) := by
  intro hl
  have hc := local_context_total D _ hl 0 (by decide)
  have hb := local_score_bound D _ hl
  rw [iso_score] at hb
  have h0 : ctxTotal (isoT n i) 0 = 4 * (n : Int) := by
    unfold ctxTotal isoT
    have := coeff_ctx0
    have e : ∀ a b c d : Int, i * a + i * b + i * c + i * d = i * (a + b + c + d) := by
      intro a b c d; rw [Int.mul_add, Int.mul_add, Int.mul_add]
    simp only [Nat.mul_zero, Nat.zero_add]
    have e2 := e (coeff 0) (coeff 1) (coeff 2) (coeff 3)
    rw [this, Int.mul_zero] at e2
    omega
  omega

theorem sum_const (t : Int) : sum 16 (fun _ => t) = 16 * t := by
  have h := sum_mul 16 (fun _ => (1 : Int)) t
  simp only [Int.one_mul] at h
  rw [h]
  have : sum 16 (fun _ => (1 : Int)) = 16 := by decide
  rw [this]

theorem iso_matched (h : Nat) (i : Int) (hi : (h : Int) ≤ i) :
    l1 (isoT (2 * h) i) (halfLocal h) = 16 * (i - h) ∧
    ∀ (k : Nat) (l : Nat → Int), IsLocal (k * (8 * h)) l →
      (k : Int) * (16 * (i - h)) ≤ l1 (scaleT k (isoT (2 * h) i)) l := by
  constructor
  · have e : l1 (isoT (2 * h) i) (halfLocal h) = sum 16 (fun _ => i - h) := by
      apply sum_congr
      intro j _
      simp only [isoT, halfLocal]
      rcases coeff_pm1 j with hc | hc <;> rw [hc] <;> unfold absI <;> split <;> omega
    rw [e, sum_const]
  · intro k l hl
    have hf := repair_floor _ (scaleT k (isoT (2 * h) i)) l hl
    rw [score_scale, iso_score] at hf
    have hk : (0 : Int) ≤ k := Int.natCast_nonneg k
    have hpos : (0 : Int) ≤ (k : Int) * (16 * i) := Int.mul_nonneg hk (by omega)
    have ha : absI ((k : Int) * (16 * i)) = (k : Int) * (16 * i) := by
      unfold absI; split <;> omega
    rw [ha] at hf
    have e1 : (((k * (8 * h) : Nat)) : Int) = (k : Int) * (8 * (h : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]; rfl
    rw [e1] at hf
    have e2 : (k : Int) * (16 * (i - h)) = (k : Int) * (16 * i) - 2 * ((k : Int) * (8 * (h : Int))) := by
      have a1 : (k : Int) * (16 * i) = 16 * ((k : Int) * i) := Int.mul_left_comm _ _ _
      have a2 : (k : Int) * (16 * (h : Int)) = 16 * ((k : Int) * h) := Int.mul_left_comm _ _ _
      have a3 : (k : Int) * (8 * (h : Int)) = 8 * ((k : Int) * h) := Int.mul_left_comm _ _ _
      rw [Int.mul_sub, Int.mul_sub, a1, a2, a3]
      omega
    rw [e2]; exact hf

/-- Marginal table of a signed (Int-weighted) list of assignments. -/
def margZ : List (Int × Assign) → Nat → Int
  | [], _ => 0
  | (w, ω) :: m, j => (if agree ω j then w else 0) + margZ m j

def totalZ : List (Int × Assign) → Int
  | [] => 0
  | (w, _) :: m => w + totalZ m

def negPart (w : Int) : Int := if w < 0 then -w else 0

def negMass : List (Int × Assign) → Int
  | [] => 0
  | (w, _) :: m => negPart w + negMass m

theorem score_consZ (w : Int) (ω : Assign) (m : List (Int × Assign)) :
    score (margZ ((w, ω) :: m)) = w * K ω + score (margZ m) := by
  have h : score (margZ ((w, ω) :: m))
      = sum 16 (fun j => (coeff j * ind ω j) * w + coeff j * margZ m j) := by
    apply sum_congr
    intro j _
    simp only [margZ, ind]
    cases agree ω j <;> simp [Int.mul_add, Int.mul_comm]
  rw [h, sum_add, sum_mul, ← score_point, Int.mul_comm]
  rfl

theorem signed_negativity_floor (m : List (Int × Assign)) :
    absI (score (margZ m)) - 2 * totalZ m ≤ 4 * negMass m := by
  have key : ∀ m : List (Int × Assign),
      score (margZ m) ≤ 2 * totalZ m + 4 * negMass m ∧
      -(score (margZ m)) ≤ 2 * totalZ m + 4 * negMass m := by
    intro m
    induction m with
    | nil => exact ⟨by decide, by decide⟩
    | cons e m ih =>
      rcases e with ⟨w, ω⟩
      rw [score_consZ]
      simp only [totalZ, negMass, negPart]
      have hK : K ω = 2 ∨ K ω = -2 := by
        rcases ω with ⟨a0, a1, b0, b1⟩; revert a0 a1 b0 b1; decide
      rcases hK with hK | hK <;> rw [hK] <;> split <;> exact ⟨by omega, by omega⟩
  have h := key m
  unfold absI; split <;> omega

/-- One hidden value of a finite stochastic local model: Nat weight and Nat response tables
`ra x a`, `rb y b`. -/
structure Hidden where
  w : Nat
  ra : Bool → Bool → Nat
  rb : Bool → Bool → Nat

/-- Response tables normalised to `A` (Alice) and `B` (Bob) for every setting. -/
def Normalized (A B : Nat) (e : Hidden) : Prop :=
  (∀ x, e.ra x true + e.ra x false = A) ∧ (∀ y, e.rb y true + e.rb y false = B)

/-- Table of a finite stochastic local model: `sum w * ra x a * rb y b`. -/
def stoch : List Hidden → Nat → Int
  | [], _ => 0
  | e :: hs, j => ((e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j) : Nat) : Int) + stoch hs j

def hTotal : List Hidden → Nat
  | [] => 0
  | e :: hs => e.w + hTotal hs

/-- Deterministic extension of one hidden value: weight `w * ra 0 a0 * ra 1 a1 * rb 0 b0 * rb 1 b1`. -/
def extOne (e : Hidden) : List (Nat × Assign) :=
  allAssign.map fun ω =>
    (e.w * e.ra false ω.a0 * e.ra true ω.a1 * e.rb false ω.b0 * e.rb true ω.b1, ω)

def ext : List Hidden → List (Nat × Assign)
  | [] => []
  | e :: hs => extOne e ++ ext hs

theorem extOne_marg (A B : Nat) (e : Hidden) (hn : Normalized A B e) (j : Nat) :
    marg (extOne e) j = ((A * B * (e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j)) : Nat) : Int) := by
  rw [← marg_mod, ← xb_mod, ← yb_mod, ← ab_mod, ← bb_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rcases e with ⟨w, ra, rb⟩
  rcases hn with ⟨hA, hB⟩
  simp only at hA hB ⊢
  rw [← hA (!xb j), ← hB (!yb j)]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp [extOne, allAssign, marg, agree, alice, bob, xb, yb, ab, bb, -BEq.rfl]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    omega
  | _ + 16, h => exact absurd h (by omega)

theorem extOne_total (A B : Nat) (e : Hidden) (hn : Normalized A B e) :
    total (extOne e) = A * B * (A * B * e.w) := by
  rcases e with ⟨w, ra, rb⟩
  rcases hn with ⟨hA, hB⟩
  simp only at hA hB ⊢
  have e1 : total (extOne ⟨w, ra, rb⟩) = (ra false true + ra false false) * (ra true true + ra true false) *
      ((rb false true + rb false false) * (rb true true + rb true false)) * w := by
    simp [extOne, allAssign, total]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [e1, hA false, hA true, hB false, hB true]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem fine_forward (A B : Nat) (hs : List Hidden) (hn : ∀ e, e ∈ hs → Normalized A B e) :
    IsLocal (A * B * (A * B * hTotal hs)) (scaleT (A * B) (stoch hs)) := by
  refine ⟨ext hs, ?_, ?_⟩
  · induction hs with
    | nil => simp [ext, total, hTotal]
    | cons e hs ih =>
      simp only [ext, total_append, hTotal]
      rw [extOne_total A B e (hn e (List.mem_cons_self ..)),
        ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
      simp only [Nat.mul_add]
  · intro j hj
    induction hs with
    | nil => simp [ext, marg, stoch, scaleT]
    | cons e hs ih =>
      simp only [ext, marg_append, stoch]
      rw [extOne_marg A B e (hn e (List.mem_cons_self ..)) j,
        ← ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
      simp only [scaleT, Int.mul_add, Int.natCast_mul]

/-- A mixture entry as a hidden value with deterministic 0/1 responses. -/
def det (e : Nat × Assign) : Hidden :=
  ⟨e.1, fun x a => if alice e.2 x == a then 1 else 0, fun y b => if bob e.2 y == b then 1 else 0⟩

theorem det_normalized (e : Nat × Assign) : Normalized 1 1 (det e) := by
  rcases e with ⟨w, ⟨a0, a1, b0, b1⟩⟩
  constructor <;> intro x <;> cases x <;> simp [det, alice, bob] <;> split <;> simp_all

theorem det_stoch (m : List (Nat × Assign)) (j : Nat) : stoch (m.map det) j = marg m j := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    simp only [List.map_cons, stoch, marg, ih, det, agree]
    by_cases h1 : (alice ω (xb j) == ab j) = true <;>
      by_cases h2 : (bob ω (yb j) == bb j) = true <;> simp [h1, h2]

theorem det_total (m : List (Nat × Assign)) : hTotal (m.map det) = total m := by
  induction m with
  | nil => rfl
  | cons e m ih => simp only [List.map_cons, hTotal, total, ih, det]

theorem local_iff_stochastic (D : Nat) (l : Nat → Int) :
    IsLocal D l ↔ ∃ hs : List Hidden, (∀ e, e ∈ hs → Normalized 1 1 e) ∧ hTotal hs = D ∧
      ∀ j, j < 16 → l j = stoch hs j := by
  constructor
  · rintro ⟨m, hD, hm⟩
    refine ⟨m.map det, ?_, by rw [det_total, hD], fun j hj => by rw [det_stoch, hm j hj]⟩
    intro e he
    rcases List.mem_map.mp he with ⟨e', _, rfl⟩
    exact det_normalized e'
  · rintro ⟨hs, hn, hD, hl⟩
    rcases fine_forward 1 1 hs hn with ⟨m, hmD, hm⟩
    refine ⟨m, by rw [hmD, ← hD]; simp, fun j hj => ?_⟩
    rw [hl j hj, ← hm j hj]
    simp [scaleT]

theorem stoch_zero_of_zero (A B : Nat) (hs : List Hidden) (hn : ∀ e, e ∈ hs → Normalized A B e)
    (h0 : A * B = 0) (j : Nat) : stoch hs j = 0 := by
  induction hs with
  | nil => rfl
  | cons e hs ih =>
    have he := hn e (List.mem_cons_self ..)
    rcases he with ⟨hA, hB⟩
    have ht : e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j) = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with hz | hz
      · have := hA (xb j); cases ab j <;> simp_all
      · have := hB (yb j); cases bb j <;> simp_all
    simp only [stoch, ht, ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
    rfl

theorem stochastic_chsh_bound (A B : Nat) (hs : List Hidden)
    (hn : ∀ e, e ∈ hs → Normalized A B e) :
    -2 * ((A * B * hTotal hs : Nat) : Int) ≤ score (stoch hs) ∧
      score (stoch hs) ≤ 2 * ((A * B * hTotal hs : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos (A * B) with h0 | hpos
  · have hz : score (stoch hs) = 0 := by
      have e : score (stoch hs) = sum 16 (fun _ => (0 : Int)) := by
        apply sum_congr
        intro j _
        rw [stoch_zero_of_zero A B hs hn h0 j, Int.mul_zero]
      rw [e, sum_zero]
    rw [hz]
    exact ⟨by omega, by omega⟩
  have hb := local_score_bound _ _ (fine_forward A B hs hn)
  rw [score_scale] at hb
  have hp : (0 : Int) < ((A * B : Nat) : Int) := by omega
  have e : (((A * B * (A * B * hTotal hs)) : Nat) : Int)
      = ((A * B : Nat) : Int) * ((A * B * hTotal hs : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_assoc]
  rw [e] at hb
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm]; exact hb.1
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm]; exact hb.2

/-! ### Fixtures -/

def p34 : Nat → Int := isoT 4 3
def l34 : Nat → Int := halfLocal 2

theorem isotropic34_not_local (D : Nat) : ¬ IsLocal D p34 :=
  iso_not_local 4 3 (by decide) D

theorem isotropic34_matched :
    IsLocal 16 l34 ∧ l1 p34 l34 = 16 ∧
    ∀ (k : Nat) (l : Nat → Int), IsLocal (k * 16) l → (k : Int) * 16 ≤ l1 (scaleT k p34) l := by
  have hm := iso_matched 2 3 (by decide)
  refine ⟨halfLocal_local 2, hm.1, fun k l hl => ?_⟩
  have := hm.2 k l hl
  exact this

theorem isotropic34_uncertainty_remainder (act l : Nat → Int)
    (hE : l1 p34 act ≤ 8) (hl : IsLocal 16 l) : 8 ≤ l1 act l := by
  have h := uncertain_floor 16 8 p34 act l hE hl
  have hs : absI (score p34) = 48 := by unfold p34; rw [iso_score]; decide
  rw [hs] at h
  omega

theorem isotropic34_uncertainty_excludes (act : Nat → Int) (hE : l1 p34 act ≤ 15) :
    ¬ IsLocal 16 act := by
  apply uncertainty_excludes 16 15 p34 act hE
  unfold p34; rw [iso_score]; decide

theorem isotropic34_exclusion_sharp :
    IsLocal 16 l34 ∧ l1 p34 l34 = 16 ∧ absI (score p34) = 2 * 16 + 16 :=
  ⟨isotropic34_matched.1, isotropic34_matched.2.1, by unfold p34; rw [iso_score]; decide⟩

def p27 : Nat → Int := isoT 50 27
def l27 : Nat → Int := halfLocal 25

theorem isotropic27_margin_explained :
    IsLocal 200 l27 ∧ l1 p27 l27 = 32 ∧ absI (score p27) = 2 * 200 + 32 :=
  ⟨halfLocal_local 25, (iso_matched 25 27 (by decide)).1,
    by unfold p27; rw [iso_score]; decide⟩

def signedOne : List (Int × Assign) := allAssign.map fun ω => (if K ω == 2 then 3 else -1, ω)

theorem isotropic_one_signed_extension :
    (∀ j, j < 16 → margZ signedOne j = isoT 4 4 j) ∧ totalZ signedOne = 16 ∧
    negMass signedOne = 8 ∧ absI (score (margZ signedOne)) - 2 * 16 = 4 * 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem isotropic_one_not_local (D : Nat) : ¬ IsLocal D (isoT 4 4) :=
  iso_not_local 4 4 (by decide) D

def uniformT : Nat → Int := fun _ => 4

theorem uniform_extension_not_matched : IsLocal 16 uniformT ∧ l1 p34 uniformT = 48 := by
  refine ⟨⟨allAssign.map (1, ·), by decide, fun j hj => ?_⟩, by decide⟩
  rw [uniform_marg 1 j]; rfl

/-! ### Countermodels for the hypotheses -/

theorem exclusion_needs_enclosure :
    2 * (16 : Nat) + 0 < absI (score p34) ∧ IsLocal 16 l34 ∧ ¬ (l1 p34 l34 ≤ 0) := by
  refine ⟨?_, isotropic34_matched.1, ?_⟩
  · unfold p34; rw [iso_score]; decide
  · rw [isotropic34_matched.2.1]; decide

theorem exclusion_needs_violation : l1 l34 l34 ≤ 0 ∧ IsLocal 16 l34 :=
  ⟨by rw [l1_self]; decide, isotropic34_matched.1⟩

theorem iso_matched_needs_visibility : l1 (isoT (2 * 2) 1) (halfLocal 2) ≠ 16 * (1 - (2 : Nat)) := by
  decide

theorem iso_half_local : IsLocal (4 * 4) (isoT 4 2) := iso_local_below_half 4 2 (by decide)

theorem below_half_needs_visibility : 2 * 3 ≤ 5 + 1 ∧ ¬ IsLocal (4 * 5) (isoT 5 3) :=
  ⟨by decide, iso_not_local 5 3 (by decide) _⟩

/-- The legacy visibilities `i/8`, `i <= 4`, at the legacy scale 32, and one odd `n` (v = 1/3). -/
theorem isotropic_low_visibility_local :
    IsLocal (4 * 8) (isoT 8 0) ∧ IsLocal (4 * 8) (isoT 8 1) ∧ IsLocal (4 * 8) (isoT 8 2) ∧
    IsLocal (4 * 8) (isoT 8 3) ∧ IsLocal (4 * 8) (isoT 8 4) ∧ IsLocal (4 * 3) (isoT 3 1) :=
  ⟨iso_local_below_half 8 0 (by decide), iso_local_below_half 8 1 (by decide),
    iso_local_below_half 8 2 (by decide), iso_local_below_half 8 3 (by decide),
    iso_local_below_half 8 4 (by decide), iso_local_below_half 3 1 (by decide)⟩

def localPadded : Nat → Int := fun j => if j < 16 then l34 j else 0

theorem context_total_needs_range : IsLocal 16 localPadded ∧ ctxTotal localPadded 4 ≠ 16 := by
  refine ⟨?_, by decide⟩
  rcases isotropic34_matched.1 with ⟨m, hm, hl⟩
  exact ⟨m, hm, fun j hj => by simp only [localPadded, hj, if_true]; exact hl j hj⟩

def badHidden : List Hidden := [⟨1, fun _ a => if a then 2 else 0, fun _ b => if b then 2 else 0⟩]

theorem fine_needs_normalization :
    ¬ IsLocal (1 * 1 * (1 * 1 * hTotal badHidden)) (scaleT (1 * 1) (stoch badHidden)) ∧
    ¬ (score (stoch badHidden) ≤ 2 * ((1 * 1 * hTotal badHidden : Nat) : Int)) := by
  have hs : score (stoch badHidden) = 8 := by decide
  refine ⟨fun h => ?_, by rw [hs]; decide⟩
  have hb := local_score_bound _ _ h
  rw [score_scale, hs] at hb
  have : (1 * 1 * (1 * 1 * hTotal badHidden) : Nat) = 1 := by decide
  rw [this] at hb
  omega

end WitnessedDifference.ChshRepairFloor
````

### `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/EmpiricalModel.lean`
````lean
/-!
# EmpiricalModel: Finite run tables, global section compatibility, and CHSH / PR-box contextuality
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.EmpiricalModel

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

structure GlobalAssignment where
  a0 : Int
  a1 : Int
  b0 : Int
  b1 : Int
deriving DecidableEq, Repr

structure ChshContext where
  x : Bool
  y : Bool
deriving DecidableEq, Repr

def evalContext (g : GlobalAssignment) (c : ChshContext) : Int :=
  let a := if c.x then g.a1 else g.a0
  let b := if c.y then g.b1 else g.b0
  a * b

def marginal_global_val (g : GlobalAssignment) (x y : Bool) : Int :=
  evalContext g ⟨x, y⟩

theorem marginal_global (g : GlobalAssignment) :
    marginal_global_val g false false = g.a0 * g.b0 ∧
    marginal_global_val g false true = g.a0 * g.b1 ∧
    marginal_global_val g true false = g.a1 * g.b0 ∧
    marginal_global_val g true true = g.a1 * g.b1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem compatible_of_global (g : GlobalAssignment) :
    (if false then g.a1 else g.a0) = g.a0 ∧ (if true then g.a1 else g.a0) = g.a1 :=
  ⟨rfl, rfl⟩

def sum4 (w0 w1 w2 w3 : Int) : Int := w0 + w1 + w2 + w3

theorem sum_global (w0 w1 w2 w3 : Int) (h : sum4 w0 w1 w2 w3 = 1) :
    w0 + w1 + w2 + w3 = 1 := h

theorem sum_global_mul (c w0 w1 w2 w3 : Int) :
    c * w0 + c * w1 + c * w2 + c * w3 = c * sum4 w0 w1 w2 w3 := by
  dsimp [sum4]; int_ring

def IsNormalized4 (w0 w1 w2 w3 : Int) : Prop :=
  0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ sum4 w0 w1 w2 w3 = 1

theorem isGlobalSection_iff (w0 w1 w2 w3 : Int) :
    IsNormalized4 w0 w1 w2 w3 ↔ (0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w0 + w1 + w2 + w3 = 1) :=
  Iff.rfl

theorem not_noncontextual_of_strongly {P Q : Prop} (h : P → ¬ Q) (hp : P) : ¬ Q :=
  h hp

def freq (count : Nat) : Int := (count : Int)

theorem freq_nonneg (c0 c1 : Nat) :
    0 ≤ freq c0 ∧ 0 ≤ freq c1 := by
  dsimp [freq]
  exact ⟨by omega, by omega⟩

theorem sum_freq (c0 c1 : Int) (h : c0 + c1 = 1) :
    c0 + c1 = 1 := h

def adapt (nonempty : Bool) (v : Int) : Sum Unit Int :=
  if nonempty then Sum.inr v else Sum.inl ()

theorem adapt_eq_inr_iff (nonempty : Bool) (v w : Int) :
    adapt nonempty v = Sum.inr w ↔ (nonempty = true ∧ v = w) := by
  cases nonempty <;> simp [adapt]

theorem adapt_succeeds_iff (nonempty : Bool) (v : Int) :
    (∃ w, adapt nonempty v = Sum.inr w) ↔ nonempty = true := by
  cases nonempty <;> simp [adapt]

def chsh (e00 e01 e10 e11 : Int) : Int := e00 + e01 + e10 - e11

def chshInt (g : GlobalAssignment) : Int :=
  g.a0 * g.b0 + g.a0 * g.b1 + g.a1 * g.b0 - g.a1 * g.b1

def IsBinaryPM1 (g : GlobalAssignment) : Prop :=
  (g.a0 = 1 ∨ g.a0 = -1) ∧
  (g.a1 = 1 ∨ g.a1 = -1) ∧
  (g.b0 = 1 ∨ g.b0 = -1) ∧
  (g.b1 = 1 ∨ g.b1 = -1)

theorem chsh_deterministic_le (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    -2 ≤ chshInt g ∧ chshInt g ≤ 2 := by
  rcases hg with ⟨ha0, ha1, hb0, hb1⟩
  dsimp [chshInt]
  rcases ha0 with h1 | h1 <;> rcases ha1 with h2 | h2 <;>
  rcases hb0 with h3 | h3 <;> rcases hb1 with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

theorem noncontextual_of_global_table (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    chshInt g ≤ 2 := (chsh_deterministic_le g hg).2

theorem noncontextual_iff_global_table (S : Int) :
    (S ≤ 2) ↔ ¬ (2 < S) := by
  constructor <;> omega

theorem chsh_le_two_of_noncontextual (w1 w2 : Int) (s1 s2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1)
    (hs1 : s1 ≤ 2) (hs2 : s2 ≤ 2) :
    w1 * s1 + w2 * s2 ≤ 2 := by
  have hd1 : 0 ≤ 2 - s1 := by omega
  have hd2 : 0 ≤ 2 - s2 := by omega
  have h1 : 0 ≤ w1 * (2 - s1) := Int.mul_nonneg hw1 hd1
  have h2 : 0 ≤ w2 * (2 - s2) := Int.mul_nonneg hw2 hd2
  have hid : 2 * (w1 + w2) - (w1 * s1 + w2 * s2) = w1 * (2 - s1) + w2 * (2 - s2) := by int_ring
  rw [hsum] at hid
  omega

/-- Cleared-denominator (×2) PR-box weight. -/
def prWeight (sameOutcome : Bool) (c : ChshContext) : Int :=
  let anti := c.x && c.y
  if sameOutcome != anti then 1 else 0

theorem prWeight_nonneg (sameOutcome : Bool) (c : ChshContext) :
    0 ≤ prWeight sameOutcome c := by
  rcases c with ⟨x, y⟩
  cases sameOutcome <;> cases x <;> cases y <;> decide

theorem sum_prWeight (c : ChshContext) :
    prWeight true c + prWeight false c = 1 := by
  rcases c with ⟨x, y⟩
  cases x <;> cases y <;> decide

theorem prWeight_eq_global :
    prWeight true ⟨false, false⟩ = 1 ∧ prWeight false ⟨true, true⟩ = 1 := by
  decide

def prSigned0 : Int := 1
def prSigned1 : Int := 1
def prSigned2 : Int := 1
def prSigned3 : Int := -1

theorem sum_prSigned : prSigned0 + prSigned1 + prSigned2 + prSigned3 = 2 := by
  decide

theorem prBox_stronglyContextual (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    ¬ (g.a0 * g.b0 = 1 ∧ g.a0 * g.b1 = 1 ∧ g.a1 * g.b0 = 1 ∧ g.a1 * g.b1 = -1) := by
  rcases hg with ⟨ha0, ha1, hb0, hb1⟩
  rcases ha0 with h1 | h1 <;> rcases ha1 with h2 | h2 <;>
  rcases hb0 with h3 | h3 <;> rcases hb1 with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

theorem chsh_prBox : chsh 1 1 1 (-1) = 4 := by
  decide

theorem prBox_signed_not_nonneg : ¬ (0 ≤ prSigned3) := by
  decide

theorem chsh_le_two_of_global_table (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    chshInt g ≠ 4 := by
  have h := (chsh_deterministic_le g hg).2
  omega

theorem pr_box_packet_table :
    chsh 1 1 1 (-1) = 4 ∧ (∀ g, IsBinaryPM1 g → chshInt g ≤ 2) :=
  ⟨chsh_prBox, fun g hg => (chsh_deterministic_le g hg).2⟩

end WitnessedDifference.EmpiricalModel
````
~~~

</details>

## Public response

## 1. Existing result reused

**Counting every scheduled trial fixes the denominator. It does not fix how often the two detectors click together.** On the supplied \(S_0=8/3\) table, two detectors that each click on half the trials give an all-trial CHSH score of \(7/6\) under independent erasure and \(7/3\) under shared all-or-none erasure. Only the second score exceeds \(2\). Neither calculation discards a trial.

**CHECKED — STRUCTURAL RESULT**, against the supplied source text at `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`:

| Path | Declarations reused | What they supply |
|---|---|---|
| `lean4/WitnessedDifference/ChshRepairFloor.lean` | `Assign`, `ind`, `marg`, `total`, `IsLocal`, `marg_append`, `total_append`, `local_score_bound` | Locality is a single nonnegative weighting of response rows reproducing every cell. Its score lies between \(-2D\) and \(2D\) at integer scale \(D\). |
| Same path | `isoT`, `iso_score`, `ctxTotal`, `score` | `isoT 3 2` has context mass \(12\) and score numerator \(32\). The controls below transform its cells, not a hardcoded score. |
| `lean4/WitnessedDifference/NoSignallingCore.lean` | `applyBobKernel`, `local_bob_kernel_marginal`, `add_noSignalling`, `scale_noSignalling` | A normalized one-wing channel preserves the distant marginal after accounting for scale. This is not by itself preservation of `IsLocal`. |
| `lean4/WitnessedDifference/EmpiricalModel.lean` | `chsh`, `chsh_deterministic_le` | Supplies the \(+,+,+,-\) orientation and the deterministic-row bound underlying the mixture bound. |

G05 supplied the scheduled-slot and local \(+1\)-latch protocol in `experiments/gerunds_reunion_astra/G05_output.md` against its earlier baseline `40baab7b09c37182eba90b447afddadae48c2daa`. G09 identified the rational fixture. The team report supplied the singlet threshold calculation; the assigned T08 assessment supplied the two half-efficiency controls. The proposal here is the **cell transformation and its explicit local witness**, with the joint flag law kept visible from input to score. No new Bell bound or completion framework is needed.

## 2. Precise missing connection

Three independence statements do different jobs:

1. **The joint flag law is fixed across setting pairs.** The same four branch weights enter all four correlations.
2. **Within each setting pair, the flag pair is independent of the underlying outcome pair.** A branch uses the original outcome table, not a table selected by which detectors clicked.
3. **The two flags are independent of each other.** Only this additional term licenses computing the double-detection probability as the product of the efficiencies.

The first two specify the channel reviewed here. The third selects one member of that channel family. Unbiased signs remove the single-detection terms from the correlation; unbiased signs do not supply any of the three independence statements.

## 3. Exact statement and inputs, with explicit `Terms`

| Terms | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** scheduled attempt as trial unit; two settings per wing; signs \(\pm1\); local \(+1\) latch on a miss | One sign per wing per slot, including a double miss. A lost report is not a miss in the detector gate. | ASSUMED; PHYSICAL BENCHMARK |
| **CHOSEN:** nonnegative conditional table \(P_{xy}(a,b)\) of mass one for each of the four contexts | Supplies the ideal sign law in a scoped probability model. It need not have a local completion. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** detection bits \(u,v\) and nonnegative weights \(q_{uv}\) summing to one, with \(\Pr(a,b,u,v\mid x,y)=P_{xy}(a,b)q_{uv}\) | Supplies the joint weighting law, independent of settings and of the sign pair within each context. Bit \(1\) means detect. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN for the simplified score:** both ideal sign means vanish **in each context** | Eliminates the two single-detection contributions. Not required for normalization or locality preservation. | ASSUMED; STRUCTURAL RESULT |
| **FORCED_FROM**(joint weights, latch, ideal table, CHSH signs): transformed table and score | Gives the all-trial prediction. For rational inputs at scales \(D,K>0\), the output scale is \(DK\). These denominators are numerical scales, not clock calibrations. | PROVED on paper; STRUCTURAL RESULT |
| **CHOSEN only for the independent control:** product flag law. **CHOSEN only for the shared control:** \(u=v\) | Gives two different channels on the same ideal table. | ASSUMED control inputs; STRUCTURAL RESULT |
| **OWED:** physical calibration of slots, clicks, signs, and loss law; **OWED separately:** phenomenal identification | No timing offset, dynamical phase, or physical boundary term enters the channel identity. A probability weight supplies none of these. | PHYSICAL BENCHMARK; BRIDGE CLAIM, respectively |

Define the local map \(L_1(a)=a,\ L_0(a)=+1\). The output table is
\[
 P'_{xy}(i,j)=
 \sum_{a,b,u,v} P_{xy}(a,b)q_{uv}
       \mathbf1_{i=L_u(a)}\mathbf1_{j=L_v(b)} .
\]
This is a mixture of four pairs of local maps, not necessarily a product of two independently randomized maps.

Write \(\eta_A=\Pr(u=1)\), \(\eta_B=\Pr(v=1)\), \(p=\Pr(u=v=1)\). In the order **both detect, A only, B only, neither**, the weights are
\[
 (q_{11},q_{10},q_{01},q_{00})
 =(p,\eta_A-p,\eta_B-p,1-\eta_A-\eta_B+p).
\]
The exact admissible interval is
\[
 I=\big[\max(0,\eta_A+\eta_B-1),\,\min(\eta_A,\eta_B)\big].
\]
Indeed, these are precisely the four nonnegativity constraints, and every \(p\in I\) gives a normalized flag law.

**Claim — PROVED on paper; STRUCTURAL RESULT.** The channel preserves normalization and takes local input tables to local output tables. With unbiased ideal signs and \(S_0=E_{00}+E_{01}+E_{10}-E_{11}\), the possible all-trial scores at fixed efficiencies are **exactly**
\[
 \boxed{\ \big\{\,2(1-\eta_A-\eta_B)+(S_0+2)p:\ p\in I\,\big\}.\ }
\]
Thus the efficiencies determine an interval rather than, in general, one score. This formulation also handles the cases where the interval collapses or \(S_0=-2\).

## 4. Proof or counterexample

**Normalization and locality.** Every summand contributing mass \(P_{xy}(a,b)q_{uv}\) has exactly one destination \((L_u(a),L_v(b))\). Output masses are nonnegative and their sum is \(1\) in each context. In particular,
\[
 P'^A_{xy}(i)=\eta_A P^A_{xy}(i)+(1-\eta_A)\mathbf1_{i=+1};
\]
the corresponding Bob formula interchanges the wings. Hence a no-signalling input stays no-signalling.

For the stronger locality statement, take an `IsLocal` witness at scale \(D\). For each of its entries \((n,t)\), where \(t=(A_0,A_1,B_0,B_1)\), and each flag pair with numerator \(k_{uv}=Kq_{uv}\), emit the entry
\[
 \left(nk_{uv},
   (L_u(A_0),L_u(A_1),L_v(B_0),L_v(B_1))\right).
\]
The new list has total \(DK\). Reading coordinates \(x,y\) of a transformed row gives exactly the same signs as reading \(x,y\) first and latching afterward. Summing the matching entries therefore gives \(DK P'_{xy}(i,j)\) for **every** cell. Repeated rows can stay in the list. This constructs the witness without inferring locality from a nonviolating score. With probability weights instead of integer numerators the same construction assigns mass \(w(t)q_{uv}\).

**Score.** Let \(\mu^A_{xy},\mu^B_{xy}\) be the two ideal sign means. The product readout on the four branches is respectively \(ab,a,b,1\), so
\[
 E'_{xy}=q_{11}E_{xy}+q_{10}\mu^A_{xy}
                       +q_{01}\mu^B_{xy}+q_{00}.
\]
This step uses the factorization in §3; equal click rates do not justify using the original \(E_{xy}\) on the first branch. Under the unbiased-sign terms the middle terms vanish. Since the CHSH signs sum to \(2\),
\[
 S'=q_{11}S_0+2q_{00}
    =pS_0+2(1-\eta_A-\eta_B+p).
\]
Every \(p\in I\) is realized by drawing the corresponding flag pair independently of the input, establishing the stated range.

**Worked example — CHECKED by exact arithmetic on paper; STRUCTURAL RESULT.** In sign order \((++,+-,-+,--)\), `isoT 3 2` has counts \((5,1,1,5)\) for \(00,01,10\) and \((1,5,5,1)\) for \(11\), each out of \(12\). Both single-wing counts are \(6:6\). Use denominator \(4\) for both flag laws:

| Flag weights out of 4 | \((\eta_A,\eta_B,p)\) | Output counts for each of \(00,01,10\), out of 48 | Output counts for \(11\), out of 48 | All-trial \(S'\) |
|---|---|---|---|---:|
| Independent: \((1,1,1,1)\) | \((1/2,1/2,1/4)\) | \((29,7,7,5)\) | \((25,11,11,1)\) | \((3\cdot20-4)/48=7/6\) |
| Shared all-or-none: \((2,0,0,2)\) | \((1/2,1/2,1/2)\) | \((34,2,2,10)\) | \((26,10,10,2)\) | \((3\cdot40-8)/48=7/3\) |

For example, the independent \(00,++\) count is \(5+6+6+12=29\): both signs positive, Alice positive with Bob defaulted, Bob positive with Alice defaulted, or both defaulted. The different scores are not a coincidence-window effect. At these margins the score is \(14p/3\); it exceeds \(2\) exactly when \(p>3/7\). The claim that marginal efficiency suffices is **REFUTED — STRUCTURAL RESULT**. Passing this one oriented score test in the independent row is not a completion certificate.

**Singlet benchmark — PROVED on the imported model terms; PHYSICAL BENCHMARK.** For the task \(S'>2\), vary only the common efficiency \(\eta\) in G05's ideal \(S_0=2\sqrt2\), unbiased, independent-erasure comparison, with efficiency as the cost. Then
\[
 S'-2=\eta\big[(2\sqrt2+2)\eta-4\big].
\]
The strict boundary is \(\eta>2(\sqrt2-1)\), about \(82.84\%\); equality at that boundary is not a violation. For shared all-or-none erasure, the same ideal input instead gives \(S'=2+\eta(S_0-2)\). These are ensemble scores, not finite-run rejections. For a different efficiency task that varies state preparation and considers background, see P. H. Eberhard, [*Background level and counter efficiencies required for a loophole-free Einstein-Podolsky-Rosen experiment*](https://doi.org/10.1103/PhysRevA.47.R747) (1993). Its text was **NOT_INSPECTED** in this call and no numerical result from it is used here.

**Strongest specific objection: even measuring all four flag frequencies does not establish the channel terms.** Start with independent fair signs \(a,b\) at every context (\(S_0=0\)). Share an independent fair sign \(r\); locally click just when \(a=r\) or \(b=r\), respectively. The four flag pairs each have probability \(1/4\). Even conditioning on \(a,b\), *each flag separately* still has detection probability \(1/2\). Yet when \(r=+1\) both latched outputs are \(+1\), and when \(r=-1\) the latched pair is the original \((a,b)\). Thus \(E'_{xy}=1/2\) and \(S'=1\), whereas inserting \(p=q_{00}=1/4\) into the simplified formula gives \(1/2\). The **pair** of flags selects outcome information. This local counterexample counts every trial; it distinguishes testing marginal fairness from supplying joint outcome independence.

## 5. Actual verification evidence

**Receipt for this call.** The supplied `AGENTS.md`, module excerpts, G05, G09, and team-report text were read. The cell arithmetic, flag construction, and witness argument above are paper checks. The team report describes earlier isolated Lean checks on G09; those are reported prior results, not a T08 kernel receipt. `CONTRIBUTING.md`, further applicable instructions, the checkout, and the installed toolchain were **NOT_INSPECTED**. Lean, Rust, shell commands, and dependency inspection: **NOT RUN**. No tracked implementation (**NOT_IMPLEMENTED** in this call), edits, pilot, gate changes, or delegated calls. Spend, elapsed time, and actual runtime configuration: unavailable.

**Lean 4.33 core-only review text — NOT RUN.** A list of \(K\) equally weighted masks represents a rational joint law by repetition. `moments` states normalization and the product readout for each branch; `lossLocal` constructs the weighted-list lift at the output scale. `controls` computes the flag counts, context totals and scores from the transformed repository fixture. The dependency queries are included, not reported as output.

```lean
import WitnessedDifference.ChshRepairFloor

namespace T08
open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.EmpiricalModel (chsh)

abbrev Flag := Bool × Bool

structure Terms where
  flags : List Flag
  positive : 0 < flags.length

structure Row where
  pp : Int
  pm : Int
  mp : Int
  mm : Int

def read4 (p : Nat → Int) (c : Nat) : Row :=
  ⟨p (4*c+3), p (4*c+2), p (4*c+1), p (4*c)⟩

def atSign (r : Row) (a b : Bool) : Int :=
  if a then (if b then r.pp else r.pm) else (if b then r.mp else r.mm)

def mass (r : Row) := r.pp + r.pm + r.mp + r.mm
def corr (r : Row) := r.pp - r.pm - r.mp + r.mm
def meanA (r : Row) := r.pp + r.pm - (r.mp + r.mm)
def meanB (r : Row) := r.pp + r.mp - (r.pm + r.mm)

def branch : Flag → Row → Row
  | (true, true), r   => r
  | (true, false), r  => ⟨r.pp + r.pm, 0, r.mp + r.mm, 0⟩
  | (false, true), r  => ⟨r.pp + r.mp, r.pm + r.mm, 0, 0⟩
  | (false, false), r => ⟨mass r, 0, 0, 0⟩

theorem moments (d : Flag) (r : Row) :
    mass (branch d r) = mass r ∧
    corr (branch d r) =
      (if d.1 then (if d.2 then corr r else meanA r)
       else (if d.2 then meanB r else mass r)) := by
  rcases d with ⟨u,v⟩
  cases u <;> cases v <;> constructor <;>
    simp [branch, mass, corr, meanA, meanB] <;> omega

-- b counts double detections; z counts double misses.
-- The e's are ideal correlation numerators at scale D.
theorem unbiasedSum (b z D e f g h : Int) :
    chsh (b*e+z*D) (b*f+z*D) (b*g+z*D) (b*h+z*D) =
      b * chsh e f g h + 2*(z*D) := by
  simp only [chsh, Int.mul_add, Int.mul_sub] <;> omega

def push (d : Flag) (p : Nat → Int) (j : Nat) : Int :=
  atSign (branch d (read4 p (j/4))) (ab j) (bb j)

def loss : List Flag → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | d :: ds, p, j => push d p j + loss ds p j

def latch (d s : Bool) : Bool := if d then s else true

def maskRow (d : Flag) (t : Assign) : Assign :=
  ⟨latch d.1 t.a0, latch d.1 t.a1, latch d.2 t.b0, latch d.2 t.b1⟩

theorem basis (d : Flag) (t : Assign) (j : Fin 16) :
    push d (ind t) j.val = ind (maskRow d t) j.val := by
  rcases d with ⟨u,v⟩
  rcases t with ⟨a,b,c,e⟩
  cases u <;> cases v <;> revert a b c e j <;> decide

theorem consCell (w : Nat) (t : Assign) (m : List (Nat × Assign)) (j : Nat) :
    marg ((w,t)::m) j = (w : Int) * ind t j + marg m j := by
  cases h : agree t j <;> simp [marg, ind, h]

theorem pushCons (d : Flag) (w : Nat) (t : Assign)
    (m : List (Nat × Assign)) (j : Nat) :
    push d (marg ((w,t)::m)) j =
      (w : Int) * push d (ind t) j + push d (marg m) j := by
  rcases d with ⟨u,v⟩
  cases u <;> cases v <;> cases ha : ab j <;> cases hb : bb j <;>
    simp [push, atSign, branch, read4, mass, ha, hb, consCell, Int.mul_add] <;>
    omega

def liftRows (d : Flag) (m : List (Nat × Assign)) :=
  m.map (fun e => (e.1, maskRow d e.2))

theorem totalLift (d : Flag) (m : List (Nat × Assign)) :
    total (liftRows d m) = total m := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w,t⟩
    change w + total (liftRows d m) = w + total m
    rw [ih]

theorem margLift (d : Flag) (m : List (Nat × Assign)) (j : Fin 16) :
    marg (liftRows d m) j.val = push d (marg m) j.val := by
  induction m with
  | nil =>
    rcases d with ⟨u,v⟩
    cases u <;> cases v <;> simp [liftRows, marg, push, atSign, branch, read4, mass]
  | cons e m ih =>
    rcases e with ⟨w,t⟩
    change marg ((w,maskRow d t)::liftRows d m) j.val =
      push d (marg ((w,t)::m)) j.val
    rw [consCell, pushCons, ih, basis d t j]

theorem pushLocal {D : Nat} {p : Nat → Int} (hp : IsLocal D p) (d : Flag) :
    IsLocal D (push d p) := by
  obtain ⟨m, hm, h⟩ := hp
  refine ⟨liftRows d m, (totalLift d m).trans hm, ?_⟩
  intro j hj
  have hr : read4 p (j/4) = read4 (marg m) (j/4) := by
    unfold read4
    rw [h (4*(j/4)+3) (by omega), h (4*(j/4)+2) (by omega),
        h (4*(j/4)+1) (by omega), h (4*(j/4)) (by omega)]
  calc
    push d p j = push d (marg m) j := by simp only [push, hr]
    _ = marg (liftRows d m) j := (margLift d m ⟨j,hj⟩).symm

theorem lossLocal {D : Nat} {p : Nat → Int} (hp : IsLocal D p) (ds : List Flag) :
    IsLocal (D * ds.length) (loss ds p) := by
  induction ds with
  | nil => exact ⟨[], by simp [total], fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨m, hm, h⟩ := pushLocal hp d
    obtain ⟨n, hn, k⟩ := ih
    refine ⟨m ++ n, ?_, ?_⟩
    · simp only [total_append, hm, hn, List.length_cons, Nat.mul_succ] <;> omega
    · intro j hj
      change push d p j + loss ds p j = marg (m ++ n) j
      rw [marg_append, h j hj, k j hj]

def independent : Terms :=
  ⟨[(true,true), (true,false), (false,true), (false,false)], by decide⟩
def shared : Terms :=
  ⟨[(true,true), (true,true), (false,false), (false,false)], by decide⟩

def counts (t : Terms) : Nat × Nat × Nat × Nat :=
  let ds := t.flags
  (ds.length, (ds.filter (fun z => z.1)).length,
   (ds.filter (fun z => z.2)).length, (ds.filter (fun z => z.1 && z.2)).length)

def out (t : Terms) := loss t.flags (isoT 3 2)

theorem controls :
    counts independent = (4,2,2,1) ∧ counts shared = (4,2,2,2) ∧
    (∀ c : Fin 4, ctxTotal (out independent) c.val = 48 ∧
                  ctxTotal (out shared) c.val = 48) ∧
    score (out independent) = 56 ∧ score (out shared) = 112 := by decide

#print axioms moments
#print axioms unbiasedSum
#print axioms lossLocal
#print axioms controls
end T08
```

## 6. Remaining interpretive obligation

**Physical and record scope.** To score an actual run, retain each wing's run/slot key, setting, detection flag, latched sign, gate time, and protocol version. The decoder uses the shared slot list and flag/sign codebook; an irrecoverable row leaves the fixed-run analysis incomplete. The signs suffice for the score, but not for reconstructing the flag law. Even a complete flag tally does not reveal the ideal signs on missed trials. Applicability of the channel to hardware is **NOT_PROVED**.

No elapsed-time or transmission bound enters T08. G01's V and H compare a two-planet-hour **dwell** with 40 Julian years (\(R=175{,}320\)) and 40 hours (\(R=20\)), respectively. With \(d=2\,\mathrm h\), round-trip readings retain the travel terms \(Rd+T_M,\ d+T_P\). In the scoped stationary spacetime calculation, reception during \([t_1,t_2]\) maps to ship emission during \([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\). This does not set a detector efficiency or a file-transfer duration. A transfer budget for the keyed rows would need usable bandwidth on the receiving clock, including information-bearing timing and other side channels.

**Phenomenal scope.** Jeremy's **FIRST-PERSON ANCHOR** is naming or distinguishing as an occurring act, including its particular manner of being present. On the main route P that manner is **CHOSEN, ASSUMED — PHENOMENAL STARTING TERM**. Reading a default sign now is not undergoing the missed registration. A presented absence, no click in a specified gate, missing evidence, and a proposed absence of experience are distinct. On alternative U the occurring distinction has priority **in the order of specification**, not in physical time; a law connecting its physical and phenomenal readings remains a **CONJECTURE — BRIDGE CLAIM**. Route D owes an identification from terms not already experiential. Presence, particular character, felt unity, participation, and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from the flag table. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal supplies that identification. Jeremy's objection to AGI/ASI as undefined absolutes remains his stated position, not a theorem about devices or just a certification concern.

**Stopping verdict:** the T08 completion criterion is met on paper. Reject a product substitution without the flag-independence term. **One bounded next action:** in a later authorized verification slice, read the applicable contribution instructions and kernel-check only the displayed review text against the pinned modules in isolation, retaining the exact text hash, dependency output, and exit status. Until then it is not an implementation dependency.

### Executive handoff

Keep the joint detection probability in the prediction. With a fixed joint flag law independent of the ideal sign pair in each context, single detections contribute zero correlation for unbiased signs, double detections carry \(S_0\), and double misses contribute \(2q_{00}\). The same four-way split gives a direct locality witness: replace the missed wing’s two response coordinates by \(+1\) and weight the resulting row by the branch probability.

The half-efficiency controls give \(56/48\) and \(112/48\) on the same input. That difference survives complete delivery of every latched sign. Conversely, even complete delivery of both **flags** does not establish independence from the ideal outcomes. Record the flags to distinguish the two loss laws; supply separate physical terms for why either law applies. Use \(82.84\%\) only for the stated independent-erasure singlet comparison. The paper result is ready for review; the Lean text has no fresh kernel receipt.